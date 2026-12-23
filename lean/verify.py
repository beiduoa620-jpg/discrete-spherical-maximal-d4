#!/usr/bin/env python3
"""Rebuild the Lean library and audit the exported results on this machine.

Uses the Python standard library and tools from the pinned Lean installation.
All temporary verification output goes under .lake/verification by default.
"""

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ALLOWED = {"Classical.choice", "Quot.sound", "propext"}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def read_names(path):
    names = [line.strip() for line in path.read_text().splitlines() if line.strip()]
    require(len(names) == len(set(names)) and names, f"Empty or duplicate entries in {path}")
    require(all(re.fullmatch(r"Odd4(?:\.[A-Za-z_0-9]+)+", s) for s in names),
            f"Malformed declaration name in {path}")
    return names


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(2**20), b""):
            h.update(chunk)
    return h.hexdigest()


def run(command, log, output=None):
    print("+", " ".join(map(str, command[:6])), "..." if len(command) > 6 else "", flush=True)
    with log.open("wb") as stream:
        if output is None:
            proc = subprocess.run(command, stdout=stream, stderr=subprocess.STDOUT, cwd=ROOT)
        else:
            with output.open("wb") as out:
                proc = subprocess.run(command, stdout=out, stderr=stream, cwd=ROOT)
    if proc.returncode:
        print(log.read_text(errors="replace")[-3000:], file=sys.stderr)
        raise RuntimeError(f"{command[0]} exited with code {proc.returncode}. See {log}")
    return log.read_text(errors="replace")


def source_inventory(out):
    files = [ROOT / "Odd4.lean", *sorted((ROOT / "Odd4").rglob("*.lean"))]
    modules = {".".join(p.relative_to(ROOT).with_suffix("").parts): p for p in files}
    graph = {}
    for name, path in modules.items():
        text = path.read_text()
        imports = re.findall(r"^(?:public\s+)?import\s+([\w.]+)", text, re.MULTILINE)
        graph[name] = {m for m in imports if m.startswith("Odd4.")}
        if name == "Odd4.Question":
            require(imports and all(m.startswith("Mathlib.") for m in imports),
                    "The question must import mathlib only")
        bad = re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by|partial\s+(?:def|instance))\b", text)
        require(bad is None, f"Unexpected source token in {path} near {bad}")
    visited = set()
    todo = ["Odd4"]
    while todo:
        name = todo.pop()
        if name not in visited:
            visited.add(name)
            todo.extend(graph[name])
    require(visited == set(modules), "Modules missing from Odd4.lean: " +
            ", ".join(sorted(set(modules) - visited)))
    extra = [ROOT / name for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
                                       "targets.txt", "definitions.txt", "Audit.lean", "verify.py")]
    rows = [f"{digest(path)}  {path.relative_to(ROOT).as_posix()}\n" for path in sorted(files + extra)]
    inventory = out / "sources.sha256"
    inventory.write_text("".join(rows))
    return {"module_count": len(modules), "source_manifest_sha256": digest(inventory),
            "library_lines": sum(len(p.read_text().splitlines()) for p in files)}


def audit(out, targets):
    log = run(["lake", "env", "lean", "Audit.lean"], out / "audit.txt")
    commands = re.findall(r"^#print axioms (\S+)", (ROOT / "Audit.lean").read_text(), re.MULTILINE)
    require(len(commands) == len(set(commands)), "Duplicate axiom audits")
    require(set(targets).issubset(set(commands)), "A target is missing in Audit.lean")
    results = {}
    for name, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log):
        results[name] = {s.strip() for s in axioms.split(",") if s.strip()}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", log):
        results[name] = set()
    require(set(commands) == set(results), f"Missing or extra audits: {set(commands) ^ set(results)}")
    for name, axioms in results.items():
        require(axioms <= ALLOWED, f"Unexpected axioms for {name}: {axioms - ALLOWED}")
    return {"audited": len(commands), "axioms": sorted(set().union(*results.values()))}


def check_export(out, export_file, targets, definitions, sysroot):
    require(export_file.is_file(), f"No export found at {export_file}")
    with export_file.open("r") as f:
        meta = json.loads(f.readline())["meta"]
    leanchecker = sysroot / "bin" / "leanchecker"
    replay = run([str(leanchecker), "--from-export", str(export_file)], out / "replay-export.txt")
    require("Lean default kernel accepts the solution" in replay,
            "No successful Lean kernel check in replay-export.txt")
    listing = out / "types.txt"
    listing.write_text("")
    config = {
        "export_file_path": str(export_file),
        "permitted_axioms": sorted(ALLOWED),
        "unpermitted_axiom_hard_error": True,
        "unsafe_permit_all_axioms": False,
        "nat_extension": True,
        "string_extension": True,
        "pp_declars": targets + definitions,
        "pp_output_path": str(listing),
        "pp_options": {"explicit": False, "proofs": False, "width": 100},
        "print_success_message": True,
    }
    config_path = out / "nanoda.json"
    config_path.write_text(json.dumps(config, indent=2) + "\n")
    nanoda = sysroot / "bin" / "nanoda_bin"
    if not nanoda.exists():
        nanoda = Path(shutil.which("nanoda_bin") or nanoda)
    report = run([str(nanoda), str(config_path)], out / "nanoda.txt")
    count = re.search(r"Checked ([0-9]+) declarations with no errors", report)
    require(count, "No successful Nanoda check in nanoda.txt")
    types = listing.read_text()
    checked = set(re.findall(r"^theorem (Odd4[.\w]+)", types, re.MULTILINE))
    require(checked == set(targets), f"Missing or extra theorem names: {checked ^ set(targets)}")
    for name in definitions:
        require(re.search(r"^def " + re.escape(name) + r"(?=\s|:)", types, re.MULTILINE),
                f"Missing definition {name}")
    return {"export_meta": meta, "export_bytes": export_file.stat().st_size,
            "export_sha256": digest(export_file), "export_replay": "passed",
            "nanoda_declarations": int(count.group(1)), "checked_targets": targets,
            "printed_definitions": definitions,
            "permitted_axioms": sorted(ALLOWED)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=ROOT / ".lake" / "verification")
    parser.add_argument("--fresh", action="store_true", help="Replay the entire import closure from scratch")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--external", action="store_true", help="Export and check with Lean and Nanoda")
    group.add_argument("--certificate", type=Path,
                       help="Check a saved .ndjson or .ndjson.gz without building mathlib")
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    targets = read_names(ROOT / "targets.txt")
    definitions = read_names(ROOT / "definitions.txt")
    sysroot = Path(subprocess.check_output(["lean", "--print-prefix"], text=True, cwd=ROOT).strip())
    info = {"lean": subprocess.check_output(["lean", "--version"], text=True, cwd=ROOT).strip()}
    if args.certificate:
        require(not args.fresh, "--certificate checks only the exported file")
        src = args.certificate.resolve()
        info["mode"] = "certificate"
        release = json.loads((ROOT / "checks" / "release.json").read_text())
        inventory = source_inventory(out)
        require(inventory["source_manifest_sha256"] == release["source_manifest_sha256"],
                "This source tree differs from the recorded release. Use --external for a new build.")
        if src.suffix == ".gz":
            dest = out / "received.ndjson"
            with gzip.open(src, "rb") as data, dest.open("wb") as f:
                for chunk in iter(lambda: data.read(2**20), b""):
                    require(f.tell() + len(chunk) <= release["export_bytes"],
                            "The decompressed export is longer than the release.")
                    f.write(chunk)
            src = dest
        require(digest(src) == release["export_sha256"],
                "The export differs from the reference release. No checker has been run on it.")
        info.update(inventory)
        info["matches_release"] = True
        info.update(check_export(out, src, targets, definitions, sysroot))
    else:
        info["mode"] = "build"
        info.update(source_inventory(out))
        manifest = json.loads((ROOT / "lake-manifest.json").read_text())
        info["mathlib"] = next(pkg["rev"] for pkg in manifest["packages"] if pkg["name"] == "mathlib")
        run(["lake", "build", "Odd4"], out / "build.log")
        info.update(audit(out, targets))
        if args.fresh:
            log = run(["lake", "env", "leanchecker", "-v", "--fresh", "Odd4"], out / "replay-fresh.txt")
            require("replaying Odd4 with --fresh" in log, "No --fresh replay message")
            info["fresh_replay"] = "passed"
        if args.external:
            src = out / "results.ndjson"
            run(["lake", "env", str(sysroot / "bin" / "leanexport"), "Odd4", "--", *targets],
                out / "export.log", output=src)
            info.update(check_export(out, src, targets, definitions, sysroot))
        require(source_inventory(out)["source_manifest_sha256"] == info["source_manifest_sha256"],
                "The source tree changed during verification. Please rerun the checks.")
    print(json.dumps(info, indent=2))
    (out / "report.json").write_text(json.dumps(info, indent=2) + "\n")


if __name__ == "__main__":
    main()
