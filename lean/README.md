# Lean 4 proofs for the four-dimensional endpoint estimates

The library uses Lean 4.36.0 and [mathlib at `fc4f59e`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The [manifest](lake-manifest.json) pins the dependencies.

## From the paper to Lean

All declaration names below omit the prefix `Odd4.`. The numbering in some Lean names follows an earlier draft.

| Statement in the paper | Declaration |
| --- | --- |
| Weak type $(2,2)$ for odd squared radii | [Question.Endpoint](Odd4/Question.lean), [Question.answer](Odd4/Answer.lean) |
| Theorem 1.1: remove one largest summand, keeping the original denominator | [theorem_1_1](Odd4/Main.lean) |
| Corollary 1.2: weak type at the endpoint and strong type above it | [corollary_1_2_weak and corollary_1_2_strong](Odd4/Main.lean) |
| Proposition 6.1: covering on a line | [Cover.real_cover](Odd4/Cover.lean) |
| Theorem 10.1: weights indexed by the exponent of two | [Weighted.theorem_17_1](Odd4/Weighted/Theorem.lean) |

The formal proof uses finite Fourier transforms in places where Sections 3–4 of the manuscript use continuous Gaussian multipliers. Parts of the finite group argument in Sections 7–8 also differ. The checks apply to the Lean statements and their dependencies. The manuscript's alternative arguments require separate mathematical review.

## Build and check

With `elan` installed, run these commands in the `lean` directory:

```sh
shasum -a 256 -c checks/sources.sha256
lake exe cache get
lake build Odd4
lake env lean Audit.lean
```

The [verification script](verify.py) can also run the build and audit followed by a fresh kernel replay:

```sh
python3 -B verify.py --fresh
```

To generate and check a new export, run `python3 -B verify.py --external`. This step requires `leanexport`, `leanchecker` and `nanoda_bin`. The script looks for Nanoda in the Lean toolchain or on `PATH`. Allow space for the build and an uncompressed export of about 463 MB. The script writes its results to `.lake/verification/`.

## Recorded checks

The [verification summary](checks/release.json) covers 241 library modules. Its SHA-256 fingerprint matches the [source manifest](checks/sources.sha256) shipped here. The audit of 112 declarations reported only `propext`, `Classical.choice` and `Quot.sound`. The source inventory found no `sorry`, `admit`, custom axioms or `native_decide` in the proof library.

The recorded fresh replay passed. Lean and Nanoda also checked the export for [40 targets](targets.txt) and their dependencies. Nanoda checked 61,428 declarations. Some auxiliary estimates have explicit hypotheses; the statement of [Question.answer](Odd4/Answer.lean) gives the conclusion for odd squared radii directly.

The release retains the original verification summary. Packaging included a fresh comparison of all 248 source and configuration files against the recorded hashes. The full build and kernel checks were last run during formalization.
