# The endpoint for the discrete spherical maximal function in four dimensions

**Xudong Lai and [Siyu Liu](https://orcid.org/0009-0008-3992-4653)**  
Preliminary Research Manuscript · Not peer reviewed · v1.0.0 · 23 December 2026

[Read the paper (76 pages)](paper/main.pdf) · [Download v1.0.0](https://github.com/beiduoa620-jpg/discrete-spherical-maximal-d4/releases/tag/v1.0.0) · [Lean proofs](lean/README.md) · [AI disclosure](AI_USAGE.md) · [Rights](RIGHTS.md)

## Abstract

On $\mathbb{Z}^4$ we consider probability averages over spheres whose squared radii are positive integers not divisible by four. We prove that the associated maximal function is of weak type $(2,2)$. In particular, the maximal function over odd squared radii is bounded on $\ell^p$ for every $p>2$, as conjectured by Hughes.

Our main result is a strong $\ell^2$ estimate for the maximal function obtained by removing one largest summand from each average of a nonnegative function. The proof uses congruences between the squared radii chosen at different centres. These congruences either yield orthogonality on hyperplanes over finite fields or force the chosen squared radii to agree with a quadratic polynomial on a large set of centres. For a nonconstant polynomial $P$, we bound the norm of a finite field operator applied to $f$ in terms of the $\ell^2$ mass of $f$ on the level sets of $P$. For a constant polynomial, we use a fourth moment estimate for Kloosterman sums.

We also determine, up to constant factors, the norms of maximal functions with weights depending on the power of two dividing the squared radius.

## Reading and reproducing the results

Theorem 1.1 and Corollary 1.2 appear on page 3. The proof outline on pages 6–7 leads to the three propositions in Section 2. Section 10 treats weighted averages over all positive integral squared radii.

To build the paper from the repository root with pdfLaTeX and BibTeX, run:

```sh
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build main.tex
```

For the formal statements, start with [the question](lean/Odd4/Question.lean), [its proof](lean/Odd4/Answer.lean) and [the main estimates](lean/Odd4/Main.lean). The [verification guide](lean/README.md) maps the paper's numbering to Lean declarations and explains where the proofs differ.

Download the PDF, both source archives and `SHA256SUMS` from the release into one directory. Run `shasum -a 256 -c SHA256SUMS` there to check the three files.

## Citation

Xudong Lai and Siyu Liu. *The endpoint for the discrete spherical maximal function in four dimensions*. Preprint, v1.0.0, 2026. [Fixed release](https://github.com/beiduoa620-jpg/discrete-spherical-maximal-d4/releases/tag/v1.0.0) · [Citation metadata](CITATION.cff).

Zenodo reserved [10.5281/zenodo.25558432](https://doi.org/10.5281/zenodo.25558432) for this version. The DOI becomes active when Zenodo publishes the archive.
