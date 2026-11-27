# The generalized two-slope theorem for the one-row infinite group problem

The manuscript proves the generalized two-slope conjecture of Basu, Hildebrand and Köppe: every locally absolutely continuous minimal valid function for the one-row infinite group problem is extreme if its derivative takes at most two values almost everywhere.

[Read the paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Cite this work](CITATION.bib)

SMC · 2026 · Preprint

## Main results

- Extends the two-slope theorem beyond piecewise linear functions; the two slope sets need not contain intervals.
- Uses bounds from the one-sided slopes at the origin to determine every summand in a valid midpoint decomposition.

**Original problem:** [Basu, Hildebrand and Köppe, *Light on the infinite group relaxation*, Conjecture 2.18](https://arxiv.org/abs/1410.8584).

Preprint; not yet peer reviewed.

## Lean supplement

[TwoSlope.lean](lean/Proofs/TwoSlope.lean) proves `InfiniteGroup.generalized_two_slope` from finite-list validity, pointwise minimality and local absolute continuity. The conclusion quantifies over all nonnegative valid midpoint decompositions. Its `#print axioms` command reports the assumptions of the compiled theorem.

The project uses Lean 4.29.0 and pins mathlib to commit `8a178386ffc0f5fef0b77738bb5449d50efeea95`. With [Elan](https://github.com/leanprover/elan) installed, run from the repository root:

```sh
cd lean
lake exe cache get
lake build
```

## Build the paper

Build the PDF with [Tectonic](https://tectonic-typesetting.github.io/) from the repository root:

```sh
cd paper
tectonic main.tex
```

## Citation and contact

SMC. (2026). *The generalized two-slope theorem for the one-row infinite group problem*. Preprint.

Citation metadata: [BibTeX](CITATION.bib) · [CFF](CITATION.cff).
If you build on this work, please cite the preprint. Questions, corrections and related results are welcome via GitHub Issues. If you find it useful, please star the repository.

This research was developed with AI assistance. The manuscript and supporting materials are provided for independent review.
