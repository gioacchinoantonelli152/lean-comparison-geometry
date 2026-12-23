# Comparison geometry in Lean

[![Build and checks](https://github.com/gioacchinoantonelli152/lean-comparison-geometry/actions/workflows/build.yml/badge.svg)](https://github.com/gioacchinoantonelli152/lean-comparison-geometry/actions/workflows/build.yml)
[![Comparator](https://github.com/gioacchinoantonelli152/lean-comparison-geometry/actions/workflows/comparator.yml/badge.svg)](https://github.com/gioacchinoantonelli152/lean-comparison-geometry/actions/workflows/comparator.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25583433.svg)](https://doi.org/10.5281/zenodo.25583433)

A Lean 4 / Mathlib library formalizing a substantial part of the lecture notes

> G. Antonelli, *Topics in Differential Geometry: Comparison Geometry*, notes for a course at the University of
> Notre Dame, Fall 2026.

Every formalized result is checked by Lean's kernel and depends only on Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`).

The lecture notes (version of December 23, 2026) are publicly available on the author's webpage; they are not part of
this repository.

**Start here: the statement catalogue**
[`docs/lecture-notes-formalized.pdf`](docs/lecture-notes-formalized.pdf). It lists, lecture by lecture, the definitions
and results of the notes that are formalized: 139 entries in 17 lectures. Each entry states in ordinary mathematical
language what the cited Lean declarations prove, and links to them; this translation was made by AI, and the Lean
code is the authoritative statement. Where a formal statement differs from the
notes, a short remark in colour says so. The last section lists the main results of the notes that are **not**
formalized, so this release does not formalize every statement of the notes.

The formalized results include:
- Riemannian basics, Bochner-type results and Hodge theory;
- Hausdorff measure, the Riemannian volume, BV functions and the coarea formula;
- Laplacian, Hessian and volume comparison (Bishop–Gromov, Bonnet–Myers);
- Cheng–Yau, Harnack, Liouville and Li–Yau estimates, and the heat kernel;
- the Cheeger–Gromoll splitting theorem and the soul theorem;
- segment, Poincaré, Sobolev and isoperimetric inequalities, and Moser iteration;
- the Cheeger–Colding theory of Ricci-limit spaces: almost splitting, splitting maps, volume convergence,
  "almost volume cone implies almost metric cone", tangent cones.

## What is in this repository

**Read these:**

| File | What it is |
|---|---|
| `README.md` | this guide |
| [`docs/lecture-notes-formalized.pdf`](docs/lecture-notes-formalized.pdf) | the statement catalogue (its LaTeX source is `docs/lecture-notes-formalized.tex`) |
| [`VERIFICATION.md`](VERIFICATION.md) | what was checked, how to reproduce it, the review status, and the limitations |
| `LICENSE`, `NOTICE` | license and attribution |
| `CITATION.cff` | how to cite this work (GitHub shows a "Cite this repository" button from it). Archived on Zenodo: DOI [10.5281/zenodo.25583433](https://doi.org/10.5281/zenodo.25583433) (all versions); version 1.0.0 is [10.5281/zenodo.25583434](https://doi.org/10.5281/zenodo.25583434) |

**The Lean code:**

| Path | What it contains |
|---|---|
| `RicciGeometry/`, `RicciGeometry.lean` | the library, namespace `RicciGeometry`, in folders by topic (`Comparison/`, `Splitting/`, `Soul/`, `Cone/`, `Heat*/`, `BV/`, …). `RicciGeometry.lean` imports all of it. Each catalogue entry links to the exact file and line. |
| `RicciGeometryExamples/` | sanity examples: Euclidean space satisfies the hypotheses, and model computations |
| `verification/CatalogueBridges.lean` | one composition lemma, cited by catalogue entry 11.4 (Cheeger–Gromoll), that combines library theorems into the printed form |
| `vendor/intermediate_curvature/`, `vendor/reifenberg_cheeger_colding/` | the sources of two supporting libraries from the author's related formalization projects, built together with this library (code unchanged; only comments edited). See `VENDORED.md` in each. |

**For checking the statements:**

| Path | What it contains |
|---|---|
| `Challenge/L01.lean` … `L18.lean`, `Challenge.lean` | every theorem cited in the catalogue, restated readably, lecture by lecture, with `sorry` in place of the proof. These are the statements to read and judge. |
| `Solution/L01.lean` … `L18.lean`, `Solution.lean` | the same statements, proved from the library |
| `comparator.json` | configuration for `lake comparator`: checks that every solution proves exactly its challenge, with the standard axioms only |
| `IndependentLectures/Challenge.lean`, `IndependentLectures/Solution.lean`, `comparator-independent.json` | five headline results (Bonnet–Myers, Bishop–Gromov, Bishop's volume bound, Calabi–Yau, Cheeger–Gromoll) specified **independently** of the library, from the notes alone, and their proofs from the library |
| `scripts/` | `AxiomAudit.lean` (axioms of every constant), `ReplayAll.lean` (kernel replay), `Dump*.lean` and `compare_challenges.py` (a local equivalent of `lake comparator`), `docker/Dockerfile` (a clean Linux environment) |
| `.github/workflows/` | continuous-integration recipes running the build and all checks |

**Build configuration:** `lean-toolchain` (Lean `v4.36.0-rc2`), `lakefile.toml` and `lake-manifest.json` (Mathlib
`2658fa596a2dd836c4fde9c8b9b765966799703e`, all dependencies pinned).

## How to read it

1. Read the catalogue PDF. It is self-contained: it starts with the conventions (manifolds, distance, volume,
   curvature sign, Laplacian), then lists the results.
2. For a result you want to check, open its Lean link in the catalogue, or its restatement in `Challenge/LNN.lean`,
   where NN is the lecture number. The challenge files carry all hypotheses explicitly.
3. `VERIFICATION.md` explains why these statements are proved: the kernel checks, the axiom audit, and the statement
   comparisons.

## How to reproduce

```bash
# elan installs the toolchain named in lean-toolchain
lake exe cache get                                    # upstream Mathlib artifacts for the pinned revision
lake build                                            # library, examples, bridge (vendored sources built too)
lake env lean scripts/AxiomAudit.lean                 # axioms of every project constant
lake build Challenge Solution IndependentLectures     # the challenges and their solutions
lake comparator --config comparator.json              # statements match, axioms standard (Linux + bubblewrap)
lake comparator --config comparator-independent.json  # the independently specified results
lake check                                            # export and replay everything through Lean's kernel
lake check --paranoid                                 # also the bundled external checkers (needs more resources)
```

Allow an hour or more on a laptop, and about 15 GB of free disk space. `VERIFICATION.md` gives a local alternative
to `lake comparator` for machines without bubblewrap. To rebuild the catalogue PDF, run
`latexmk -xelatex lecture-notes-formalized.tex` in `docs/` (it needs XeLaTeX and the DejaVu Sans Mono font).

## AI assistance and review

The Lean code, the catalogue and the verification scripts were written with AI assistance (Claude models in Claude
Code, used through a Claude Team subscription), under the author's direction and rulings on scope and readings. Correctness of every proof is checked by
Lean's kernel. Whether each statement means what the notes say was checked by independent AI reviewers, against the
notes and against the Lean declarations. The author has read the catalogue and revised the lecture notes in
response, but has not yet reviewed every Lean statement line by line.

## Thanks

The formalization workflow used Scott Armstrong's
[LeanAutoformalizationSkills](https://github.com/scottnarmstrong/LeanAutoformalizationSkills), skills for
formalizing mathematics in Lean with AI agents. They cover project design, statement audits, elaboration
performance and public release.

## License and citation

Everything in this repository is licensed under the Apache License 2.0 (`LICENSE`, `NOTICE`): the Lean code, the
vendored sources, the scripts, the documentation and the statement catalogue. The lecture notes are published
separately on the author's webpage and are not licensed here. To cite this work, use `CITATION.cff`.
