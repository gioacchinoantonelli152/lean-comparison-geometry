# Verification

This file records what has been checked, with which commands, and with what result. It also records what is
**not yet** checked. A check is listed as passed only if it ran to completion on this release.

**Status: version 1.0.0.** Every check in section 3 passed on GitHub's Linux runners. `lake check --paranoid`
(section 5) ran on the full export: four of its five checkers and Lean's default kernel accepted it; the fifth,
nanoda, ran out of stack space before finishing (it accepted the solutions of checks 8–9).

## 1. What is claimed

**The advertised results** are the entries of the statement catalogue
[`docs/lecture-notes-formalized.pdf`](docs/lecture-notes-formalized.pdf): 139 entries in 17 lectures, citing 293 Lean
declarations (248 theorems, aliases included, and 45 definitions or structures). The claim for each entry is that the
cited Lean declarations prove exactly the printed statement, under the stated conventions, with the differences from
the notes stated in its coloured remark.

**How the results are covered.**
- **Per-lecture challenges** (`Challenge/LNN.lean`, `Solution/LNN.lean`, `comparator.json`). Every theorem cited by the
  catalogue is restated readably, with all its hypotheses and `sorry` as the proof; there are 252 challenges in all.
  Some declarations appear under two names. Two challenges cover a formalized remark not displayed in the
  catalogue, and one covers a proved complement to Gromoll–Meyer (a point with no geodesic loops) that is no longer
  displayed. The solution states each identically and proves it from the library.
- **Trusted definitions.** The definitions used in these statements (the curvature, volume, convergence,
  splitting-map, cone, heat-kernel and BV notions) are the library's own. They are *trusted statement dependencies*,
  not independent specifications. Their meaning is spelled out in the catalogue, and independent reviewers compared
  their Lean definitions with the notes (section 4).
- **Independently specified headline results** (`IndependentLectures/`, `comparator-independent.json`). Five results
  were specified **blind**, from the notes, by a reviewer with no access to the library: Bonnet–Myers, Bishop–Gromov
  relative volume comparison, Bishop's volume bound, Calabi–Yau linear growth, and the Cheeger–Gromoll splitting in
  metric form.
  - The specification uses Mathlib and the blind specification `IndependentSpec` of the basic Riemannian notions
    (`vendor/intermediate_curvature/IndependentChallenge.lean`), together with its own definitions of `sn_k`, ω_n,
    V^n_k and lines.
  - The solution proves the five results from the library through bridge lemmas: the Ricci lower bounds agree, the
    volume measures agree, the model volumes agree, and metric lines are geodesic lines.
  - Two technical fixes were made to the blind specification, neither changing its meaning: the name of the extended
    diameter in the pinned Mathlib (`Metric.ediam`), and an `open Bundle`.

## 2. Revisions and sources

| Item | Revision |
|---|---|
| This repository | the commit carrying this file. Its `.lean` files, `lakefile.toml`, `lake-manifest.json` and comparator configurations are identical to those of the commits checked in section 3. |
| `vendor/intermediate_curvature/`, `vendor/reifenberg_cheeger_colding/` | the sources (230 and 121 Lean files) of the author's two supporting libraries, at the revisions recorded in their `VENDORED.md`; only comments were edited (code checked byte-identical), file hashes in `SHA256SUMS` |
| Lean toolchain | `leanprover/lean4:v4.36.0-rc2` (Lean commit `b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`), installed by elan |
| Mathlib | `2658fa596a2dd836c4fde9c8b9b765966799703e`; its dependencies are pinned in `lake-manifest.json` |

**Mathlib artifacts used in section 3.**
- They are the upstream Mathlib cache for the pinned revision, fetched by each run with `lake exe cache get`.
- Everything else was compiled from source in each run: this library, the examples, both vendored libraries, the
  bridge, the challenges and the solutions.
- `lake check` (check 7) re-checks Mathlib's constants too, through Lean's kernel, so the cached artifacts are not
  trusted for the kernel check.

## 3. Checks on this release

The checks ran on GitHub-hosted Linux runners (`ubuntu-24.04`), from a fresh clone, on 2026-12-21, with the two
workflows in `.github/workflows/` ("Build and checks": jobs `build` and `kernel-check`; "Comparator": jobs `lectures`
and `independent`). They ran on the private pre-release history of this repository, on a tree whose Lean files,
configurations, scripts and comparator settings are identical to this one. The workflows run again on every push that
changes code; the README badges show the latest result.

| # | Check | Command | Result |
|---|---|---|---|
| 1 | Build of the library, the examples, the bridge and the vendored libraries | `lake build` | **passed**: 9,886 jobs, 0 errors, no `sorry` |
| 2 | Axiom audit of every constant of the library, the vendored libraries, the examples and the bridge | `lake env lean scripts/AxiomAudit.lean` | **passed**: 19,372 constants (14,736 theorems), 96,975 constants reached, 0 unresolved; axioms exactly `propext`, `Classical.choice`, `Quot.sound` |
| 3 | Challenges and solutions compile | `lake build Challenge Solution IndependentLectures` | **passed** |
| 4 | Per-lecture challenges, local comparison | `scripts/Dump{Challenge,Solution}.lean`, `scripts/compare_challenges.py` | **passed**: 252 theorems, kernel types identical, standard axioms only |
| 5 | Independent headline results, local comparison | `scripts/DumpIndependent{Challenge,Solution}.lean`, `scripts/compare_challenges.py` | **passed**: 5 theorems and the 5 specification definitions identical, standard axioms only |
| 6 | Kernel replay of every project constant | `lake env lean --run scripts/ReplayAll.lean RicciGeometry RicciGeometryExamples CatalogueBridges` | **passed**: 1,335 modules, 19,376 constants re-checked by Lean's kernel |
| 7 | Export and replay of everything, Mathlib included, through Lean's kernel | `lake check` | **passed**: "Lean default kernel accepts the solution"; axioms `propext`, `Quot.sound`, `Classical.choice` |
| 8 | Per-lecture challenges | `lake comparator --config comparator.json`, then with `--paranoid` | **passed**: statements match. The solution (85,858 declarations) is accepted by the Lean paranoid kernel, lean4lean, nanoda, con-leche and con-ron |
| 9 | Independent headline results | `lake comparator --config comparator-independent.json`, then with `--paranoid` | **passed**: statements match. The solution (66,343 declarations) is accepted by the same five checkers |

Checks 1–6 also passed locally on macOS (Apple M1) on an earlier tree of this release, before the comment-only
cleanup.

## 4. Review status and AI assistance

- **Authorship.** The library, the catalogue and the verification scripts were produced with AI assistance (Claude
  models in Claude Code), under the author's direction and rulings on scope and readings.
- **Proofs** are checked by Lean's kernel (sections 3 and 5).
- **Meaning of the statements**, that they say what the notes say, was checked by independent AI reviewers:
  - during development, every result was audited against the notes;
  - four fresh reviewers then audited the catalogue: two against the rendered pages of the notes, and two against the
    Lean declarations with every definition expanded. All findings were fixed and re-reviewed;
  - five headline results were also specified blind (section 1).
- **The author** has read the catalogue and revised the lecture notes in response, but has not yet reviewed every Lean
  statement line by line.
- **Differences from the notes** are stated in the catalogue's coloured remarks. The results not formalized are listed
  in its last section.
- **Development history.** Earlier, the whole library was replayed module by module through Lean's kernel. A later
  cleanup changed only proof text, and was checked to leave every statement and definition unchanged. These working
  records are not part of this release.

## 5. Not run, or not completed

| Check | Status |
|---|---|
| `lake check --paranoid`: the full export (Mathlib included, 438,733 declarations) replayed by Lean's kernel and the bundled external checkers | **four of its five checkers passed** (2026-12-23, GitHub-hosted runner with 16 GB of memory and 32 GB of swap, workflow `.github/workflows/paranoid.yml`, [run 51389622342](https://github.com/gioacchinoantonelli152/lean-comparison-geometry/actions/runs/51389622342), same Lean tree). The Lean paranoid kernel, lean4lean, con-leche, con-ron and Lean's default kernel **accepted** the full export. nanoda did not finish: after about two hours it aborted with a stack overflow in one of its threads (exit code 134), without reporting any declaration as ill-typed. nanoda did accept the solutions of checks 8–9, which contain every cited result and its dependencies. |
| Comparison of the toolchain binaries with upstream hashes | **not run**; elan downloads the official release |

## 6. Commands

```bash
lake exe cache get
lake build
lake env lean scripts/AxiomAudit.lean
lake build Challenge Solution IndependentLectures
lake env lean scripts/DumpChallenge.lean > Challenge.dump
lake env lean scripts/DumpSolution.lean > Solution.dump
python3 scripts/compare_challenges.py Challenge.dump Solution.dump
lake env lean scripts/DumpIndependentChallenge.lean > IChallenge.dump
lake env lean scripts/DumpIndependentSolution.lean > ISolution.dump
python3 scripts/compare_challenges.py IChallenge.dump ISolution.dump
lake env lean --run scripts/ReplayAll.lean RicciGeometry RicciGeometryExamples CatalogueBridges
# on Linux with bubblewrap:
lake comparator --config comparator.json --paranoid
lake comparator --config comparator-independent.json --paranoid
lake check
lake check --paranoid   # nanoda did not finish (section 5)
```
