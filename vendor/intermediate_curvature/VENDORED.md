# Vendored sources: `intermediate_curvature`

This folder contains the Lean sources of a supporting library from the author's related formalization projects, so
that this repository builds on its own. Its namespace, `IntermediateCurvature`, is unchanged.

| | |
|---|---|
| Source | the author's project `intermediate_curvature`, at revision `66f98e1782a298452c0dd70fdaba40ae39631109` |
| Files | 230 of the project's 273 Lean files: the modules this library imports, directly or indirectly. It also includes `IndependentChallenge.lean`, the source project's blind specification of the basic Riemannian notions, which `IndependentLectures/` reuses. |
| Changes | **Comments only.** In 136 files, comments were edited to remove internal development labels. The Lean code of every file, with comments removed, is byte-identical to the source revision; this was checked mechanically. `SHA256SUMS` lists the hashes of the files as shipped. `lakefile.toml` is new and declares only these modules. |
| License | Apache License 2.0. Its own `LICENSE` and `NOTICE` are included unchanged; that `NOTICE` mentions documents of the source project (`docs/AI-ASSISTANCE.md`, `docs/SOURCES.md`, `docs/quantitative-statements.pdf`) that are not part of this folder. |

Some of these modules (folder `Conditional/` and `Analysis/Cor32.lean`) contain conditional results of the source
project, stated with named hypotheses (`…Input`). None of the results cited in this repository's catalogue or
challenges assumes such a hypothesis.
