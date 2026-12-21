module

public import Batteries.Tactic.Alias
public import ReifenbergCheegerColding.Frozen.GHEDist
public import ReifenbergCheegerColding.Frozen.GHSourceFormula
public import ReifenbergCheegerColding.Metric.GHApproximation

/-!
# Extended Gromov–Hausdorff distance (interface)

Convention: `ReifenbergCheegerColding.ghEDist X Y ∈ [0, ∞]` is the infimum, over metric spaces `Z`
and isometric embeddings of `X` and `Y` into `Z`, of the Hausdorff distance of the images (plain
Hausdorff normalization, no compactness assumed; balls are coerced to subtypes). It is not linked
to Mathlib's `GromovHausdorff.ghDist` in any source. Source: `reifenberg_cheeger_colding` at
`83231d8c`.
-/

public section

namespace RicciGeometry

/-- The source characterization of `ghEDist` (Gigli–Violo Definitions 4.11–4.12). -/
alias ghEDist_source_formula := ReifenbergCheegerColding.ghEDist_source_formula

/-- A bound `d_GH(X, Y) < r` gives a `2r`-approximation `X → Y`. -/
alias exists_approximation_of_ghEDist_lt := ReifenbergCheegerColding.exists_approximation_of_ghEDist_lt

end RicciGeometry
