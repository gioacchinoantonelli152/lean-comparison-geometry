module

public import Batteries.Tactic.Alias
public import RicciGeometry.Curvature
public import RicciGeometry.Volume
public import IntermediateCurvature.Statement.Theorem12

/-!
# Volume growth under positive intermediate curvature (interface)

Theorem 1.2 of G. Antonelli, *Universal Volume Growth Bounds from Positive Intermediate
Curvature* (arXiv:2608.14507), open-ball form. The constants are specific reals built from
unspecified witnesses; no numerical bound is established. Source: `intermediate_curvature` at
`66f98e17`.
-/

public section

namespace RicciGeometry

/-- **Volume growth bound** from `Ric ≥ −δ²` and `C_{m+1} ≥ σ²` (open balls). -/
alias volumeGrowth_of_intermediateCurvature := IntermediateCurvature.theorem_1_2

end RicciGeometry
