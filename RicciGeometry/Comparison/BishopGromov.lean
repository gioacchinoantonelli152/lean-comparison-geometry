module

public import Batteries.Tactic.Alias
public import RicciGeometry.Curvature
public import RicciGeometry.Volume
public import IntermediateCurvature.Geometry.BishopGromov2

/-!
# Bishop–Gromov volume comparison (interface)

Relative volume comparison for `Ric ≥ (n − 1)κ` with `κ ≤ 0`, in dimension `n = m + 1 ≥ 2`
(the source proves only `κ ≤ 0`). Source: `intermediate_curvature` at `66f98e17`.
-/

public section

namespace RicciGeometry

/-- **Bishop–Gromov** (relative form, `κ ≤ 0`): `r ↦ μ(B_r(p)) / V_κ(r)` is antitone on `(0, ∞)`. -/
alias bishopGromov_antitone := IntermediateCurvature.antitoneOn_measure_eball_div_volModel

end RicciGeometry
