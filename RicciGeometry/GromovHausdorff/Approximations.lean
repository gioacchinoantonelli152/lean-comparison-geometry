module

public import Batteries.Tactic.Alias
public import IntermediateCurvature.Metric.GHApprox
public import IntermediateCurvature.Metric.Gromov
public import IntermediateCurvature.Metric.GromovApprox

/-!
# Pointed GH approximations and Gromov precompactness (interface)

Conventions (from `intermediate_curvature`, `Metric/GHApprox.lean`), all with **closed** balls:
* `IntermediateCurvature.DistortionLE f S ε`: `|d(f x, f x') − d(x, x')| ≤ ε` on `S`;
* `IntermediateCurvature.IsPointedApprox f a b T ε`: `f` maps `B̄_T(a)` into `B̄_T(b)`, `f a = b`,
  distortion `≤ ε` on `B̄_T(a)`, and `f(B̄_T(a))` is `ε`-dense in `B̄_T(b)`;
* `IntermediateCurvature.PointedConverges z x`: pointed convergence through such approximations
  with radii `→ ∞` and errors `→ 0`;
* `IntermediateCurvature.IsGeodesicSpace Y`.
There is no GH distance as a number in this source; for that see `GromovHausdorff.Distance`.
-/

public section

namespace RicciGeometry

/-- **Gromov precompactness** for uniformly totally bounded pointed proper geodesic spaces. -/
alias gromovPrecompactness := IntermediateCurvature.gromovPrecompactness

end RicciGeometry
