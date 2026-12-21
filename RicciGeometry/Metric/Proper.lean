module

public import Batteries.Tactic.Alias
public import IntermediateCurvature.Metric.LengthSpaceRiemannian

/-!
# Complete Riemannian manifolds are proper (interface)

Source: `intermediate_curvature` at `66f98e17`.
-/

public section

namespace RicciGeometry

/-- Closed balls of finite radius in a complete connected Riemannian manifold are compact. -/
alias isCompact_closedEBall := IntermediateCurvature.isCompact_closedEBall_of_isRiemannianManifold

end RicciGeometry
