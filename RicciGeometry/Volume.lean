module

public import Batteries.Tactic.Alias
public import IntermediateCurvature.Statement.IsRiemannianVolume
public import IntermediateCurvature.Statement.ExistsIsRiemannianVolume
public import IntermediateCurvature.Statement.IsRiemannianVolumeUnique
public import IntermediateCurvature.Geometry.ModelSpace

/-!
# Riemannian volume (interface)

Convention: the Riemannian volume of `(M, g)` is the measure characterized in charts,
`IntermediateCurvature.IsRiemannianVolume n M μ`: for every preferred chart `φ_x = extChartAt x` and
measurable `A ⊆ dom φ_x`, `μ A = ∫_{φ_x(A)} √det(g_ij) dy` against Lebesgue measure on `ℝⁿ`.
It exists and is unique on connected `M` (below). The model volume of a ball of radius `r` in the
`n`-dimensional space form of curvature `κ` is `IntermediateCurvature.volModel n κ r`.

Source: `intermediate_curvature` at `66f98e1782a298452c0dd70fdaba40ae39631109`.
-/

public section

namespace RicciGeometry

/-- Existence of the Riemannian volume measure on a connected manifold. -/
alias exists_isRiemannianVolume := IntermediateCurvature.exists_isRiemannianVolume

/-- Uniqueness of the Riemannian volume measure on a connected manifold. -/
alias isRiemannianVolume_unique := IntermediateCurvature.isRiemannianVolume_unique

end RicciGeometry
