module

public import IntermediateCurvature.Statement.IsRiemannianVolume
public import IntermediateCurvature.Foundations.RiemannianVolume

/-!
# Provider for `IntermediateCurvature.Statement.IsRiemannianVolumeEuclidean`
-/

@[expose] public section

open Bundle Manifold FiberBundle VectorField MeasureTheory
open scoped RealInnerProductSpace ContDiff Manifold ENNReal

universe u

namespace IntermediateCurvature.Providers

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Provider: Lebesgue measure is the Riemannian volume of Euclidean space. -/
theorem isRiemannianVolume_euclidean (n : ℕ) :
    IsRiemannianVolume n (𝔼 n) (volume : Measure (𝔼 n)) :=
  isRiemannianVolume_euclidean_aux n

end IntermediateCurvature.Providers
