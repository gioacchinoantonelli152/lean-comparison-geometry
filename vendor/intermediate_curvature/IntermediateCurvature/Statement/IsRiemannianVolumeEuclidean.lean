--
module

public import IntermediateCurvature.Statement.IsRiemannianVolume
public import IntermediateCurvature.Providers.IsRiemannianVolumeEuclidean

@[expose] public section

open Bundle Manifold FiberBundle VectorField MeasureTheory
open scoped RealInnerProductSpace ContDiff Manifold ENNReal

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Sanity: Lebesgue measure is the Riemannian volume of Euclidean space. -/
theorem isRiemannianVolume_euclidean (n : ℕ) :
    IsRiemannianVolume n (𝔼 n) (volume : Measure (𝔼 n)) :=
--
by apply IntermediateCurvature.Providers.isRiemannianVolume_euclidean <;> assumption
--
--
end IntermediateCurvature
--
