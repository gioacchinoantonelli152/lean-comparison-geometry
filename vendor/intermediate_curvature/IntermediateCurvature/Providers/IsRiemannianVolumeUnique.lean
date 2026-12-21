module

public import IntermediateCurvature.Statement.IsRiemannianVolume
public import IntermediateCurvature.Foundations.RiemannianVolume

/-!
# Provider for `IntermediateCurvature.Statement.IsRiemannianVolumeUnique`
-/

@[expose] public section

open Bundle Manifold FiberBundle VectorField MeasureTheory
open scoped RealInnerProductSpace ContDiff Manifold ENNReal

universe u

namespace IntermediateCurvature.Providers

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Provider: the Riemannian volume measure is unique (connected `M`). -/
theorem isRiemannianVolume_unique {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M] {μ ν : Measure M}
    (hμ : IsRiemannianVolume n M μ) (hν : IsRiemannianVolume n M ν) : μ = ν :=
  isRiemannianVolume_unique_aux hμ hν

end IntermediateCurvature.Providers
