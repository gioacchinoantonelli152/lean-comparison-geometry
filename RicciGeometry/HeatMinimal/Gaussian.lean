module

public import RicciGeometry.HeatMinimal.Assembly
public import RicciGeometry.Heat.HeatKernelMinimal

/-!
# Theorem 11.6 (3) for the minimal heat kernel, unconditional

`li_yau_gaussian_minimal_holds`: the conditional wrapper `li_yau_gaussian_minimal` applied to
`heatKernelInput_holds`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M] {μ : Measure M}

/-- **Theorem 11.6 (3) for the minimal heat kernel**, unconditional. -/
theorem li_yau_gaussian_minimal_holds (hn : 1 ≤ n) (hRic : RicciGE n M 0)
    (hμ : IsRiemannianVolume n M μ) :
    ∃ H : M → M → ℝ → ℝ, IsHeatKernel n μ H ∧
      (∀ H' : M → M → ℝ → ℝ, IsFundamentalSolution n μ H' → ∀ x y t, 0 < t → H x y t ≤ H' x y t) ∧
      ∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ (x y : M) {t : ℝ}, 0 < t →
        (lyGaussConst n ε)⁻¹ / √(ballVolume μ x (√t) * ballVolume μ y (√t)) *
            Real.exp (-(edist x y).toReal ^ 2 / ((4 - ε) * t)) ≤ H x y t ∧
          H x y t ≤ lyGaussConst n ε / √(ballVolume μ x (√t) * ballVolume μ y (√t)) *
            Real.exp (-(edist x y).toReal ^ 2 / ((4 + ε) * t)) :=
  li_yau_gaussian_minimal heatKernelInput_holds hn hRic hμ

end RicciGeometry
