module

public import RicciGeometry.Heat.GaussianLower

/-!
# Theorem 11.6 (3) for the minimal heat kernel

The wrapper: given `HeatKernelInput` (proved as `heatKernelInput_holds` in
`HeatMinimal/Assembly.lean`; the unconditional form is `li_yau_gaussian_minimal_holds` in
`HeatMinimal/Gaussian.lean`)
(existence of the minimal heat kernel on connected Riemannian manifolds and its stochastic completeness on
complete manifolds with Ricci curvature bounded below), the minimal heat kernel of a complete connected
manifold with `Ric ≥ 0` (`n ≥ 1`) satisfies the Gaussian bounds of `li_yau_gaussian` for every `0 < ε < 1`.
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

/-- **Theorem 11.6 (3) for the minimal heat kernel** (from `HeatKernelInput`, which is proved):
on a complete connected `M` with `Ric ≥ 0` (`n ≥ 1`) there is a heat kernel `H` (`IsHeatKernel`), minimal among
the positive fundamental solutions, satisfying for all `0 < ε < 1` the two-sided Gaussian bounds of
`li_yau_gaussian` with `C = lyGaussConst n ε`. -/
theorem li_yau_gaussian_minimal (hin : HeatKernelInput.{u}) (hn : 1 ≤ n) (hRic : RicciGE n M 0)
    (hμ : IsRiemannianVolume n M μ) :
    ∃ H : M → M → ℝ → ℝ, IsHeatKernel n μ H ∧
      (∀ H' : M → M → ℝ → ℝ, IsFundamentalSolution n μ H' → ∀ x y t, 0 < t → H x y t ≤ H' x y t) ∧
      ∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ (x y : M) {t : ℝ}, 0 < t →
        (lyGaussConst n ε)⁻¹ / √(ballVolume μ x (√t) * ballVolume μ y (√t)) *
            Real.exp (-(edist x y).toReal ^ 2 / ((4 - ε) * t)) ≤ H x y t ∧
          H x y t ≤ lyGaussConst n ε / √(ballVolume μ x (√t) * ballVolume μ y (√t)) *
            Real.exp (-(edist x y).toReal ^ 2 / ((4 + ε) * t)) := by
  obtain ⟨H, hH, hmin, hmass⟩ := hin n M μ hμ
  exact ⟨H, hH, hmin, fun hε0 hε1 x y _ ht ↦
    li_yau_gaussian hn hRic hμ hH (hmass inferInstance ⟨0, hRic⟩) hε0 hε1 x y ht⟩

end RicciGeometry
