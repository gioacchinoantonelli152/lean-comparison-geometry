module

public import RicciGeometry.HeatMinimal.LimitSmooth
public import RicciGeometry.HeatMinimal.LimitInitial
public import RicciGeometry.HeatMinimal.Positivity
public import RicciGeometry.Heat.HeatKernel

/-!
# Assembly of the minimal heat kernel, curvature-free part

For a Riemannian volume `μ` on a connected `M` and an exhaustion `Ω` (`IsHmExhaustion`):

* `minHeatKer_pos`: strict positivity of `minHeatKer hμ Ω`, from the strict positivity of the Dirichlet
  kernel of a connected precompact `Ω k` containing both points (`hmHeatKer_pos`);
* `minHeatKer_isHeatKernel`: `minHeatKer hμ Ω` has all eight fields of `IsHeatKernel`;
* `heatKernelInput_of_massOne`: the body of `HeatKernelInput` for this manifold, with stochastic
  completeness of `minHeatKer hμ Ω` as an explicit hypothesis (discharged in `Assembly.lean`).

No hypothesis `1 ≤ n` occurs anywhere in the chain (Dirichlet kernels, limit, minimality, positivity),
so the case `n = 0` needs no separate treatment.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Manifold Bundle Filter Metric Function
open scoped ENNReal Manifold ContDiff Topology

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [ConnectedSpace M] [SigmaCompactSpace M] {Ω : ℕ → Set M}

/-- **Strict positivity** of the minimal heat kernel (field `pos` of `IsHeatKernel`). -/
theorem minHeatKer_pos (hμ : IsRiemannianVolume n M μ) (hΩ : IsHmExhaustion Ω) :
    ∀ x y t, 0 < t → 0 < minHeatKer hμ Ω x y t := by
  intro x y t ht
  obtain ⟨k, hk⟩ := hΩ.2 {x, y} (Set.toFinite _).isCompact
  exact (hmHeatKer_pos hμ (hΩ.1 k).1 (hΩ.1 k).2.2.1 (hΩ.1 k).2.1 x (hk (by simp)) y
    (hk (by simp)) t ht).trans_le (hmHeatKer_le_minHeatKer hμ hΩ k x y t)

/-- **The minimal heat kernel is a heat kernel**: all eight fields of `IsHeatKernel`. -/
theorem minHeatKer_isHeatKernel (hμ : IsRiemannianVolume n M μ) (hΩ : IsHmExhaustion Ω) :
    IsHeatKernel n μ (minHeatKer hμ Ω) where
  smooth := minHeatKer_smooth hμ hΩ
  pos := minHeatKer_pos hμ hΩ
  symm := minHeatKer_symm hμ Ω
  heat := minHeatKer_heat hμ hΩ
  semigroup := minHeatKer_semigroup hμ hΩ
  integrable := minHeatKer_integrable hμ hΩ
  mass_le := minHeatKer_mass_le hμ hΩ
  initial := minHeatKer_initial hμ hΩ

/-- **The body of `HeatKernelInput` for one manifold**, given an exhaustion `Ω` and, as an explicit
hypothesis, the stochastic completeness of `minHeatKer hμ Ω` on complete manifolds with Ricci curvature
bounded below. -/
theorem heatKernelInput_of_massOne (hμ : IsRiemannianVolume n M μ) (hΩ : IsHmExhaustion Ω)
    (hmass1 : CompleteSpace M → (∃ κ : ℝ, RicciGE n M κ) →
      ∀ y t, 0 < t → ∫ x, minHeatKer hμ Ω x y t ∂μ = 1) :
    ∃ H : M → M → ℝ → ℝ, IsHeatKernel n μ H ∧
      (∀ H' : M → M → ℝ → ℝ, IsFundamentalSolution n μ H' → ∀ x y t, 0 < t → H x y t ≤ H' x y t) ∧
      (CompleteSpace M → (∃ κ : ℝ, RicciGE n M κ) → ∀ y t, 0 < t → ∫ x, H x y t ∂μ = 1) :=
  ⟨minHeatKer hμ Ω, minHeatKer_isHeatKernel hμ hΩ, fun H' hH' ↦ minHeatKer_le hμ hΩ H' hH',
    hmass1⟩

end RicciGeometry
