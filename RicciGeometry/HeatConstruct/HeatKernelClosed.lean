module

public import RicciGeometry.HeatConstruct.KernelSmoothSol
public import RicciGeometry.HeatConstruct.PositivityStrict
public import RicciGeometry.HeatConstruct.SpectralCountable
public import RicciGeometry.Heat.GaussianLower

/-!
# Existence of the heat kernel on closed manifolds with `Ric ≥ 0`

* `exists_isHeatKernel_closed`: on a closed connected Riemannian manifold with `Ric ≥ 0` and `n ≥ 1`
  there is a heat kernel (`IsHeatKernel`) of mass one. It is the eigenfunction expansion
  `H(x,y,t) = vol⁻¹ + Σ e^{-λ_i t} φ_i(x) φ_i(y)`:
  - eigenbasis: compact Green operator;
  - eigenfunction regularity and bounds;
  - summability;
  - kernel series, initial condition, smoothness and heat equation;
  - positivity: maximum principle, plus the Li–Yau Harnack inequality for strict positivity.
  `Ric ≥ 0` is used only for strict positivity.
* `li_yau_gaussian_closed`: Thm 11.6(3), the two-sided Gaussian bounds, for this kernel. It is
  unconditional on closed connected manifolds with `Ric ≥ 0`; the general statement for the minimal
  kernel stays conditional on `HeatKernelInput`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [ConnectedSpace M] {μ : Measure M}

/-- **Existence of the heat kernel on a closed manifold with `Ric ≥ 0`**: there is a heat kernel of
mass one. -/
theorem exists_isHeatKernel_closed (hn : 1 ≤ n) (hRic : RicciGE n M 0)
    (hμ : IsRiemannianVolume n M μ) :
    ∃ H : M → M → ℝ → ℝ, IsHeatKernel n μ H ∧ ∀ y t, 0 < t → ∫ x, H x y t ∂μ = 1 := by
  obtain ⟨ι, hι, b, ν, hν, heig, -⟩ := heatSpec_exists_hilbertBasis_countable hn hμ
  have := heatL2_isFiniteMeasure hμ
  have := heatL2_isOpenPosMeasure hμ
  have hD := heatEigS_kernelData hn hμ b ν hν heig
  have hpos : ∀ x y t, 0 < t →
      0 < heatKer μ (fun i ↦ ⇑(heatEigFun hn hμ b ν i)) (fun i ↦ (ν i)⁻¹) x y t :=
    fun x y t ht ↦ heatPos_ker_pos_of_regular hRic hD
      (heatPos_smooth_expansion hn hμ b ν hν heig) (heatKSm_hsm hn hμ b ν hν heig)
      (heatKSm_hheat hn hμ b ν hν heig) (heatKSm_hS2 hn hμ b ν hν heig)
      (heatKSm_hS hn hμ b ν hν heig) (heatKSm_heat hn hμ b ν hν heig) x y ht
  have hF := heatKSm_isFundamentalSolution hn hμ b ν hν heig hpos
  refine ⟨heatKer μ (fun i ↦ ⇑(heatEigFun hn hμ b ν i)) (fun i ↦ (ν i)⁻¹),
    { smooth := hF.smooth
      pos := hF.pos
      symm := fun x y t _ ↦ heatKer_symm x y t
      heat := hF.heat
      semigroup := fun x y t s ht hs ↦ heatKer_semigroup hD ht hs x y
      integrable := fun y t ht ↦ heatKer_integrable hD ht y
      mass_le := fun y t ht ↦ (heatKer_mass hD ht y).le
      initial := hF.initial }, fun y t ht ↦ heatKer_mass hD ht y⟩

/-- **Theorem 11.6 (3) on closed manifolds**, unconditional: on a closed connected Riemannian
manifold with `Ric ≥ 0` and `n ≥ 1`, the constructed heat kernel satisfies the two-sided Li–Yau
Gaussian bounds. -/
theorem li_yau_gaussian_closed (hn : 1 ≤ n) (hRic : RicciGE n M 0)
    (hμ : IsRiemannianVolume n M μ) :
    ∃ H : M → M → ℝ → ℝ, IsHeatKernel n μ H ∧ (∀ y t, 0 < t → ∫ x, H x y t ∂μ = 1) ∧
      ∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ (x y : M) {t : ℝ}, 0 < t →
        (lyGaussConst n ε)⁻¹ / √(ballVolume μ x (√t) * ballVolume μ y (√t)) *
            Real.exp (-(edist x y).toReal ^ 2 / ((4 - ε) * t)) ≤ H x y t ∧
          H x y t ≤ lyGaussConst n ε / √(ballVolume μ x (√t) * ballVolume μ y (√t)) *
            Real.exp (-(edist x y).toReal ^ 2 / ((4 + ε) * t)) := by
  obtain ⟨H, hH, hmass⟩ := exists_isHeatKernel_closed hn hRic hμ
  exact ⟨H, hH, hmass, fun hε0 hε1 x y _ ht ↦ li_yau_gaussian hn hRic hμ hH hmass hε0 hε1 x y ht⟩

end RicciGeometry
