module

public import RicciGeometry.HeatConstruct.KernelSmoothHeat

/-!
# The Laplacian of an eigen-series

For the concrete eigenfunctions `φ_i`, a smooth function `c₀ + ∑ β_i φ_i` with uniformly summably
bounded terms (and `λ_i β_i φ_i`) has Laplacian `∑ -λ_i β_i φ_i`.  The proof is by the weak form:
both sides are continuous and, by Green's identity and `Δ φ_i = -λ_i φ_i`, integrate to the same value
against every smooth function.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [ConnectedSpace M] {μ : Measure M} {ι : Type*} [Countable ι]

/-- **Laplacian of an eigen-series**, by the weak form. -/
theorem heatKSm_rlap_series (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    (b : HilbertBasis ι ℝ (heatL2Zero hμ)) (ν : ι → ℝ) (hν : ∀ i, 0 < ν i)
    (heig : ∀ i, heatGreenOp hn hμ (b i) = ν i • b i) (c₀ : ℝ) (β u u' : ι → ℝ)
    (hu : Summable u) (hu' : Summable u')
    (hβ : ∀ i z, |β i * heatEigFun hn hμ b ν i z| ≤ u i)
    (hβ' : ∀ i z, |(ν i)⁻¹ * β i * heatEigFun hn hμ b ν i z| ≤ u' i)
    (hs : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞
      (fun z => c₀ + ∑' i, β i * heatEigFun hn hμ b ν i z)) (x : M) :
    rlap (𝔼 n) (fun z => c₀ + ∑' i, β i * heatEigFun hn hμ b ν i z) x =
      ∑' i, -((ν i)⁻¹ * β i) * heatEigFun hn hμ b ν i x := by
  have := heatL2_isFiniteMeasure hμ
  have := heatL2_isOpenPosMeasure hμ
  set s : M → ℝ := fun z => c₀ + ∑' i, β i * heatEigFun hn hμ b ν i z with hsdef
  set v : M → ℝ := fun z => ∑' i, -((ν i)⁻¹ * β i) * heatEigFun hn hμ b ν i z with hvdef
  have hvc : Continuous v := continuous_tsum
    (fun i => continuous_const.mul (heatEigFun hn hμ b ν i).continuous) hu'
    (fun i z => by rw [Real.norm_eq_abs, neg_mul, abs_neg]; exact hβ' i z)
  have hsm2 := heatSpec_contMDiff_rlap hs
  have hweak : ∀ ψ : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ ψ →
      ∫ z, (rlap (𝔼 n) s z - v z) * ψ z ∂μ = 0 := by
    intro ψ hψ
    have hrψ := heatSpec_contMDiff_rlap hψ
    obtain ⟨Br, hBr⟩ := (isCompact_univ).exists_bound_of_continuousOn hrψ.continuous.continuousOn
    obtain ⟨Bψ, hBψ⟩ := (isCompact_univ).exists_bound_of_continuousOn hψ.continuous.continuousOn
    have hBr' : ∀ z, |rlap (𝔼 n) ψ z| ≤ |Br| := fun z => by
      have := hBr z (mem_univ z)
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_abs_self _)
    have hBψ' : ∀ z, |ψ z| ≤ |Bψ| := fun z => by
      have := hBψ z (mem_univ z)
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_abs_self _)
    have i1 : Integrable (fun z => rlap (𝔼 n) s z * ψ z) μ :=
      heatKInit_integrable (hsm2.continuous.mul hψ.continuous)
    have i2 : Integrable (fun z => v z * ψ z) μ := heatKInit_integrable (hvc.mul hψ.continuous)
    simp_rw [sub_mul]
    rw [integral_sub i1 i2, sub_eq_zero]
    -- left side: Green's identity
    have L : ∫ z, rlap (𝔼 n) s z * ψ z ∂μ = ∫ z, s z * rlap (𝔼 n) ψ z ∂μ := by
      have := integral_mul_rlap_comm hμ (f := ψ) (h := s) (hψ.of_le (by simp))
        (hs.of_le (by simp)) (HasCompactSupport.of_compactSpace _)
        (HasCompactSupport.of_compactSpace _)
      rw [← this]
      exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
    have h1 : ∫ z, rlap (𝔼 n) ψ z ∂μ = 0 := by
      have := integral_mul_rlap_comm hμ (f := fun _ : M => (1 : ℝ)) (h := ψ)
        (contMDiff_const (n := 2)) (hψ.of_le (by simp))
        (HasCompactSupport.of_compactSpace _) (HasCompactSupport.of_compactSpace _)
      simpa [rlap_const] using this
    have hexp : ∀ z, s z * rlap (𝔼 n) ψ z =
        c₀ * rlap (𝔼 n) ψ z + ∑' i, (β i * heatEigFun hn hμ b ν i z) * rlap (𝔼 n) ψ z := by
      intro z
      simp only [hsdef]
      rw [add_mul, ← tsum_mul_right]
    have hfc : ∀ i, Continuous (fun z => (β i * heatEigFun hn hμ b ν i z) * rlap (𝔼 n) ψ z) :=
      fun i => (continuous_const.mul (heatEigFun hn hμ b ν i).continuous).mul hrψ.continuous
    have hbd : ∀ i z, |(β i * heatEigFun hn hμ b ν i z) * rlap (𝔼 n) ψ z| ≤ u i * |Br| := by
      intro i z
      rw [abs_mul]
      exact mul_le_mul (hβ i z) (hBr' z) (abs_nonneg _) ((abs_nonneg _).trans (hβ i z))
    have int1 : Integrable (fun z => c₀ * rlap (𝔼 n) ψ z) μ :=
      heatKInit_integrable (continuous_const.mul hrψ.continuous)
    have int2 := heatKer_integrable_tsum (μ := μ) hfc (hu.mul_right |Br|) hbd
    have R1 : ∫ z, s z * rlap (𝔼 n) ψ z ∂μ =
        ∑' i, β i * (-(ν i)⁻¹ * ∫ z, ψ z * heatEigFun hn hμ b ν i z ∂μ) := by
      simp_rw [hexp]
      rw [integral_add int1 int2, integral_const_mul, h1,
        heatKer_integral_tsum hfc (hu.mul_right |Br|) hbd, mul_zero, zero_add]
      refine tsum_congr fun i => ?_
      have e : ∀ z, (β i * heatEigFun hn hμ b ν i z) * rlap (𝔼 n) ψ z =
          β i * (rlap (𝔼 n) ψ z * heatEigFun hn hμ b ν i z) := fun z => by ring
      simp_rw [e]
      rw [integral_const_mul, heatKInit_green hn hμ b ν hν heig hψ i]
    -- right side
    have hvψ : ∀ z, v z * ψ z =
        ∑' i, (-((ν i)⁻¹ * β i) * heatEigFun hn hμ b ν i z) * ψ z := by
      intro z
      simp only [hvdef]
      rw [← tsum_mul_right]
    have hfc2 : ∀ i, Continuous (fun z => (-((ν i)⁻¹ * β i) * heatEigFun hn hμ b ν i z) * ψ z) :=
      fun i => (continuous_const.mul (heatEigFun hn hμ b ν i).continuous).mul hψ.continuous
    have hbd2 : ∀ i z, |(-((ν i)⁻¹ * β i) * heatEigFun hn hμ b ν i z) * ψ z| ≤ u' i * |Bψ| := by
      intro i z
      rw [abs_mul, neg_mul, abs_neg]
      exact mul_le_mul (hβ' i z) (hBψ' z) (abs_nonneg _) ((abs_nonneg _).trans (hβ' i z))
    have R2 : ∫ z, v z * ψ z ∂μ =
        ∑' i, -((ν i)⁻¹ * β i) * ∫ z, ψ z * heatEigFun hn hμ b ν i z ∂μ := by
      simp_rw [hvψ]
      rw [heatKer_integral_tsum hfc2 (hu'.mul_right |Bψ|) hbd2]
      refine tsum_congr fun i => ?_
      have e : ∀ z, (-((ν i)⁻¹ * β i) * heatEigFun hn hμ b ν i z) * ψ z =
          -((ν i)⁻¹ * β i) * (ψ z * heatEigFun hn hμ b ν i z) := fun z => by ring
      simp_rw [e]
      rw [integral_const_mul]
    rw [L, R1, R2]
    refine tsum_congr fun i => ?_
    ring
  have hg := heatKSm_fundamental (n := n) (μ := μ) (g := fun z => rlap (𝔼 n) s z - v z)
    (hsm2.continuous.sub hvc) hweak x
  exact sub_eq_zero.1 hg

end RicciGeometry
