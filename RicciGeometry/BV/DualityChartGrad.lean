module

public import RicciGeometry.BV.DualityChartIdentity

/-!
# The gradient pairing in a chart

For a smooth
function `ψ` with `tsupport ψ ⊆ P` (`P` compact in the chart domain), `ψ̃ = chartPush x₀ ψ` is a
smooth Euclidean function with compact support, and for an integrable `f₁` vanishing off `P`

`∫_M f₁ ⟪∇ψ, Z⟫ dμ = ∑_k ∫ (f̃₁ ∂_k ψ̃) g_k dy`

whenever, on `φ(P)`, `Z = ∑_k (g_k/√det g) Dφ⁻¹ e_k`
(`integral_mul_inner_rgrad`). The two instances of interest are `Z = X` (`g_k = V_k`,
`chartMollField` replaced by the field itself, `ζ = 1` near `φ(P)`) and `Z = X^{(j)}`
(`g_k = ρ_j ⋆ V_k`).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter Function
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

section Psi

variable {x₀ : M} {P : Set M} {ψ : M → ℝ}

theorem chartPush_eq_zero_of_tsupport (hψP : tsupport ψ ⊆ P) {y : 𝔼 n}
    (hy : y ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' P) : chartPush x₀ ψ y = 0 :=
  chartPush_eq_zero (fun z hz ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hz (hψP h)) hy

theorem contDiff_chartPush (hP : IsCompact P) (hPs : P ⊆ (chartAt (𝔼 n) x₀).source)
    (hψ : CMDiff ∞ ψ) (hψP : tsupport ψ ⊆ P) : ContDiff ℝ ∞ (chartPush (n := n) x₀ ψ) := by
  have hC := isCompact_chartImage hP hPs
  have hCT := chartImage_subset_target hPs
  refine contDiff_iff_contDiffAt.2 fun y ↦ ?_
  by_cases hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target
  · refine ((contDiffOn_comp_extChartAt_symm hψ x₀).contDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hy)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hy] with y' hy'
    exact chartPush_of_mem ψ hy'
  · have hyC : y ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' P := fun h ↦ hy (hCT h)
    have hev : chartPush x₀ ψ =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hyC] with y' hy'
      exact chartPush_eq_zero_of_tsupport hψP hy'
    exact contDiffAt_const.congr_of_eventuallyEq hev

theorem hasCompactSupport_chartPush (hP : IsCompact P) (hPs : P ⊆ (chartAt (𝔼 n) x₀).source)
    (hψP : tsupport ψ ⊆ P) : HasCompactSupport (chartPush (n := n) x₀ ψ) :=
  HasCompactSupport.intro (isCompact_chartImage hP hPs) fun _ hy ↦
    chartPush_eq_zero_of_tsupport hψP hy

/-- Pairing of the gradient with a vector given in the coordinate frame:
`⟪∇ψ, ∑ a_k Dφ⁻¹ e_k⟫ = ∑ a_k ∂_k ψ̃`. -/
theorem inner_rgrad_eq_sum (hP : IsCompact P) (hPs : P ⊆ (chartAt (𝔼 n) x₀).source)
    (hψ : CMDiff ∞ ψ) (hψP : tsupport ψ ⊆ P) {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) {Z : Π z : M, TangentSpace 𝓘(ℝ, 𝔼 n) z}
    (a : Fin n → ℝ)
    (hZ : Z ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) =
      ∑ k, a k • chartVec x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) (stdVec k)) :
    ⟪rgrad (E := 𝔼 n) ψ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y),
        Z ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)⟫ =
      ∑ k, a k * fderiv ℝ (chartPush x₀ ψ) y (stdVec k) := by
  have hdiff : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ψ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) :=
    (hψ _).mdifferentiableAt (by simp)
  have hev : chartPush x₀ ψ =ᶠ[𝓝 y] ψ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm := by
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hy] with y' hy'
    exact chartPush_of_mem ψ hy'
  rw [real_inner_comm, inner_rgrad_right, hZ, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, hev.fderiv_eq, fderiv_comp_extChartAt_symm_apply hy hdiff]

end Psi

section Pairing

variable {x₀ : M} {P : Set M} {ψ : M → ℝ} {f₁ : M → ℝ}

/-- The Euclidean pieces `f̃₁ ∂_k ψ̃` of the gradient pairing. -/
def chartGradPiece (x₀ : M) (f₁ ψ : M → ℝ) (k : Fin n) : (𝔼 n) → ℝ :=
  fun y ↦ chartPush x₀ f₁ y * fderiv ℝ (chartPush x₀ ψ) y (stdVec k)

theorem integrable_chartGradPiece (hμ : IsRiemannianVolume n M μ) (hP : IsCompact P)
    (hPs : P ⊆ (chartAt (𝔼 n) x₀).source) (hf : Integrable f₁ μ) (hfP : ∀ z ∉ P, f₁ z = 0)
    (hψ : CMDiff ∞ ψ) (hψP : tsupport ψ ⊆ P) (k : Fin n) :
    Integrable (chartGradPiece x₀ f₁ ψ k) (volume : Measure (𝔼 n)) := by
  have hψ1 : ContDiff ℝ 1 (chartPush x₀ ψ) :=
    (contDiff_chartPush hP hPs hψ hψP).of_le (by exact_mod_cast le_top)
  have hc := MollifyL1.continuous_fderiv_apply hψ1 (stdVec k)
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support
    (MollifyL1.hasCompactSupport_fderiv_apply (hasCompactSupport_chartPush hP hPs hψP) (stdVec k))
  exact (integrable_chartPush hμ hP hPs hf hfP).mul_bdd hc.aestronglyMeasurable
    (Eventually.of_forall hC)

/-- **Gradient pairing in a chart.** If, on `φ(P)`, `Z = ∑_k (g_k/√det g) Dφ⁻¹ e_k`, then
`∫_M f₁ ⟪∇ψ, Z⟫ dμ = ∑_k ∫ (f̃₁ ∂_k ψ̃) g_k dy`. -/
theorem integral_mul_inner_rgrad (hμ : IsRiemannianVolume n M μ) (hP : IsCompact P)
    (hPs : P ⊆ (chartAt (𝔼 n) x₀).source) (hf : Integrable f₁ μ) (hfP : ∀ z ∉ P, f₁ z = 0)
    (hψ : CMDiff ∞ ψ) (hψP : tsupport ψ ⊆ P) {Z : Π z : M, TangentSpace 𝓘(ℝ, 𝔼 n) z}
    (hZ : CMDiff ∞ (T% Z)) (g : Fin n → (𝔼 n) → ℝ)
    (hg : ∀ y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' P,
      Z ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) = ∑ k,
        (g k y / √(chartGram (n := n) x₀ y).det) •
          chartVec x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) (stdVec k))
    (hint : ∀ k, Integrable (fun y ↦ chartGradPiece x₀ f₁ ψ k y * g k y) (volume : Measure (𝔼 n))) :
    ∫ z, f₁ z * ⟪rgrad (E := 𝔼 n) ψ z, Z z⟫ ∂μ =
      ∑ k, ∫ y, chartGradPiece x₀ f₁ ψ k y * g k y := by
  have hT : MeasurableSet (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
    (isOpen_extChartAt_target x₀).measurableSet
  have hgr : CMDiff 1 (T% (rgrad (E := 𝔼 n) ψ)) := (cmdiff_infty_rgrad hψ).of_le (by simp)
  have hm : AEStronglyMeasurable (fun z ↦ f₁ z * ⟪rgrad (E := 𝔼 n) ψ z, Z z⟫) μ :=
    hf.aestronglyMeasurable.mul
      (continuous_inner_sections hgr (hZ.of_le (by simp))).aestronglyMeasurable
  have hz0 : ∀ z ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source, f₁ z = 0 := fun z hz ↦
    hfP z fun hzP ↦ hz (by rw [extChartAt_source]; exact hPs hzP)
  rw [integral_eq_chart_ae hμ x₀ hm (fun z hz ↦ by rw [hz0 z hz, zero_mul])]
  rw [← integral_finsetSum _ fun k _ ↦ hint k]
  have h0 : ∀ y, y ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target →
      ∑ k, chartGradPiece x₀ f₁ ψ k y * g k y = 0 := fun y hy ↦ by
    simp [chartGradPiece, chartPush_of_notMem f₁ hy]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (f := fun y ↦ ∑ k, chartGradPiece x₀ f₁ ψ k y * g k y) h0]
  refine setIntegral_congr_fun hT fun y hy ↦ ?_
  by_cases hyC : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' P
  · have hs : 0 < √(chartGram (n := n) x₀ y).det := Real.sqrt_pos.2 (det_chartGram_pos hy)
    rw [inner_rgrad_eq_sum hP hPs hψ hψP hy (fun k ↦ g k y / √(chartGram (n := n) x₀ y).det)
      (hg y hyC), ← chartPush_of_mem f₁ hy, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [chartGradPiece]
    field_simp
  · have : chartPush x₀ f₁ y = 0 := chartPush_eq_zero hfP hyC
    have hf0 : f₁ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) = 0 := by
      rw [← chartPush_of_mem f₁ hy]; exact this
    rw [hf0]
    simp [chartGradPiece, this]

end Pairing

end RicciGeometry
