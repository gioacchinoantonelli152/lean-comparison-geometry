module

public import IntermediateCurvature.PDE.Poincare2
public import IntermediateCurvature.PDE.Dirichlet2
public import IntermediateCurvature.PDE.Regularity

/-!
# Propagation of local Poincaré bounds

For an open `U ⊆ M` let `poincareGood μ U` be the set of points `x` having a neighbourhood `V` with
`∫_V φ² ≤ C ∫_M ‖∇φ‖²` for all test functions `φ` on `U` (`HasLocPoincare`).

* `setIntegral_chart`: `∫_{φ⁻¹(S)} F dμ = ∫_S √det g · F ∘ φ⁻¹` for `S` in the chart target.
* **`mem_poincareGood_of_mem_closure`**: `poincareGood μ U` is closed. In a chart at `x` in its
  closure, pick a good point `y` nearby and apply `tube_poincare` with the tube cut-off from `y`
  to `x`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **Integration over a chart preimage.** -/
theorem setIntegral_chart (hμ : IsRiemannianVolume n M μ) (x₀ : M) {S : Set (𝔼 n)}
    (hS : MeasurableSet S) (hST : S ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) {F : M → ℝ}
    (hF : Measurable F) :
    ∫ z in (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm '' S, F z ∂μ =
      ∫ y in S, √(chartGram x₀ y).det * F ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) := by
  set φc := extChartAt 𝓘(ℝ, 𝔼 n) x₀ with hφc
  have hA : φc.symm '' S = φc.source ∩ φc ⁻¹' S := φc.symm_image_eq_source_inter_preimage hST
  have hAm : MeasurableSet (φc.symm '' S) := hA ▸ measurableSet_source_inter_preimage x₀ hS
  have hAs : φc.symm '' S ⊆ φc.source := hA ▸ inter_subset_left
  have hT : MeasurableSet φc.target := (isOpen_extChartAt_target x₀).measurableSet
  rw [← integral_indicator hAm, integral_eq_chart hμ x₀ (hF.indicator hAm)
    fun z hz ↦ indicator_of_notMem (fun h ↦ hz (hAs h)) _]
  rw [show ∫ y in S, √(chartGram x₀ y).det * F (φc.symm y) =
      ∫ y in φc.target, S.indicator (fun y ↦ √(chartGram x₀ y).det * F (φc.symm y)) y by
    rw [setIntegral_indicator hS, inter_eq_right.mpr hST]]
  refine setIntegral_congr_fun hT fun y hy ↦ ?_
  by_cases hyS : y ∈ S
  · rw [indicator_of_mem hyS, indicator_of_mem (mem_image_of_mem _ hyS)]
  · rw [indicator_of_notMem hyS, indicator_of_notMem, mul_zero]
    rintro ⟨y', hy', he⟩
    exact hyS (φc.symm.injOn (hST hy') hy he ▸ hy')

/-- `V` carries a Poincaré bound for test functions on `U`. -/
def HasLocPoincare (μ : Measure M) (U V : Set M) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : M → ℝ, IsTestFnOn (𝔼 n) U φ →
    ∫ x in V, φ x ^ 2 ∂μ ≤ C * ∫ x, ‖rgrad (E := 𝔼 n) φ x‖ ^ 2 ∂μ

/-- Points with a neighbourhood carrying a Poincaré bound. -/
def poincareGood (μ : Measure M) (U : Set M) : Set M :=
  {x | ∃ V ∈ 𝓝 x, HasLocPoincare (n := n) μ U V}

theorem integrable_sq_of_isTestFnOn (hμ : IsRiemannianVolume n M μ) {U : Set M} {φ : M → ℝ}
    (hφ : IsTestFnOn (𝔼 n) U φ) : Integrable (fun x ↦ φ x ^ 2) μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hc : HasCompactSupport (fun x ↦ φ x ^ 2) :=
    hφ.2.1.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
  exact (hφ.1.continuous.pow 2).integrable_of_hasCompactSupport hc

/-- The analytic step of the tube argument, in the chart at `x`. -/
theorem poincare_step (hμ : IsRiemannianVolume n M μ) (x : M) {U : Set M} {φ : M → ℝ}
    (hφ : IsTestFnOn (𝔼 n) U φ) {K W B O : Set (𝔼 n)} (hKc : IsCompact K)
    (hKT : K ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x).target) (hW : IsOpen W) (hWK : W ⊆ K)
    {d₀ : ℝ} (hd₀ : 0 < d₀) (hd : ∀ y ∈ K, d₀ ≤ √(chartGram x y).det)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hc : ∀ y ∈ K, ∀ ξ : 𝔼 n, c₀ * ‖ξ‖ ^ 2 ≤ ⟪chartQ x y ξ, ξ⟫)
    {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ y ∈ K, ‖√(chartGram x y).det‖ ≤ D)
    {η : (𝔼 n) → ℝ} (hηT : IsTestFunctionOn (extChartAt 𝓘(ℝ, 𝔼 n) x).target η)
    (hη1 : ∀ y ∈ K, η y = 1) {Vy : Set M} {Cy : ℝ} (hCy0 : 0 ≤ Cy)
    (hCy : ∀ ψ : M → ℝ, IsTestFnOn (𝔼 n) U ψ →
      ∫ z in Vy, ψ z ^ 2 ∂μ ≤ Cy * ∫ z, ‖rgrad (E := 𝔼 n) ψ z‖ ^ 2 ∂μ)
    (hO : IsCompact O) (hOsub : O ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x).symm ⁻¹' Vy ∩
      (extChartAt 𝓘(ℝ, 𝔼 n) x).target) (hOW : O ⊆ W)
    {χ : (𝔼 n) → ℝ} (hχW : tsupport χ ⊆ W) (hχ : ContDiff ℝ ∞ χ) (hχcs : HasCompactSupport χ)
    (hχ01 : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1) {e : 𝔼 n} (he : ‖e‖ = 1) {c L Λ : ℝ}
    (hL : ∀ y ∈ tsupport χ, ⟪y, e⟫ ≤ c ∧ c - ⟪y, e⟫ ≤ L) (hL0 : 0 ≤ L) (hΛ0 : 0 ≤ Λ)
    (hneg : ∀ y ∉ O, fderiv ℝ χ y e ≤ 0) (hΛ : ∀ y, fderiv ℝ χ y e ≤ Λ)
    (hBo : IsOpen B) (hχ1 : ∀ y ∈ B, χ y = 1) (hBK : B ⊆ K) :
    ∫ z in (extChartAt 𝓘(ℝ, 𝔼 n) x).symm '' B, φ z ^ 2 ∂μ ≤
      D * (2 * L * Λ * (Cy / d₀) + 4 * L ^ 2 / (c₀ * d₀)) *
        ∫ z, ‖rgrad (E := 𝔼 n) φ z‖ ^ 2 ∂μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set φc := extChartAt 𝓘(ℝ, 𝔼 n) x with hφc
  have hTo : IsOpen φc.target := isOpen_extChartAt_target x
  have hft : ContDiffOn ℝ ∞ (φ ∘ φc.symm) φc.target := contDiffOn_comp_extChartAt_symm hφ.1 x
  set fh : (𝔼 n) → ℝ := fun y ↦ (φ ∘ φc.symm) y * η y with hfhdef
  have hfh : ContDiff ℝ ∞ fh := (hηT.mul_contDiffOn hTo hft).1
  have hfhK : ∀ y ∈ K, fh y = φ (φc.symm y) := fun y hy ↦ by simp [hfhdef, hη1 y hy]
  have hgW : ∀ y ∈ W, gradient fh y = gradient (φ ∘ φc.symm) y := fun y hy ↦
    Filter.EventuallyEq.gradient_eq (by
      filter_upwards [hW.mem_nhds hy] with z hz
      rw [hfhK z (hWK hz)]; rfl)
  set E := ∫ z, ‖rgrad (E := 𝔼 n) φ z‖ ^ 2 ∂μ with hEdef
  have hφ2 := integrable_sq_of_isTestFnOn hμ hφ
  have hφm : Measurable fun z ↦ φ z ^ 2 := (hφ.1.continuous.pow 2).measurable
  have hcf : ContinuousOn (fun y ↦ φ (φc.symm y) ^ 2) φc.target := hft.continuousOn.pow 2
  have hcd : ContinuousOn (fun y ↦ √(chartGram x y).det) φc.target :=
    (contDiffOn_sqrt_det_chartGram (n := n) (M := M) x).continuousOn
  have iχ : Integrable fun y ↦ χ y * fh y ^ 2 :=
    (hχ.continuous.mul (hfh.continuous.pow 2)).integrable_of_hasCompactSupport hχcs.mul_right
  have htube : ∫ y, χ y * fh y ^ 2 ≤ 2 * L * Λ * (∫ y in O, fh y ^ 2) +
      4 * L ^ 2 * ∫ y in tsupport χ, ‖gradient fh y‖ ^ 2 :=
    tube_poincare (hfh.of_le (by simp)) hχ hχcs hχ01 he hL hL0 hΛ0 hO hneg hΛ
  -- the term on `O`
  have hOT : O ⊆ φc.target := fun y hy ↦ (hOsub hy).2
  have hOint : ∫ y in O, fh y ^ 2 ≤ Cy * E / d₀ := by
    rw [setIntegral_congr_fun hO.measurableSet (g := fun y ↦ φ (φc.symm y) ^ 2)
      fun y hy ↦ by simp only; rw [hfhK y (hWK (hOW hy))], le_div_iff₀ hd₀]
    have h1 : (∫ y in O, φ (φc.symm y) ^ 2) * d₀ ≤
        ∫ y in O, √(chartGram x y).det * φ (φc.symm y) ^ 2 := by
      rw [← integral_mul_const]
      refine setIntegral_mono_on (((hcf.mono hOT).integrableOn_compact hO).mul_const _)
        (((hcd.mul hcf).mono hOT).integrableOn_compact hO) hO.measurableSet fun y hy ↦ ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hd y (hWK (hOW hy))) (sq_nonneg _)
    have h2 : ∫ y in O, √(chartGram x y).det * φ (φc.symm y) ^ 2 =
        ∫ z in φc.symm '' O, φ z ^ 2 ∂μ := (setIntegral_chart hμ x hO.measurableSet hOT hφm).symm
    have h3 : ∫ z in φc.symm '' O, φ z ^ 2 ∂μ ≤ ∫ z in Vy, φ z ^ 2 ∂μ := by
      refine setIntegral_mono_set hφ2.integrableOn (ae_of_all _ fun _ ↦ sq_nonneg _) ?_
      refine Eventually.of_forall fun z hz ↦ ?_
      obtain ⟨y, hy, rfl⟩ := hz
      exact (hOsub hy).1
    linarith [hCy φ hφ]
  -- the gradient term
  have hgrad : ∫ y in tsupport χ, ‖gradient fh y‖ ^ 2 ≤ E / (c₀ * d₀) := by
    have hgc : ContinuousOn (fun y ↦ ‖gradient (φ ∘ φc.symm) y‖ ^ 2) φc.target :=
      (continuousOn_gradient hTo (hft.of_le (by simp))).norm.pow 2
    rw [setIntegral_congr_fun (isClosed_tsupport χ).measurableSet
      (g := fun y ↦ ‖gradient (φ ∘ φc.symm) y‖ ^ 2) fun y hy ↦ by
        simp only; rw [hgW y (hχW hy)]]
    have h1 : ∫ y in tsupport χ, ‖gradient (φ ∘ φc.symm) y‖ ^ 2 ≤
        ∫ y in K, ‖gradient (φ ∘ φc.symm) y‖ ^ 2 :=
      setIntegral_mono_set ((hgc.mono hKT).integrableOn_compact hKc)
        (ae_of_all _ fun _ ↦ sq_nonneg _) (Eventually.of_forall fun z hz ↦ hWK (hχW hz))
    have h2 := chart_integral_grad_sq_le hμ x hKc hKT hd₀.le hd hc hφ.1 hφ.2.1
    rw [integral_const_mul] at h2
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h1 (le_of_lt (mul_pos hc₀ hd₀))]
  -- the term on `B`
  have hB : ∫ z in φc.symm '' B, φ z ^ 2 ∂μ ≤ D * ∫ y, χ y * fh y ^ 2 := by
    rw [setIntegral_chart hμ x hBo.measurableSet (hBK.trans hKT) hφm]
    have h1 : ∫ y in B, √(chartGram x y).det * φ (φc.symm y) ^ 2 ≤
        ∫ y in B, D * (χ y * fh y ^ 2) := by
      refine setIntegral_mono_on ((((hcd.mul hcf).mono hKT).integrableOn_compact hKc).mono_set hBK)
        (iχ.const_mul D).integrableOn hBo.measurableSet fun y hy ↦ ?_
      rw [hχ1 y hy, one_mul, hfhK y (hBK hy)]
      refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (sq_nonneg _)
      rw [← Real.norm_eq_abs]; exact hD y (hBK hy)
    refine h1.trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral iχ
      (ae_of_all _ fun y ↦ mul_nonneg (hχ01 y).1 (sq_nonneg _))) hD0
  calc ∫ z in φc.symm '' B, φ z ^ 2 ∂μ ≤ D * ∫ y, χ y * fh y ^ 2 := hB
    _ ≤ D * (2 * L * Λ * (Cy * E / d₀) + 4 * L ^ 2 * (E / (c₀ * d₀))) := by
      have h1 := mul_le_mul_of_nonneg_left hOint (by positivity : (0 : ℝ) ≤ 2 * L * Λ)
      have h2 := mul_le_mul_of_nonneg_left hgrad (by positivity : (0 : ℝ) ≤ 4 * L ^ 2)
      exact mul_le_mul_of_nonneg_left (htube.trans (add_le_add h1 h2)) hD0
    _ = D * (2 * L * Λ * (Cy / d₀) + 4 * L ^ 2 / (c₀ * d₀)) * E := by ring

/-- **Closedness of the good set** (the tube argument). -/
theorem mem_poincareGood_of_mem_closure (hμ : IsRiemannianVolume n M μ) {U : Set M} {x : M}
    (hx : x ∈ closure (poincareGood (n := n) μ U)) : x ∈ poincareGood (n := n) μ U := by
  set φc := extChartAt 𝓘(ℝ, 𝔼 n) x with hφc
  have hTo : IsOpen φc.target := isOpen_extChartAt_target x
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.isOpen_iff.1 hTo (φc x) (mem_extChartAt_target x)
  set ρ := ρ₀ / 4 with hρdef
  have hρ : 0 < ρ := by positivity
  set K := closedBall (φc x) ρ with hKdef
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hK2 : closedBall (φc x) (ρ / 2 + ρ) ⊆ φc.target :=
    (closedBall_subset_ball (by linarith)).trans hball
  have hKT : K ⊆ φc.target := (closedBall_subset_closedBall (by linarith)).trans hK2
  obtain ⟨d₀, hd₀, hd⟩ := exists_sqrt_det_lower x hKc hKT
  obtain ⟨c₀, hc₀, hc⟩ := exists_elliptic_chartQ x hKc hKT
  obtain ⟨D, hD⟩ := hKc.exists_bound_of_continuousOn
    ((contDiffOn_sqrt_det_chartGram (n := n) (M := M) x).continuousOn.mono hKT)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD _ (mem_closedBall_self hρ.le))
  obtain ⟨η, hη, hηc, hηs, -, hη1⟩ := exists_cutoff hKc (δ := ρ / 2) (by positivity)
  have hηT : IsTestFunctionOn φc.target η :=
    ⟨hη, hηc, hηs.trans ((cthickening_closedBall (by positivity) hρ.le _).subset.trans hK2)⟩
  -- a good point `y` near `x`
  have hSx : φc.source ∩ φc ⁻¹' ball (φc x) (ρ / 8) ∈ 𝓝 x :=
    ((continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
      isOpen_ball).mem_nhds ⟨mem_extChartAt_source x, mem_ball_self (by positivity)⟩
  obtain ⟨y, ⟨hys, hyb⟩, Vy, hVy, Cy, hCy0, hCy⟩ := mem_closure_iff_nhds.1 hx _ hSx
  have hycT : φc y ∈ φc.target := φc.map_source hys
  by_cases hxy : φc x = φc y
  · obtain rfl : x = y := φc.injOn (mem_extChartAt_source x) hys hxy
    exact ⟨Vy, hVy, Cy, hCy0, hCy⟩
  have hyx : ‖φc x - φc y‖ < ρ / 8 := by rw [← dist_eq_norm, dist_comm]; exact hyb
  -- a ball around `yc` inside `Vy`
  have hpre : φc.symm ⁻¹' Vy ∩ φc.target ∈ 𝓝 (φc y) :=
    inter_mem ((continuousAt_extChartAt_symm'' hycT).preimage_mem_nhds
      (by rwa [φc.left_inv hys])) (hTo.mem_nhds hycT)
  obtain ⟨r₀, hr₀, hr₀b⟩ := Metric.mem_nhds_iff.1 hpre
  set r := min (r₀ / 2) (ρ / 8) with hrdef
  have hr : 0 < r := by positivity
  have hrρ : r ≤ ρ / 8 := min_le_right _ _
  have hOsub : closedBall (φc y) r ⊆ φc.symm ⁻¹' Vy ∩ φc.target :=
    (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (by linarith))).trans hr₀b
  -- the tube cut-off
  obtain ⟨χ, e, c, L, Λ, t, ht, hχ, hχcs, hχ01, he, hL, hL0, hΛ0, hneg, hΛ, hχsupp, hχ1⟩ :=
    exists_tube_cutoff hxy (r := r) (s := ρ / 16) hr (by positivity)
  have hfar : ∀ z ∈ closedBall (φc y) (‖φc x - φc y‖ + 2 * (ρ / 16) + r),
      z ∈ ball (φc x) ρ := fun z hz ↦ by
    rw [mem_ball, dist_eq_norm]; rw [mem_closedBall, dist_eq_norm] at hz
    calc ‖z - φc x‖ = ‖(z - φc y) - (φc x - φc y)‖ := by congr 1; abel
      _ ≤ ‖z - φc y‖ + ‖φc x - φc y‖ := norm_sub_le _ _
      _ < ρ := by linarith
  have hχK : tsupport χ ⊆ ball (φc x) ρ := hχsupp.trans hfar
  have hOK : closedBall (φc y) r ⊆ ball (φc x) ρ := fun z hz ↦
    hfar z (closedBall_subset_closedBall (by linarith [norm_nonneg (φc x - φc y)]) hz)
  set t' := min t ρ with ht'
  have hBK : ball (φc x) t' ⊆ K := (ball_subset_ball (min_le_right _ _)).trans ball_subset_closedBall
  have hBT : ball (φc x) t' ⊆ φc.target := hBK.trans hKT
  refine ⟨φc.symm '' ball (φc x) t', ?_, D * (2 * L * Λ * (Cy / d₀) + 4 * L ^ 2 / (c₀ * d₀)),
    by positivity, fun φ hφ ↦ ?_⟩
  · rw [φc.symm_image_eq_source_inter_preimage hBT]
    exact ((continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
      isOpen_ball).mem_nhds ⟨mem_extChartAt_source x, mem_ball_self (by positivity)⟩
  exact poincare_step hμ x hφ hKc hKT isOpen_ball ball_subset_closedBall hd₀ hd hc₀ hc hD0 hD
    hηT hη1 hCy0 hCy (isCompact_closedBall _ _) hOsub hOK hχK hχ hχcs hχ01 he hL hL0 hΛ0 hneg hΛ
    isOpen_ball (fun z hz ↦ hχ1 z (ball_subset_ball (min_le_left _ _) hz)) hBK

end IntermediateCurvature.PDE
