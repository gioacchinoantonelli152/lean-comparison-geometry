module

public import IntermediateCurvature.PDE.ChartTransfer
public import IntermediateCurvature.PDE.Sobolev
public import IntermediateCurvature.PDE.SobolevL2
public import IntermediateCurvature.PDE.Local

/-!
# Integrals in a chart

In the preferred chart `φ = extChartAt x₀` (target `T`, inverse `Ψ = φ⁻¹`):

* `chart_integral_le`: for a continuous nonnegative integrable `F` on `M` and a compact `K ⊆ T`
  on which `√det g ≥ d`, `d ∫_K F(Ψ y) dy ≤ ∫_M F dμ`.
* `chart_integral_sq_le`, `chart_integral_grad_sq_le`: the `L²` norms of `g ∘ Ψ` and of its
  Euclidean gradient on `K` are controlled by the `L²(μ)` norms of `g` and `∇g`.
* `pullFn x₀ ψ`: a test function on `Ω = T ∩ Ψ⁻¹ U` transported to a test function on `U`
  (`isTestFnOn_pullFn`), and **`dirE_pullFn`**: `∫_M ⟪∇f, ∇(ψ∘φ)⟫ dμ = ∫ ⟪A ∇(f∘Ψ), ∇ψ⟫ dy`.
* `integral_mul_fderiv_of_contDiffOn`: integration by parts against test functions for functions
  that are `C¹` only on an open set containing the support.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace IntermediateCurvature.PDE

/-! ### Euclidean helpers -/

section Euclid

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem inner_gradient_apply' (f : V → ℝ) (y v : V) : ⟪gradient f y, v⟫ = fderiv ℝ f y v := by
  simp [gradient, InnerProductSpace.toDual_symm_apply]

theorem gradient_sub_apply {f g : V → ℝ} {y : V} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) : gradient (f - g) y = gradient f y - gradient g y := by
  simp only [gradient, fderiv_sub hf hg, map_sub]

theorem continuousOn_gradient {Ω : Set V} (hΩ : IsOpen Ω) {f : V → ℝ}
    (hf : ContDiffOn ℝ 1 f Ω) : ContinuousOn (gradient f) Ω :=
  (InnerProductSpace.toDual ℝ V).symm.continuous.comp_continuousOn
    (hf.continuousOn_fderiv_of_isOpen hΩ le_rfl)

variable [MeasurableSpace V] [BorelSpace V]

/-- Integration by parts against a test function, for `f` of class `C¹` on an open set `Ω`
containing the support of the test function. -/
theorem integral_mul_fderiv_of_contDiffOn {Ω : Set V} (hΩ : IsOpen Ω) {f : V → ℝ}
    (hf : ContDiffOn ℝ 1 f Ω) {ψ : V → ℝ} (hψ : IsTestFunctionOn Ω ψ) (v : V) :
    ∫ x, f x * fderiv ℝ ψ x v = -∫ x, fderiv ℝ f x v * ψ x := by
  set K := tsupport ψ with hKdef
  have hK : IsCompact K := hψ.2.1
  obtain ⟨δ, hδ, hsub⟩ := exists_pos_cthickening_subset hΩ hK hψ.2.2
  obtain ⟨η, hη, -, hηs, -, hη1⟩ := exists_cutoff hK.cthickening hδ (K := cthickening δ K)
  have hηΩ : tsupport η ⊆ Ω := by
    refine hηs.trans ((cthickening_cthickening_subset hδ.le hδ.le K).trans ?_)
    exact (cthickening_mono (by linarith) K).trans hsub
  set F : V → ℝ := fun x ↦ η x * f x with hF
  have hFc : ContDiff ℝ 1 F := by
    refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
    by_cases hx : x ∈ Ω
    · exact (hη.of_le (by simp)).contDiffAt.mul (hf.contDiffAt (hΩ.mem_nhds hx))
    · have hx' : x ∉ tsupport η := fun h ↦ hx (hηΩ h)
      have hev : F =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx'] with y hy
        simp [hF, hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hweak := (hasWeakLineDerivOn_of_contDiff hFc univ v).2.2 ψ (hψ.mono (subset_univ _))
  -- `F = f` near `K`
  have hnear : ∀ x ∈ K, F =ᶠ[𝓝 x] f := by
    intro x hx
    filter_upwards [isOpen_thickening.mem_nhds (self_subset_thickening hδ K hx)] with y hy
    simp [hF, hη1 y (thickening_subset_cthickening δ K hy)]
  have hl : ∫ x, F x * fderiv ℝ ψ x v = ∫ x, f x * fderiv ℝ ψ x v := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ K
    · simp [(hnear x hx).eq_of_nhds]
    · have : fderiv ℝ ψ x = 0 := by
        rw [(notMem_tsupport_iff_eventuallyEq.mp hx).fderiv_eq]; simp
      simp [this]
  have hr : ∫ x, fderiv ℝ F x v * ψ x = ∫ x, fderiv ℝ f x v * ψ x := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ K
    · simp [(hnear x hx).fderiv_eq]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [← hl, ← hr]
  exact hweak

end Euclid

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}


omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- A smooth function read in the chart is smooth on the chart target. -/
theorem contDiffOn_comp_extChartAt_symm {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f)
    (x₀ : M) : ContDiffOn ℝ ∞ (f ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
  contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))

/-- `√det g` has a positive lower bound on compact subsets of the chart target. -/
theorem exists_sqrt_det_lower (x₀ : M) {K : Set (𝔼 n)} (hK : IsCompact K) (hKT : K ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    ∃ d > 0, ∀ y ∈ K, d ≤ √(chartGram x₀ y).det := by
  by_cases hne : K.Nonempty
  · obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hne
      ((contDiffOn_sqrt_det_chartGram (n := n) (M := M) x₀).continuousOn.mono hKT)
    exact ⟨_, Real.sqrt_pos.mpr (det_chartGram_pos (hKT hy₀)), fun y hy ↦ hmin hy⟩
  · exact ⟨1, one_pos, fun y hy ↦ absurd ⟨y, hy⟩ hne⟩

/-- **Comparison of integrals in a chart.** -/
theorem chart_integral_le (hμ : IsRiemannianVolume n M μ) (x₀ : M) {K : Set (𝔼 n)}
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) {d : ℝ} (hd : ∀ y ∈ K, d ≤ √(chartGram x₀ y).det)
    {F : M → ℝ} (hF : Continuous F) (hF0 : ∀ z, 0 ≤ F z) (hFi : Integrable F μ) :
    d * ∫ y in K, F ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) ≤ ∫ z, F z ∂μ := by
  set S := (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm '' K with hSdef
  have hS : IsCompact S := hK.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hKT)
  have hSs : S ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source := by
    rintro _ ⟨y, hy, rfl⟩; exact (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target (hKT hy)
  set H : M → ℝ := S.indicator F with hH
  have hHm : Measurable H := hF.measurable.indicator hS.isClosed.measurableSet
  have hchart := integral_eq_chart hμ x₀ hHm fun z hz ↦ indicator_of_notMem (fun h ↦ hz (hSs h)) _
  have hmemS : ∀ y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target, ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y ∈ S ↔ y ∈ K) := by
    intro y hy
    refine ⟨fun ⟨y', hy', he⟩ ↦ ?_, fun h ↦ ⟨y, h, rfl⟩⟩
    have := (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm.injOn (hKT hy') hy he
    rwa [← this]
  have hT : MeasurableSet (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := (isOpen_extChartAt_target x₀).measurableSet
  have hKm : MeasurableSet K := hK.measurableSet
  have hcont : ContinuousOn (fun y ↦ √(chartGram x₀ y).det * F ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) K :=
    ((contDiffOn_sqrt_det_chartGram (n := n) (M := M) x₀).continuousOn.mono hKT).mul
      (hF.comp_continuousOn ((continuousOn_extChartAt_symm x₀).mono hKT))
  have h1 : ∫ y in (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target, √(chartGram x₀ y).det * H ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) =
      ∫ y in K, √(chartGram x₀ y).det * F ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) := by
    rw [setIntegral_congr_fun hT (g := K.indicator fun y ↦ √(chartGram x₀ y).det * F ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
      fun y hy ↦ ?_]
    · rw [setIntegral_indicator hKm, inter_eq_right.mpr hKT]
    · by_cases hyK : y ∈ K
      · rw [indicator_of_mem hyK, hH, indicator_of_mem ((hmemS y hy).mpr hyK)]
      · rw [indicator_of_notMem hyK, hH,
          indicator_of_notMem (fun h ↦ hyK ((hmemS y hy).mp h)), mul_zero]
  have h2 : ∫ y in K, d * F ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) ≤ ∫ y in K, √(chartGram x₀ y).det * F ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) := by
    refine setIntegral_mono_on ?_ (hcont.integrableOn_compact hK) hKm fun y hy ↦ ?_
    · exact (continuousOn_const.mul
        (hF.comp_continuousOn ((continuousOn_extChartAt_symm x₀).mono hKT))).integrableOn_compact hK
    · exact mul_le_mul_of_nonneg_right (hd y hy) (hF0 _)
  have h3 : ∫ z, H z ∂μ ≤ ∫ z, F z ∂μ :=
    integral_mono_of_nonneg (Eventually.of_forall fun z ↦ indicator_nonneg (fun z _ ↦ hF0 z) z)
      hFi (Eventually.of_forall fun z ↦ indicator_le_self' (fun z _ ↦ hF0 z) z)
  rw [← integral_const_mul]
  linarith [hchart.trans h1]

/-! ### `L²` control in the chart -/

/-- `d ∫_K (g ∘ Ψ)² ≤ ∫_M g² dμ`. -/
theorem chart_integral_sq_le (hμ : IsRiemannianVolume n M μ) (x₀ : M) {K : Set (𝔼 n)}
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) {d : ℝ} (hd : ∀ y ∈ K, d ≤ √(chartGram x₀ y).det)
    {g : M → ℝ} (hg : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ g) (hgc : HasCompactSupport g) :
    d * ∫ y in K, ‖g ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)‖ ^ 2 ≤ ∫ z, g z ^ 2 ∂μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hc : Continuous fun z ↦ g z ^ 2 := hg.continuous.pow 2
  have h := chart_integral_le hμ x₀ hK hKT hd hc (fun z ↦ sq_nonneg _)
    (hc.integrable_of_hasCompactSupport (hgc.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)))
  simpa [Real.norm_eq_abs, sq_abs] using h

/-- `d c ∫_K ‖∇(g ∘ Ψ)‖² ≤ ∫_M ‖∇g‖² dμ`, where `c` is the ellipticity constant of `g^{ij}`. -/
theorem chart_integral_grad_sq_le (hμ : IsRiemannianVolume n M μ) (x₀ : M) {K : Set (𝔼 n)}
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) {d : ℝ} (hd0 : 0 ≤ d)
    (hd : ∀ y ∈ K, d ≤ √(chartGram x₀ y).det) {c : ℝ}
    (hc : ∀ y ∈ K, ∀ ξ : 𝔼 n, c * ‖ξ‖ ^ 2 ≤ ⟪chartQ x₀ y ξ, ξ⟫)
    {g : M → ℝ} (hg : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ g) (hgc : HasCompactSupport g) :
    d * ∫ y in K, c * ‖gradient (g ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y‖ ^ 2 ≤ ∫ z, ‖rgrad (E := 𝔼 n) g z‖ ^ 2 ∂μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hcont : Continuous fun z ↦ ‖rgrad (E := 𝔼 n) g z‖ ^ 2 :=
    (continuous_inner_rgrad (E := 𝔼 n) hg hg).congr fun z ↦ real_inner_self_eq_norm_sq _
  have hint : Integrable (fun z ↦ ‖rgrad (E := 𝔼 n) g z‖ ^ 2) μ :=
    (integrable_inner_rgrad hμ hg hg hgc).congr
      (Eventually.of_forall fun z ↦ real_inner_self_eq_norm_sq _)
  have h := chart_integral_le hμ x₀ hK hKT hd hcont (fun z ↦ sq_nonneg _) hint
  refine le_trans ?_ h
  refine mul_le_mul_of_nonneg_left ?_ hd0
  have hgT := contDiffOn_comp_extChartAt_symm hg x₀
  have hKm : MeasurableSet K := hK.measurableSet
  have hgc' : ContinuousOn (gradient (g ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm)) K :=
    (continuousOn_gradient (isOpen_extChartAt_target x₀) (hgT.of_le (by simp))).mono hKT
  refine setIntegral_mono_on ?_ ?_ hKm fun y hy ↦ ?_
  · exact (continuousOn_const.mul (hgc'.norm.pow 2)).integrableOn_compact hK
  · exact (hcont.comp_continuousOn ((continuousOn_extChartAt_symm x₀).mono hKT)).integrableOn_compact hK
  · have hdiff : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) g ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) :=
      (hg _).mdifferentiableAt (by simp)
    have h1 := inner_rgrad_eq_chart (hKT hy) hdiff hdiff
    have h2 : ‖rgrad (E := 𝔼 n) g ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)‖ ^ 2 =
        ⟪rgrad (E := 𝔼 n) g ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y),
          rgrad (E := 𝔼 n) g ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)⟫ :=
      (real_inner_self_eq_norm_sq _).symm
    show c * ‖gradient (g ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y‖ ^ 2 ≤
      ‖rgrad (E := 𝔼 n) g ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)‖ ^ 2
    rw [h2, h1]
    exact hc y hy _

/-! ### Transport of test functions -/

/-- A function on the chart target transported to `M` (extended by zero off the chart). -/
def pullFn (x₀ : M) (ψ : (𝔼 n) → ℝ) : M → ℝ :=
  (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source.indicator (ψ ∘ extChartAt 𝓘(ℝ, 𝔼 n) x₀)

/-- The chart image of `U`. -/
def chartΩ (x₀ : M) (U : Set M) : Set (𝔼 n) := (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target ∩ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm ⁻¹' U

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem isOpen_chartΩ (x₀ : M) {U : Set M} (hU : IsOpen U) : IsOpen (chartΩ (n := n) x₀ U) :=
  (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀) hU

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem pullFn_comp_symm (x₀ : M) (ψ : (𝔼 n) → ℝ) {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    pullFn x₀ ψ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) = ψ y := by
  rw [pullFn, indicator_of_mem ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target hy), comp_apply,
    (extChartAt 𝓘(ℝ, 𝔼 n) x₀).right_inv hy]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem tsupport_pullFn_subset (x₀ : M) {ψ : (𝔼 n) → ℝ} (hψc : HasCompactSupport ψ)
    (hψT : tsupport ψ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) : tsupport (pullFn x₀ ψ) ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm '' tsupport ψ := by
  have hS : IsCompact ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm '' tsupport ψ) :=
    IsCompact.image_of_continuousOn hψc ((continuousOn_extChartAt_symm x₀).mono hψT)
  refine closure_minimal (fun z hz ↦ ?_) hS.isClosed
  have hzs : z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source := by
    by_contra h; exact hz (indicator_of_notMem h _)
  refine ⟨extChartAt 𝓘(ℝ, 𝔼 n) x₀ z, subset_tsupport _ ?_,
    (extChartAt 𝓘(ℝ, 𝔼 n) x₀).left_inv hzs⟩
  intro h0; apply hz; rw [pullFn, indicator_of_mem hzs]; exact h0

theorem isTestFnOn_pullFn (x₀ : M) {U : Set M} {ψ : (𝔼 n) → ℝ}
    (hψ : IsTestFunctionOn (chartΩ (n := n) x₀ U) ψ) : IsTestFnOn (𝔼 n) U (pullFn x₀ ψ) := by
  have hψT : tsupport ψ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := hψ.2.2.trans inter_subset_left
  have hsub := tsupport_pullFn_subset x₀ hψ.2.1 hψT
  have hS : IsCompact ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm '' tsupport ψ) :=
    IsCompact.image_of_continuousOn hψ.2.1 ((continuousOn_extChartAt_symm x₀).mono hψT)
  refine ⟨contMDiff_of_tsupport fun z hz ↦ ?_, hS.of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub.trans ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hsub hz
    have hzs : (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source :=
      (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target (hψT hy)
    have hev : pullFn x₀ ψ =ᶠ[𝓝 ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)] ψ ∘ extChartAt 𝓘(ℝ, 𝔼 n) x₀ := by
      filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hzs] with z' hz'
      rw [pullFn, indicator_of_mem hz']
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    exact (hψ.1.contMDiff.contMDiffAt).comp _ (contMDiffAt_extChartAt' (by
      rwa [extChartAt_source] at hzs))
  · rintro _ ⟨y, hy, rfl⟩
    exact (hψ.2.2 hy).2

omit [MeasurableSpace M] [BorelSpace M] in
/-- The Euclidean gradient of the transported test function. -/
theorem gradient_pullFn_comp (x₀ : M) (ψ : (𝔼 n) → ℝ) {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    gradient (pullFn x₀ ψ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y = gradient ψ y := by
  refine Filter.EventuallyEq.gradient_eq ?_
  filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hy] with y' hy'
  exact pullFn_comp_symm x₀ ψ hy'

/-- **The Dirichlet pairing in a chart**: `∫_M ⟪∇f, ∇(ψ∘φ)⟫ dμ = ∫ ⟪A ∇(f∘Ψ), ∇ψ⟫ dy`. -/
theorem dirE_pullFn (hμ : IsRiemannianVolume n M μ) (x₀ : M) {U : Set M} {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f) {ψ : (𝔼 n) → ℝ}
    (hψ : IsTestFunctionOn (chartΩ (n := n) x₀ U) ψ) :
    dirE (n := n) μ f (pullFn x₀ ψ) = ∫ y, ⟪chartA x₀ y (gradient (f ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y), gradient ψ y⟫ := by
  have hP := isTestFnOn_pullFn x₀ hψ
  have hψT : tsupport ψ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := hψ.2.2.trans inter_subset_left
  have hsub := tsupport_pullFn_subset x₀ hψ.2.1 hψT
  have hsrc : (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm '' tsupport ψ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source := by
    rintro _ ⟨y, hy, rfl⟩; exact (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target (hψT hy)
  have hm : Measurable fun z ↦ ⟪rgrad (E := 𝔼 n) f z, rgrad (E := 𝔼 n) (pullFn x₀ ψ) z⟫ :=
    (continuous_inner_rgrad hf hP.1).measurable
  have h0 : ∀ z ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source,
      ⟪rgrad (E := 𝔼 n) f z, rgrad (E := 𝔼 n) (pullFn x₀ ψ) z⟫ = 0 := by
    intro z hz
    rw [rgrad_eq_zero_of_notMem_tsupport (E := 𝔼 n) (fun h ↦ hz (hsrc (hsub h))),
      inner_zero_right]
  have hR : ∫ y, ⟪chartA x₀ y (gradient (f ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y), gradient ψ y⟫ =
      ∫ y in (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target,
        ⟪chartA x₀ y (gradient (f ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y), gradient ψ y⟫ := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
    have : y ∉ tsupport ψ := fun h ↦ hy (hψT h)
    have hg : gradient ψ y = 0 := by
      rw [(notMem_tsupport_iff_eventuallyEq.mp this).gradient_eq]; simp [gradient]
    rw [hg, inner_zero_right]
  rw [dirE, integral_eq_chart hμ x₀ hm h0, hR]
  refine setIntegral_congr_fun (isOpen_extChartAt_target x₀).measurableSet fun y hy ↦ ?_
  rw [inner_rgrad_eq_chart hy
    ((hf ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)).mdifferentiableAt (by simp))
    (hP.mdifferentiableAt _), gradient_pullFn_comp x₀ ψ hy, chartA,
    ContinuousLinearMap.smul_apply, real_inner_smul_left]

end IntermediateCurvature.PDE
