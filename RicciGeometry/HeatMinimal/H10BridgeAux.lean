module

public import RicciGeometry.HeatMinimal.ChartWeak

/-!
# `H¹₀` bridge, auxiliary lemmas

For `w ∈ H¹₀(U)` and a function `u` smooth on `U` with `u = ι w` a.e. on `U`, in every chart:

* `hm_contDiffOn_chart`: a function smooth on `U` is smooth in the chart on `chartΩ x₀ U`;
* `hm_chartGrad_eq`: `hmChartGrad x₀ w = ∇(u ∘ Ψ)` a.e. on `chartΩ x₀ U` (weak gradient of a smooth
  function is the classical one);
* `hmChart_grad_ae`, `hmSeq_tendsto_ae`: a.e. convergence of the fast sequence `hmSeq w` (values
  on `U`, chart gradients);
* `hm_ae_tendsto_norm_rgrad`: `‖∇f - ∇φ_l‖² → ‖∇f - ∇u‖²` a.e. on `U`, for every `f` smooth on `U`;
* `hm_integral_sq_tendsto`: `L²` convergence gives convergence of the integrals of squares;
* `hm_aesm_norm_rgrad`, `hm_fatou`: Fatou along the fast sequence: `∫_U (φ_k - u)² ≤ 4^{-k}` and
  `∫_U ‖∇φ_k - ∇u‖² ≤ 4^{-k}` for every smooth representative `u` of `ι w`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Manifold Bundle Filter Metric Function
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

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
  {hμ : IsRiemannianVolume n M μ} {U : Set M}

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] in
/-- A function smooth on `U`, read in the chart, is smooth on `chartΩ x₀ U`. -/
theorem hm_contDiffOn_chart {f : M → ℝ} (hf : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f U) (x₀ : M) :
    ContDiffOn ℝ ∞ (f ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) (chartΩ (n := n) x₀ U) :=
  contMDiffOn_iff_contDiffOn.mp (hf.comp ((contMDiffOn_extChartAt_symm x₀).mono inter_subset_left)
    inter_subset_right)

/-- The chart gradient limit of `w` is the classical gradient of a smooth representative. -/
theorem hm_chartGrad_eq (hU : IsOpen U) (x₀ : M) (w : HmH10 hμ U) {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u U) (hae : u =ᵐ[μ.restrict U] ⇑(hmIota hμ hU w)) :
    ∀ᵐ y, y ∈ chartΩ (n := n) x₀ U →
      hmChartGrad x₀ w y = gradient (u ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y := by
  have hΩo := isOpen_chartΩ (n := n) x₀ hU
  have hW := (hmChartGrad_spec hU x₀ w hae).1
  have hcd := hm_contDiffOn_chart hu x₀
  have hv : ∀ i : Fin n, ∀ᵐ y, y ∈ chartΩ (n := n) x₀ U →
      ⟪hmChartGrad x₀ w y, EuclideanSpace.single i (1 : ℝ)⟫ =
        fderiv ℝ (u ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y (EuclideanSpace.single i 1) := by
    intro i
    have h2 := hasWeakLineDerivOn_of_contDiffOn hΩo (hcd.of_le (by simp))
      (EuclideanSpace.single i 1)
    exact (hW (EuclideanSpace.single i 1)).ae_eq hΩo h2
  rw [← ae_all_iff] at hv
  filter_upwards [hv] with y hy hyΩ
  ext i
  have := hy i hyΩ
  rw [EuclideanSpace.inner_single_right, ← inner_gradient_apply',
    EuclideanSpace.inner_single_right] at this
  simpa using this

/-- A.e. convergence of the chart gradients of a fast sequence on a compact subset of the chart
target. -/
theorem hmChart_grad_ae_K (hμ : IsRiemannianVolume n M μ) {U : Set M} {φ : ℕ → M → ℝ}
    (hD : HmFastSeq (n := n) μ U φ) (x₀ : M)
    {K : Set (𝔼 n)} (hK : IsCompact K) (hKT : K ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    ∀ᵐ y ∂(volume.restrict K), Tendsto
      (fun l ↦ gradient (φ l ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y) atTop
        (𝓝 (chartGradLim x₀ φ y)) := by
  obtain ⟨d, hd0, hd⟩ := exists_sqrt_det_lower x₀ hK hKT
  obtain ⟨c, hc0, hc⟩ := exists_elliptic_chartQ x₀ hK hKT
  have hTo := isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x₀
  have hKm := hK.measurableSet
  have hgT : ∀ k, ContDiffOn ℝ ∞ (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm)
      (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := fun k ↦
    contDiffOn_comp_extChartAt_symm (hD.1 k).1 x₀
  have hgradT : ∀ k, ContinuousOn (gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm))
      (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := fun k ↦
    continuousOn_gradient hTo ((hgT k).of_le (by simp))
  have htest : ∀ k l, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (φ k - φ l) ∧ HasCompactSupport (φ k - φ l) :=
    fun k l ↦ ⟨(hD.1 k).1.sub (hD.1 l).1, (hD.1 k).2.1.sub (hD.1 l).2.1⟩
  have hgrad := limUnder_ae_and_tendsto_eLpNorm (μ := volume.restrict K)
    (f := fun k ↦ gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm)) (a := 1 / (c * d))
    (fun k ↦ ((hgradT k).mono hKT).aestronglyMeasurable hKm) (by positivity)
    (fun k l ↦ (((hgradT k).sub (hgradT l)).mono hKT).norm.pow 2 |>.integrableOn_compact hK)
    (fun N k l hk hl ↦ by
      have h1 := chart_integral_grad_sq_le hμ x₀ hK hKT hd0.le hd hc (htest k l).1 (htest k l).2
      have h2 := hD.2.2 N k l hk hl
      have heq : ∫ y in K, c * ‖gradient ((φ k - φ l) ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y‖ ^ 2 =
          c * ∫ y in K, ‖gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y -
            gradient (φ l ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y‖ ^ 2 := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun hKm fun y hy ↦ ?_
        have hdk := ((hgT k).differentiableOn (by simp)).differentiableAt
          (hTo.mem_nhds (hKT hy))
        have hdl := ((hgT l).differentiableOn (by simp)).differentiableAt
          (hTo.mem_nhds (hKT hy))
        rw [← gradient_sub_apply hdk hdl]
        rfl
      rw [heq] at h1
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      nlinarith)
  exact hgrad.1

/-- A.e. convergence of the chart gradients of a fast sequence, on `chartΩ x₀ U`. -/
theorem hmChart_grad_ae (hμ : IsRiemannianVolume n M μ) {U : Set M} (hU : IsOpen U)
    {φ : ℕ → M → ℝ} (hD : HmFastSeq (n := n) μ U φ) (x₀ : M) :
    ∀ᵐ y, y ∈ chartΩ (n := n) x₀ U → Tendsto
      (fun l ↦ gradient (φ l ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y) atTop
        (𝓝 (chartGradLim x₀ φ y)) := by
  refine ae_of_forall_nhds fun y hy ↦ ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_chartΩ (n := n) x₀ hU) y hy
  have hKΩ : closedBall y (r / 2) ⊆ chartΩ (n := n) x₀ U :=
    (closedBall_subset_ball (by linarith)).trans hball
  have hc := hmChart_grad_ae_K hμ hD x₀ (isCompact_closedBall y (r / 2))
    (hKΩ.trans inter_subset_left)
  refine ⟨closedBall y (r / 2), closedBall_mem_nhds y (by positivity), ?_⟩
  filter_upwards [(ae_restrict_iff' isClosed_closedBall.measurableSet).1 hc] with y' hy' hy'K _
  exact hy' hy'K

/-- The fast approximating sequence converges a.e. on `U`. -/
theorem hmSeq_tendsto_ae (w : HmH10 hμ U) :
    ∀ᵐ x ∂μ.restrict U, Tendsto (fun k ↦ (hmSeq w k : M → ℝ) x) atTop
      (𝓝 (limFn (fun k ↦ (hmSeq w k : M → ℝ)) x)) := by
  have hD := hmSeq_fast (n := n) w
  exact (limUnder_ae_and_tendsto_eLpNorm (μ := μ.restrict U)
    (f := fun k ↦ (hmSeq w k : M → ℝ)) (a := 1)
    (fun k ↦ (hmFn_continuous (hmSeq w k)).aestronglyMeasurable) zero_le_one
    (fun k l ↦ (hm_integrable_sub_sq (hmSeq w k) (hmSeq w l)).restrict)
    (fun N k l hk hl ↦ by
      have h1 : ∫ x, ‖(hmSeq w k : M → ℝ) x - (hmSeq w l : M → ℝ) x‖ ^ 2 ∂μ.restrict U ≤
          ∫ x, ‖(hmSeq w k : M → ℝ) x - (hmSeq w l : M → ℝ) x‖ ^ 2 ∂μ :=
        setIntegral_le_integral (hm_integrable_sub_sq (hmSeq w k) (hmSeq w l))
          (Eventually.of_forall fun x ↦ by positivity)
      have h2 : ∫ x, ‖(hmSeq w k : M → ℝ) x - (hmSeq w l : M → ℝ) x‖ ^ 2 ∂μ =
          ∫ x, ((hmSeq w k : M → ℝ) x - (hmSeq w l : M → ℝ) x) ^ 2 ∂μ :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by simp)
      have h3 := hD.2.1 N k l hk hl
      rw [one_mul]
      linarith)).1

/-- **A.e. convergence of gradient norms** in the tangent spaces: for every `f` smooth on `U`,
`‖∇f - ∇φ_l‖² → ‖∇f - ∇u‖²` a.e. on `U`, where `φ_l = hmSeq w l` and `u` is a smooth
representative of `ι w`. -/
theorem hm_ae_tendsto_norm_rgrad [SigmaCompactSpace M] (hU : IsOpen U) (w : HmH10 hμ U)
    {u : M → ℝ} (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u U)
    (hae : u =ᵐ[μ.restrict U] ⇑(hmIota hμ hU w)) :
    ∀ᵐ x ∂μ, x ∈ U → ∀ f : M → ℝ, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f U → Tendsto
      (fun l ↦ ‖rgrad (E := 𝔼 n) f x - rgrad (E := 𝔼 n) (hmSeq w l : M → ℝ) x‖ ^ 2) atTop
        (𝓝 (‖rgrad (E := 𝔼 n) f x - rgrad (E := 𝔼 n) u x‖ ^ 2)) := by
  have hD := hmSeq_fast (n := n) w
  refine ae_of_forall_nhds fun z _ ↦ ⟨(extChartAt 𝓘(ℝ, 𝔼 n) z).source,
    (isOpen_extChartAt_source z).mem_nhds (mem_extChartAt_source z), ?_⟩
  refine ae_source_of_ae_chart hμ z (P := fun x ↦ x ∈ U → ∀ f : M → ℝ,
    ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f U → Tendsto
      (fun l ↦ ‖rgrad (E := 𝔼 n) f x - rgrad (E := 𝔼 n) (hmSeq w l : M → ℝ) x‖ ^ 2) atTop
        (𝓝 (‖rgrad (E := 𝔼 n) f x - rgrad (E := 𝔼 n) u x‖ ^ 2))) ?_
  filter_upwards [hm_chartGrad_eq hU z w hu hae,
    hmChart_grad_ae hμ hU (φ := fun k ↦ (hmSeq w k : M → ℝ)) hD z]
    with y hid hconv hyT hyU f hf
  have hyΩ : y ∈ chartΩ (n := n) z U := ⟨hyT, hyU⟩
  have hTo := isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) z
  have hdφ : ∀ l, DifferentiableAt ℝ ((hmSeq w l : M → ℝ) ∘ (extChartAt 𝓘(ℝ, 𝔼 n) z).symm) y :=
    fun l ↦
    ((contDiffOn_comp_extChartAt_symm (hmFn_contMDiff (hmSeq w l)) z).differentiableOn
      (by simp)).differentiableAt (hTo.mem_nhds hyT)
  have hΩo := isOpen_chartΩ (n := n) z hU
  have hdu : DifferentiableAt ℝ (u ∘ (extChartAt 𝓘(ℝ, 𝔼 n) z).symm) y :=
    ((hm_contDiffOn_chart hu z).differentiableOn (by simp)).differentiableAt (hΩo.mem_nhds hyΩ)
  have hdf : DifferentiableAt ℝ (f ∘ (extChartAt 𝓘(ℝ, 𝔼 n) z).symm) y :=
    ((hm_contDiffOn_chart hf z).differentiableOn (by simp)).differentiableAt (hΩo.mem_nhds hyΩ)
  have hmu : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) u ((extChartAt 𝓘(ℝ, 𝔼 n) z).symm y) :=
    ((hu _ hyU).contMDiffAt (hU.mem_nhds hyU)).mdifferentiableAt (by simp)
  have hmf : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) f ((extChartAt 𝓘(ℝ, 𝔼 n) z).symm y) :=
    ((hf _ hyU).contMDiffAt (hU.mem_nhds hyU)).mdifferentiableAt (by simp)
  have hmφ : ∀ l, MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) (hmSeq w l : M → ℝ)
      ((extChartAt 𝓘(ℝ, 𝔼 n) z).symm y) := fun l ↦
    (hmFn_contMDiff (hmSeq w l)).mdifferentiableAt (by simp)
  set a := gradient (f ∘ (extChartAt 𝓘(ℝ, 𝔼 n) z).symm) y
  have hc : Continuous fun v : 𝔼 n ↦ ⟪chartQ z y (a - v), a - v⟫ :=
    ((chartQ z y).continuous.comp (continuous_const.sub continuous_id)).inner
      (continuous_const.sub continuous_id)
  have := (hc.tendsto _).comp (hconv hyΩ)
  have hid' : chartGradLim z (fun k ↦ (hmSeq w k : M → ℝ)) y =
      gradient (u ∘ (extChartAt 𝓘(ℝ, 𝔼 n) z).symm) y := hid hyΩ
  rw [hid'] at this
  rw [norm_sq_rgrad_sub_eq_chart hyT hmf hmu hdf hdu]
  refine this.congr fun l ↦ ?_
  rw [norm_sq_rgrad_sub_eq_chart hyT hmf (hmφ l) hdf (hdφ l)]
  rfl

section Lp

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

/-- `L²` convergence gives convergence of the integrals of the squares. -/
theorem hm_integral_sq_tendsto {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ k, MemLp (f k) 2 ν)
    (hg : MemLp g 2 ν) (ht : Tendsto (fun k ↦ ∫ x, (f k x - g x) ^ 2 ∂ν) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x, (f k x) ^ 2 ∂ν) atTop (𝓝 (∫ x, (g x) ^ 2 ∂ν)) := by
  have hsq : ∀ {h : α → ℝ}, MemLp h 2 ν → (eLpNorm h 2 ν).toReal ^ 2 = ∫ x, (h x) ^ 2 ∂ν :=
    fun {h} hh ↦ by
      rw [hm_eLpNorm_toReal_sq hh]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
  have h1 : ∀ k, ‖(hf k).toLp (f k) - hg.toLp g‖ = √(∫ x, (f k x - g x) ^ 2 ∂ν) := fun k ↦ by
    rw [← MemLp.toLp_sub, Lp.norm_toLp]
    have := hsq ((hf k).sub hg)
    rw [← Real.sqrt_sq ENNReal.toReal_nonneg, this]
    rfl
  have h2 : Tendsto (fun k ↦ (hf k).toLp (f k)) atTop (𝓝 (hg.toLp g)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp_rw [h1]
    have := (Real.continuous_sqrt.tendsto 0).comp ht
    rw [Real.sqrt_zero] at this
    exact this
  have h3 := ((continuous_norm.tendsto _).comp h2).pow 2
  convert h3 using 1
  · funext k
    simp only [Function.comp, Lp.norm_toLp]
    exact (hsq (hf k)).symm
  · simp only [Lp.norm_toLp]
    exact congrArg nhds (hsq hg).symm

end Lp


/-- `‖∇f‖` is a.e.-strongly measurable for smooth `f`. -/
theorem hm_aesm_norm_rgrad {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f) {ν : Measure M} :
    AEStronglyMeasurable (fun x ↦ ‖rgrad (E := 𝔼 n) f x‖) ν :=
  (Real.continuous_sqrt.comp (continuous_inner_rgrad hf hf)).aestronglyMeasurable.congr
    (Eventually.of_forall fun x ↦ by
      simp only [Function.comp, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)])

/-- **Bridge, part 1.** The fast approximating sequence `hmSeq w` realises
`IsH10Limit μ U u` for every function `u` smooth on `U` that represents `ι w`, with `L²` and energy
errors `∫_U (φ_k - u)² ≤ 4^{-k}`, `∫_U ‖∇φ_k - ∇u‖² ≤ 4^{-k}`. -/
theorem hm_fatou [SigmaCompactSpace M] (hU : IsOpen U) (w : HmH10 hμ U) {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u U) (hae : u =ᵐ[μ.restrict U] ⇑(hmIota hμ hU w)) :
    (∀ k, IntegrableOn (fun x ↦ ((hmSeq w k : M → ℝ) x - u x) ^ 2) U μ) ∧
    (∀ k, IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) (hmSeq w k : M → ℝ) x -
        rgrad (E := 𝔼 n) u x‖ ^ 2) U μ) ∧
    (∀ k, ∫ x in U, ((hmSeq w k : M → ℝ) x - u x) ^ 2 ∂μ ≤ 1 * (1 / 4 : ℝ) ^ k) ∧
    (∀ k, ∫ x in U, ‖rgrad (E := 𝔼 n) (hmSeq w k : M → ℝ) x - rgrad (E := 𝔼 n) u x‖ ^ 2 ∂μ ≤
      1 * (1 / 4 : ℝ) ^ k) := by
  set φ : ℕ → M → ℝ := fun k ↦ (hmSeq w k : M → ℝ) with hφ
  have hD : HmFastSeq (n := n) μ U φ := hmSeq_fast w
  have hlimU : ∀ᵐ x ∂μ.restrict U, Tendsto (fun k ↦ φ k x) atTop (𝓝 (u x)) := by
    filter_upwards [hmSeq_tendsto_ae w, (hmSeq_ae hU w).trans hae.symm] with x hx hx2
    rwa [hx2] at hx
  have hval := fatou_fast (μ := μ.restrict U) (g := fun k l x ↦ (φ k x - φ l x) ^ 2)
    (G := fun k x ↦ (φ k x - u x) ^ 2) (a := 1) (fun _ _ _ ↦ sq_nonneg _)
    (fun k l ↦ (integrable_sq_sub_of_isTestFnOn hμ (hD.1 k) (hD.1 l)).restrict)
    (fun N k l hk hl ↦ (setIntegral_le_integral
      (integrable_sq_sub_of_isTestFnOn hμ (hD.1 k) (hD.1 l))
      (Eventually.of_forall fun _ ↦ sq_nonneg _)).trans
        (le_of_le_of_eq (hD.2.1 N k l hk hl) (one_mul _).symm))
    (fun k ↦ by
      filter_upwards [hlimU] with x hx
      exact (tendsto_const_nhds.sub hx).pow 2)
  have hgrad := fatou_fast (μ := μ.restrict U)
    (g := fun k l x ↦ ‖rgrad (E := 𝔼 n) (φ k) x - rgrad (E := 𝔼 n) (φ l) x‖ ^ 2)
    (G := fun k x ↦ ‖rgrad (E := 𝔼 n) (φ k) x - rgrad (E := 𝔼 n) u x‖ ^ 2)
    (a := 1) (fun _ _ _ ↦ sq_nonneg _)
    (fun k l ↦ by
      have hi : Integrable (fun x ↦ ‖rgrad (E := 𝔼 n) (φ k - φ l) x‖ ^ 2) μ :=
        integrable_norm_rgrad_sq_of_isTestFnOn hμ ((hD.1 k).1.sub (hD.1 l).1)
          ((hD.1 k).2.1.sub (hD.1 l).2.1)
      refine (hi.congr (Eventually.of_forall fun x ↦ ?_)).restrict
      simp only
      rw [rgrad_sub ((hD.1 k).mdifferentiableAt x)
        ((hD.1 l).mdifferentiableAt x)])
    (fun N k l hk hl ↦ by
      have hi : Integrable (fun x ↦ ‖rgrad (E := 𝔼 n) (φ k - φ l) x‖ ^ 2) μ :=
        integrable_norm_rgrad_sq_of_isTestFnOn hμ ((hD.1 k).1.sub (hD.1 l).1)
          ((hD.1 k).2.1.sub (hD.1 l).2.1)
      have e : ∀ x, ‖rgrad (E := 𝔼 n) (φ k) x - rgrad (E := 𝔼 n) (φ l) x‖ ^ 2 =
          ‖rgrad (E := 𝔼 n) (φ k - φ l) x‖ ^ 2 := fun x ↦ by
        rw [rgrad_sub ((hD.1 k).mdifferentiableAt x)
          ((hD.1 l).mdifferentiableAt x)]
      simp_rw [e]
      rw [one_mul]
      exact (setIntegral_le_integral hi (Eventually.of_forall fun _ ↦ sq_nonneg _)).trans
        (hD.2.2 N k l hk hl))
    (fun k ↦ by
      rw [ae_restrict_iff' hU.measurableSet]
      filter_upwards [hm_ae_tendsto_norm_rgrad hU w hu hae] with x hx hxU
      exact hx hxU (φ k) (hD.1 k).1.contMDiffOn)
  exact ⟨fun k ↦ (hval k).1, fun k ↦ (hgrad k).1, fun k ↦ (hval k).2, fun k ↦ (hgrad k).2⟩

end RicciGeometry
