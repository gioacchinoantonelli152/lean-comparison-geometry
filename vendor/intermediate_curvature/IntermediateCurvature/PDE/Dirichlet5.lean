module

public import IntermediateCurvature.PDE.Dirichlet4

/-!
# The Dirichlet problem given a Poincaré inequality

* `IsDirichletSeq.ae_chartGradLim_eq`: in each chart, `lim ∇(φ_k ∘ φ⁻¹) = ∇((u - h) ∘ φ⁻¹)`
  a.e. on `φ(U ∩ dom φ)`, where `u = glueFn ũ` is the glued smooth representative.
* `IsDirichletSeq.ae_tendsto_norm_rgrad`: `‖∇φ_k - ∇φ_l‖² → ‖∇φ_k - ∇(u - h)‖²` `μ`-a.e. on `U`.
* `IsDirichletSeq.isH10Limit_glueFn`: `u - h ∈ H¹₀(U)`.
* **`exists_dirichlet_solution`**: given a Poincaré inequality on `U` (`closure U` compact), there
  is `u` smooth and harmonic on `U` with `u - h ∈ H¹₀(U)`.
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
  {U : Set M} {h : M → ℝ} {C : ℝ} {φ : ℕ → M → ℝ} {ũ : M → (𝔼 n) → ℝ}

omit [MeasurableSpace M] [BorelSpace M] in
/-- `‖∇f - ∇g‖²` in a chart. -/
theorem norm_sq_rgrad_sub_eq_chart {x₀ : M} {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) {f g : M → ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) f ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
    (hg : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) g ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
    (hf' : DifferentiableAt ℝ (f ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y)
    (hg' : DifferentiableAt ℝ (g ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y) :
    ‖rgrad (E := 𝔼 n) f ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) -
        rgrad (E := 𝔼 n) g ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)‖ ^ 2 =
      ⟪chartQ x₀ y (gradient (f ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y -
          gradient (g ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y),
        gradient (f ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y -
          gradient (g ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y⟫ := by
  rw [← rgrad_sub hf hg, ← real_inner_self_eq_norm_sq,
    inner_rgrad_eq_chart hy (hf.sub hg) (hf.sub hg)]
  have e : (f - g) ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm =
      f ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm - g ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm := rfl
  rw [e, gradient_sub_apply hf' hg']

/-- On `φ(U ∩ dom φ)`, `glueFn ũ ∘ φ⁻¹` coincides with `ũ x₀` near every point. -/
theorem glueFn_comp_symm_eventuallyEq (hμ : IsRiemannianVolume n M μ) {F : M → ℝ}
    (hR : IsChartRep U F ũ) (hU : IsOpen U) (x₀ : M) {y : 𝔼 n}
    (hy : y ∈ chartΩ (n := n) x₀ U) :
    glueFn ũ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm =ᶠ[𝓝 y] ũ x₀ := by
  filter_upwards [(isOpen_chartΩ x₀ hU).mem_nhds hy] with y' hy'
  simp only [comp_apply]
  rw [glueFn_eqOn hμ hR hU x₀ ⟨hy'.2, (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target hy'.1⟩]
  simp only
  rw [(extChartAt 𝓘(ℝ, 𝔼 n) x₀).right_inv hy'.1]

/-- **Identification of the limit gradient** in a chart. -/
theorem IsDirichletSeq.ae_chartGradLim_eq (hμ : IsRiemannianVolume n M μ) (hU : IsOpen U)
    (hh : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h) (hD : IsDirichletSeq (n := n) μ U h C φ) (hC : 0 ≤ C)
    (hR : IsChartRep U (h + limFn φ) ũ) (x₀ : M) :
    ∀ᵐ y, y ∈ chartΩ (n := n) x₀ U → chartGradLim x₀ φ y =
      gradient ((glueFn ũ - h) ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y := by
  have hΩo := isOpen_chartΩ (n := n) x₀ hU
  have hW := hD.isWeakSolutionOn hμ hU hh hC x₀
  have hv : ∀ i : Fin n, ∀ᵐ y, y ∈ chartΩ (n := n) x₀ U →
      ⟪gradient (h ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y + chartGradLim x₀ φ y,
        EuclideanSpace.single i (1 : ℝ)⟫ = fderiv ℝ (ũ x₀) y (EuclideanSpace.single i 1) := by
    intro i
    have h1 := (hW.1 (EuclideanSpace.single i 1)).congr_ae hΩo (hR x₀).2
      (Eventually.of_forall fun _ _ ↦ rfl)
    have h2 := hasWeakLineDerivOn_of_contDiffOn hΩo ((hR x₀).1.of_le (by simp))
      (EuclideanSpace.single i 1)
    exact h1.ae_eq hΩo h2
  rw [← ae_all_iff] at hv
  filter_upwards [hv] with y hy hyΩ
  have hev := glueFn_comp_symm_eventuallyEq hμ hR hU x₀ hyΩ
  have hdu : DifferentiableAt ℝ (ũ x₀) y :=
    ((hR x₀).1.differentiableOn (by simp)).differentiableAt (hΩo.mem_nhds hyΩ)
  have hdh : DifferentiableAt ℝ (h ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y :=
    ((contDiffOn_comp_extChartAt_symm hh x₀).differentiableOn (by simp)).differentiableAt
      ((isOpen_extChartAt_target x₀).mem_nhds hyΩ.1)
  have e : (glueFn ũ - h) ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm =
      glueFn ũ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm - h ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm := rfl
  rw [e, gradient_sub_apply (hdu.congr_of_eventuallyEq hev) hdh, hev.gradient_eq]
  have hG : gradient (h ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y + chartGradLim x₀ φ y =
      gradient (ũ x₀) y := by
    ext i
    have := hy i hyΩ
    rw [EuclideanSpace.inner_single_right, ← inner_gradient_apply',
      EuclideanSpace.inner_single_right] at this
    simpa using this
  rw [← hG]
  abel

/-- A.e. convergence of the gradients in a chart. -/
theorem IsDirichletSeq.ae_tendsto_chart (hμ : IsRiemannianVolume n M μ) (hU : IsOpen U)
    (hD : IsDirichletSeq (n := n) μ U h C φ) (hC : 0 ≤ C) (x₀ : M) :
    ∀ᵐ y, y ∈ chartΩ (n := n) x₀ U → Tendsto
      (fun l ↦ gradient (φ l ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y) atTop
        (𝓝 (chartGradLim x₀ φ y)) := by
  refine ae_of_forall_nhds fun y hy ↦ ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_chartΩ (n := n) x₀ hU) y hy
  have hKΩ : closedBall y (r / 2) ⊆ chartΩ (n := n) x₀ U :=
    (closedBall_subset_ball (by linarith)).trans hball
  have hc := (hD.chart_conv hμ hC x₀ (isCompact_closedBall y (r / 2))
    (hKΩ.trans inter_subset_left)).2.2.2.2.2.2
  refine ⟨closedBall y (r / 2), closedBall_mem_nhds y (by positivity), ?_⟩
  filter_upwards [(ae_restrict_iff' isClosed_closedBall.measurableSet).1 hc] with y' hy' hy'K _
  exact hy' hy'K

/-- `‖∇φ_k - ∇φ_l‖² → ‖∇φ_k - ∇(u - h)‖²` `μ`-a.e. on `U`. -/
theorem IsDirichletSeq.ae_tendsto_norm_rgrad [SigmaCompactSpace M]
    (hμ : IsRiemannianVolume n M μ) (hU : IsOpen U) (hh : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h)
    (hD : IsDirichletSeq (n := n) μ U h C φ) (hC : 0 ≤ C) (hR : IsChartRep U (h + limFn φ) ũ) :
    ∀ᵐ x ∂μ, x ∈ U → ∀ k, Tendsto
      (fun l ↦ ‖rgrad (E := 𝔼 n) (φ k) x - rgrad (E := 𝔼 n) (φ l) x‖ ^ 2) atTop
        (𝓝 (‖rgrad (E := 𝔼 n) (φ k) x - rgrad (E := 𝔼 n) (glueFn ũ - h) x‖ ^ 2)) := by
  have hglue := contMDiffOn_glueFn hμ hR hU
  refine ae_of_forall_nhds fun z _ ↦ ⟨(extChartAt 𝓘(ℝ, 𝔼 n) z).source,
    (isOpen_extChartAt_source z).mem_nhds (mem_extChartAt_source z), ?_⟩
  refine ae_source_of_ae_chart hμ z (P := fun x ↦ x ∈ U → ∀ k, Tendsto
      (fun l ↦ ‖rgrad (E := 𝔼 n) (φ k) x - rgrad (E := 𝔼 n) (φ l) x‖ ^ 2) atTop
        (𝓝 (‖rgrad (E := 𝔼 n) (φ k) x - rgrad (E := 𝔼 n) (glueFn ũ - h) x‖ ^ 2))) ?_
  filter_upwards [hD.ae_chartGradLim_eq hμ hU hh hC hR z, hD.ae_tendsto_chart hμ hU hC z]
    with y hid hconv hyT hyU k
  have hyΩ : y ∈ chartΩ (n := n) z U := ⟨hyT, hyU⟩
  have hTo := isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) z
  have hdφ : ∀ l, DifferentiableAt ℝ (φ l ∘ (extChartAt 𝓘(ℝ, 𝔼 n) z).symm) y := fun l ↦
    ((contDiffOn_comp_extChartAt_symm (hD.1 l).1 z).differentiableOn (by simp)).differentiableAt
      (hTo.mem_nhds hyT)
  have hdu : DifferentiableAt ℝ ((glueFn ũ - h) ∘ (extChartAt 𝓘(ℝ, 𝔼 n) z).symm) y := by
    have hev := glueFn_comp_symm_eventuallyEq hμ hR hU z hyΩ
    have h1 : DifferentiableAt ℝ (glueFn ũ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) z).symm) y :=
      (((hR z).1.differentiableOn (by simp)).differentiableAt
        ((isOpen_chartΩ z hU).mem_nhds hyΩ)).congr_of_eventuallyEq hev
    have h2 : DifferentiableAt ℝ (h ∘ (extChartAt 𝓘(ℝ, 𝔼 n) z).symm) y :=
      ((contDiffOn_comp_extChartAt_symm hh z).differentiableOn (by simp)).differentiableAt
        (hTo.mem_nhds hyT)
    exact h1.sub h2
  have hmu : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) (glueFn ũ - h) ((extChartAt 𝓘(ℝ, 𝔼 n) z).symm y) :=
    (((hglue _ hyU).contMDiffAt (hU.mem_nhds hyU)).mdifferentiableAt (by simp)).sub
      ((hh _).mdifferentiableAt (by simp))
  have hmφ : ∀ l, MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) (φ l) ((extChartAt 𝓘(ℝ, 𝔼 n) z).symm y) :=
    fun l ↦ (hD.1 l).mdifferentiableAt _
  set a := gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) z).symm) y
  have hc : Continuous fun w : 𝔼 n ↦ ⟪chartQ z y (a - w), a - w⟫ :=
    ((chartQ z y).continuous.comp (continuous_const.sub continuous_id)).inner
      (continuous_const.sub continuous_id)
  have := (hc.tendsto _).comp (hconv hyΩ)
  rw [hid hyΩ] at this
  rw [norm_sq_rgrad_sub_eq_chart hyT (hmφ k) hmu (hdφ k) hdu]
  refine this.congr fun l ↦ ?_
  rw [norm_sq_rgrad_sub_eq_chart hyT (hmφ k) (hmφ l) (hdφ k) (hdφ l)]
  rfl

end IntermediateCurvature.PDE
