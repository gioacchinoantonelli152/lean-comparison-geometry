module

public import RicciGeometry.HodgeAnalysis.ChartSystemIntegral
public import RicciGeometry.HodgeAnalysis.AtlasNormH1

/-!
# `L²` and `H¹` bounds for the chart components on a compact set of the chart target

For a compact `B ⊆ T = (extChartAt x₀).target` and smooth `p`-forms `β` on a closed manifold:

* `localReg_L2_bound`: `d ∫_B (b_K)² ≤ ∫_M |β|²`;
* `localReg_H1_bound`: `∫_B |∇ b_K|² ≤ C (∫_M |∇β|² + ∫_M |β|²)`,

where `b_K = chartComp x₀ K β`.  The latter combines the chart formula for `|∇β|²`
(`covInner_apply_chart`), ellipticity of `g⁻¹`, boundedness of the connection coefficients `Θ` on
`B`, and the comparison of integrals `chart_integral_le`.  (This is the version of
`exists_fderiv_atlasComp_bound` without the cut-off `χ`.)
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local notation "emb" => Set.powersetCard.ofFinEmbEquiv.symm

open IntermediateCurvature IntermediateCurvature.PDE

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

section Pointwise

variable (x₀ : M) {p : ℕ}

theorem localReg_formInner_eq_sum (β : Form (𝔼 n) M p) {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    formInner (β ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) (β ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) =
      ∑ K : Set.powersetCard (Fin n) p, chartComp x₀ K β y ^ 2 := by
  have hz := (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target hy
  rw [formInner_eq_sum (chartOrthoBasis x₀ hz)]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  simp only [chartOrthoBasis_apply]
  unfold chartComp
  ring

theorem localReg_comp_sq_le (β : Form (𝔼 n) M p) (K : Set.powersetCard (Fin n) p) {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    chartComp x₀ K β y ^ 2 ≤
      formInner (β ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) (β ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) := by
  rw [localReg_formInner_eq_sum x₀ β hy]
  exact Finset.single_le_sum (f := fun K' ↦ chartComp x₀ K' β y ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ K)

/-- **Pointwise bound for the gradient of a component.** -/
theorem localReg_grad_sq_le (β : Form (𝔼 n) M p) (hβ : IsSmoothForm β)
    (K : Set.powersetCard (Fin n) p) {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    {c₀ M' : ℝ} (hc₀ : 0 < c₀) (hQ : ∀ ξ : 𝔼 n, c₀ * ‖ξ‖ ^ 2 ≤ ⟪chartQ x₀ y ξ, ξ⟫)
    (hM : ∑ i : Fin n, ∑ K' : Set.powersetCard (Fin n) p, ∑ L : Set.powersetCard (Fin n) p,
      chartThetaIdx x₀ i K' L y ^ 2 ≤ M') :
    ‖gradient (chartComp x₀ K β) y‖ ^ 2 ≤ 2 / c₀ *
      (covNormSq β ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) +
        M' * formInner (β ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
          (β ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))) := by
  set b := chartComp x₀ K β with hb
  set g := gradient b y with hg
  set F := formInner (β ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
    (β ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) with hF
  set Y : Fin n → ℝ := fun i ↦ ∑ L, chartThetaIdx x₀ i K L y * chartComp x₀ L β y with hY
  set X : Fin n → ℝ := fun i ↦ fderiv ℝ b y (coordFrame x₀ i y) - Y i with hX
  have hF0 : 0 ≤ F := formInner_self_nonneg _
  have h1 : c₀ * ‖g‖ ^ 2 ≤ ∑ i, (X i + Y i) ^ 2 := by
    refine (hQ g).trans (le_of_eq ?_)
    rw [← sum_inner_coordFrame x₀ hy g g]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hg, inner_gradient_apply', real_inner_comm, inner_gradient_apply', hX]
    simp only [sub_add_cancel]
    ring
  have h2 : ∀ i, (X i + Y i) ^ 2 ≤ 2 * X i ^ 2 + 2 * Y i ^ 2 := fun i ↦ by
    nlinarith [sq_nonneg (X i - Y i)]
  have h3 : ∑ i, X i ^ 2 ≤ covNormSq β ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) := by
    rw [← covInner_self, covInner_apply_chart x₀ β β hβ hβ hy]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have := Finset.single_le_sum (f := fun K' : Set.powersetCard (Fin n) p ↦
      (fderiv ℝ (chartComp x₀ K' β) y (coordFrame x₀ i y) -
          ∑ L, chartThetaIdx x₀ i K' L y * chartComp x₀ L β y) *
        (fderiv ℝ (chartComp x₀ K' β) y (coordFrame x₀ i y) -
          ∑ L, chartThetaIdx x₀ i K' L y * chartComp x₀ L β y))
      (fun K' _ ↦ mul_self_nonneg _) (Finset.mem_univ K)
    simpa [hX, hY, hb, sq] using this
  have h4 : ∑ i, Y i ^ 2 ≤ M' * F := by
    have hFs : F = ∑ L, chartComp x₀ L β y ^ 2 := localReg_formInner_eq_sum x₀ β hy
    have hi : ∀ i, Y i ^ 2 ≤ (∑ L, chartThetaIdx x₀ i K L y ^ 2) * F := fun i ↦ by
      rw [hFs]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hs : ∑ i, ∑ L, chartThetaIdx x₀ i K L y ^ 2 ≤ M' := by
      refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hM
      exact (Finset.single_le_sum (f := fun K' : Set.powersetCard (Fin n) p ↦
        ∑ L, chartThetaIdx x₀ i K' L y ^ 2) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ K))
    calc ∑ i, Y i ^ 2 ≤ ∑ i, (∑ L, chartThetaIdx x₀ i K L y ^ 2) * F :=
          Finset.sum_le_sum fun i _ ↦ hi i
      _ = (∑ i, ∑ L, chartThetaIdx x₀ i K L y ^ 2) * F := by rw [Finset.sum_mul]
      _ ≤ M' * F := mul_le_mul_of_nonneg_right hs hF0
  have h5 : c₀ * ‖g‖ ^ 2 ≤ 2 * (covNormSq β ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) + M' * F) := by
    refine h1.trans ((Finset.sum_le_sum fun i _ ↦ h2 i).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]
  linarith

end Pointwise

section Integral

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {μ : Measure M}

theorem localReg_L2_bound (hμ : IsRiemannianVolume n M μ) (x₀ : M) {B : Set (𝔼 n)}
    (hB : IsCompact B) (hBT : B ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    ∃ d : ℝ, 0 < d ∧ ∀ {p : ℕ} (β : Form (𝔼 n) M p), IsSmoothForm β →
      ∀ K : Set.powersetCard (Fin n) p,
        d * ∫ y in B, chartComp x₀ K β y ^ 2 ≤ ∫ z, formInner (β z) (β z) ∂μ := by
  obtain ⟨d, hd0, hd⟩ := exists_sqrt_det_lower x₀ hB hBT
  refine ⟨d, hd0, fun {p} β hβ K ↦ ?_⟩
  have hF : Continuous fun z ↦ formInner (β z) (β z) := continuous_formInner hβ hβ
  have h1 := chart_integral_le hμ x₀ hB hBT hd hF (fun z ↦ formInner_self_nonneg _)
    (integrable_of_continuous_compact hμ hF)
  have hΨ : ContinuousOn (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm B :=
    (continuousOn_extChartAt_symm x₀).mono hBT
  have hcomp : ContinuousOn (chartComp x₀ K β) B :=
    ((contDiffOn_chartComp x₀ K β hβ).continuousOn).mono hBT
  have h2 : ∫ y in B, chartComp x₀ K β y ^ 2 ≤ ∫ y in B,
      formInner (β ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) (β ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) :=
    setIntegral_mono_on ((hcomp.pow 2).integrableOn_compact hB)
      ((hF.comp_continuousOn hΨ).integrableOn_compact hB) hB.measurableSet fun y hy ↦
      localReg_comp_sq_le x₀ β K (hBT hy)
  exact (mul_le_mul_of_nonneg_left h2 hd0.le).trans h1

theorem localReg_H1_bound (hμ : IsRiemannianVolume n M μ) (x₀ : M) {B : Set (𝔼 n)}
    (hB : IsCompact B) (hBT : B ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β : Form (𝔼 n) M p, IsSmoothForm β → ∀ K : Set.powersetCard (Fin n) p,
      ∫ y in B, ‖gradient (chartComp x₀ K β) y‖ ^ 2 ≤
        C * (∫ z, covNormSq β z ∂μ + ∫ z, formInner (β z) (β z) ∂μ) := by
  obtain ⟨d, hd0, hd⟩ := exists_sqrt_det_lower x₀ hB hBT
  obtain ⟨c₀, hc0, hc₀⟩ := exists_elliptic_chartQ x₀ hB hBT
  have hTo := isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x₀
  have hS : ContinuousOn (fun y ↦ ∑ i : Fin n, ∑ K' : Set.powersetCard (Fin n) p,
      ∑ L : Set.powersetCard (Fin n) p, chartThetaIdx x₀ i K' L y ^ 2) B := by
    refine ContinuousOn.mono ?_ hBT
    refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun K' _ ↦
      continuousOn_finsetSum _ fun L _ ↦ ?_
    exact ((contDiffOn_chartThetaIdx x₀ i K' L).continuousOn).pow 2
  obtain ⟨M₀, hM₀⟩ := hB.exists_bound_of_continuousOn hS
  set M' := max M₀ 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hMy : ∀ y ∈ B, ∑ i : Fin n, ∑ K' : Set.powersetCard (Fin n) p,
      ∑ L : Set.powersetCard (Fin n) p, chartThetaIdx x₀ i K' L y ^ 2 ≤ M' := fun y hy ↦
    ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM₀ y hy)).trans (le_max_left _ _)
  refine ⟨2 / c₀ * ((1 / d) * max 1 M'), by positivity, fun β hβ K ↦ ?_⟩
  have hcov : Continuous (covNormSq β) := continuous_covNormSq hβ
  have hF : Continuous fun z ↦ formInner (β z) (β z) := continuous_formInner hβ hβ
  have hH : Continuous fun z ↦ covNormSq β z + M' * formInner (β z) (β z) :=
    hcov.add (continuous_const.mul hF)
  have h1 := chart_integral_le hμ x₀ hB hBT hd hH
    (fun z ↦ add_nonneg (covNormSq_nonneg β z) (mul_nonneg hM'0 (formInner_self_nonneg _)))
    (integrable_of_continuous_compact hμ hH)
  have hΨ : ContinuousOn (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm B :=
    (continuousOn_extChartAt_symm x₀).mono hBT
  have hgrad : ContinuousOn (gradient (chartComp x₀ K β)) B :=
    ((continuousOn_gradient hTo ((contDiffOn_chartComp x₀ K β hβ).of_le (by simp)))).mono hBT
  have h2 : ∫ y in B, ‖gradient (chartComp x₀ K β) y‖ ^ 2 ≤ ∫ y in B, 2 / c₀ *
      (covNormSq β ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) +
        M' * formInner (β ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
          (β ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))) :=
    setIntegral_mono_on (hgrad.norm.pow 2 |>.integrableOn_compact hB)
      ((continuousOn_const.mul (hH.comp_continuousOn hΨ)).integrableOn_compact hB)
      hB.measurableSet fun y hy ↦
      localReg_grad_sq_le x₀ β hβ K (hBT hy) hc0 (fun ξ ↦ hc₀ y hy ξ) (hMy y hy)
  refine h2.trans ?_
  rw [integral_const_mul]
  have h3 : ∫ y in B, (covNormSq β ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) +
      M' * formInner (β ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
        (β ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))) ≤
      (∫ z, (covNormSq β z + M' * formInner (β z) (β z)) ∂μ) / d := by
    rw [le_div_iff₀ hd0, mul_comm]
    exact h1
  have hcI := integrable_of_continuous_compact hμ hcov
  have hFI := integrable_of_continuous_compact hμ hF
  have h4 : ∫ z, (covNormSq β z + M' * formInner (β z) (β z)) ∂μ ≤
      max 1 M' * (∫ z, covNormSq β z ∂μ + ∫ z, formInner (β z) (β z) ∂μ) := by
    rw [integral_add hcI (hFI.const_mul M'), integral_const_mul]
    have a1 : 0 ≤ ∫ z, covNormSq β z ∂μ := integral_nonneg fun z ↦ covNormSq_nonneg β z
    have a2 : 0 ≤ ∫ z, formInner (β z) (β z) ∂μ := integral_nonneg fun z ↦ formInner_self_nonneg _
    nlinarith [le_max_left 1 M', le_max_right 1 M']
  calc 2 / c₀ * ∫ y in B, (covNormSq β ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) +
        M' * formInner (β ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
          (β ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)))
      ≤ 2 / c₀ * ((∫ z, (covNormSq β z + M' * formInner (β z) (β z)) ∂μ) / d) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ 2 / c₀ * ((max 1 M' * (∫ z, covNormSq β z ∂μ + ∫ z, formInner (β z) (β z) ∂μ)) / d) := by
        gcongr
    _ = _ := by ring

end Integral

end RicciGeometry
