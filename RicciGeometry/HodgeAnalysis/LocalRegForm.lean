module

public import RicciGeometry.HodgeAnalysis.LocalRegEuclid
public import RicciGeometry.HodgeAnalysis.LocalRegBound
public import RicciGeometry.HodgeAnalysis.ChartSystemWeitz
public import RicciGeometry.HodgeAnalysis.SolveSeqDirichlet
public import RicciGeometry.HodgeAnalysis.GlobalRegMain

/-!
# Chart-local regularity for the Hodge Dirichlet form

`localReg_subseq`: for `HodgeRegData μ γ ζ` and every `x₀` there is a chart ball on which the frame
components `chartComp x₀ K (γ k)` converge in `L²` to functions `ũ_K`, smooth on the ball
(the full sequence converges, so the subsequence is the identity).  It is the hypothesis `hSub`
of `localRegConclusion_of_subseq`.  It takes the smoothness of the Weitzenböck coefficients
`chartCoefr` as an explicit hypothesis `hr`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

open IntermediateCurvature IntermediateCurvature.PDE

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {μ : Measure M}

theorem lreg_continuousOn_lregInt {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι] {T : Set V} (hT : IsOpen T)
    {A : V → V →L[ℝ] V} {Bc Cc : ι → ι → V → V} {cc : ι → ι → V → ℝ} {b : ι → V → ℝ}
    (hA : ContDiffOn ℝ ∞ A T) (hB : ∀ j K, ContDiffOn ℝ ∞ (Bc j K) T)
    (hC : ∀ j K, ContDiffOn ℝ ∞ (Cc j K) T) (hcc : ∀ j K, ContDiffOn ℝ ∞ (cc j K) T)
    (hb : ∀ j, ContDiffOn ℝ ∞ (b j) T) (j : ι) {ψ : V → ℝ} (hψ : Continuous ψ)
    (hgψ : Continuous (gradient ψ)) :
    ContinuousOn (lregInt A Bc Cc cc b j ψ) T := by
  have hgb : ∀ K, ContinuousOn (gradient (b K)) T := fun K ↦
    continuousOn_gradient hT ((hb K).of_le (by simp))
  unfold lregInt
  exact (((hA.continuousOn.clm_apply (hgb j)).inner hgψ.continuousOn).add
    (continuousOn_finsetSum _ fun K _ ↦
      ((hB j K).continuousOn.inner hgψ.continuousOn).mul (hb K).continuousOn)).add
    (continuousOn_finsetSum _ fun K _ ↦
      (((hC j K).continuousOn.inner (hgb K)).add
        ((hcc j K).continuousOn.mul (hb K).continuousOn)).mul hψ.continuousOn)

theorem localReg_chartComp_sub {q : ℕ} (x₀ : M) (K : Set.powersetCard (Fin n) q)
    (β β' : Form (𝔼 n) M q) :
    chartComp x₀ K (β - β') = chartComp x₀ K β - chartComp x₀ K β' := rfl

/-- The `L²` and `H¹` Cauchy property of the components on a closed ball in the chart target. -/
theorem localReg_cauchy (hμ : IsRiemannianVolume n M μ) (x₀ : M) {c : 𝔼 n} {r : ℝ}
    (hBT : closedBall c r ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) {q : ℕ}
    {γ : ℕ → Form (𝔼 n) M q} (hγ : ∀ k, IsSmoothForm (γ k))
    (hL2 : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N,
      ∫ x, formInner ((γ k - γ l) x) ((γ k - γ l) x) ∂μ < ε)
    (hD : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N, hodgeDirichlet μ q (γ k - γ l) < ε) :
    ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N, ∀ K : Set.powersetCard (Fin n) q,
      ∫ y in closedBall c r, ‖chartComp x₀ K (γ k) y - chartComp x₀ K (γ l) y‖ ^ 2 < ε ∧
      ∫ y in closedBall c r, ‖gradient (chartComp x₀ K (γ k)) y -
        gradient (chartComp x₀ K (γ l)) y‖ ^ 2 < ε := by
  have hBc := isCompact_closedBall c r
  have hTo := isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x₀
  obtain ⟨d, hd0, hd⟩ := localReg_L2_bound hμ x₀ hBc hBT
  obtain ⟨C₂, hC₂, hC⟩ := localReg_H1_bound hμ x₀ hBc hBT q
  obtain ⟨KG, hKG0, hKG⟩ := exists_garding hμ q
  intro ε hε
  set Dn : ℝ := 2 + 1 / d + C₂ * (2 + KG) with hDn
  have hDn0 : 0 < Dn := by positivity
  set ε' := ε / Dn with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨N₁, hN₁⟩ := hL2 ε' hε'0
  obtain ⟨N₂, hN₂⟩ := hD ε' hε'0
  refine ⟨max N₁ N₂, fun k hk l hl K ↦ ?_⟩
  have hk1 := hN₁ k ((le_max_left _ _).trans hk) l ((le_max_left _ _).trans hl)
  have hk2 := hN₂ k ((le_max_right _ _).trans hk) l ((le_max_right _ _).trans hl)
  set β := γ k - γ l with hβdef
  have hβ : IsSmoothForm β := (hγ k).sub (hγ l)
  have hdiffk : ∀ y ∈ closedBall c r, DifferentiableAt ℝ (chartComp x₀ K (γ k)) y := fun y hy ↦
    (((contDiffOn_chartComp x₀ K (γ k) (hγ k)).differentiableOn (by simp)).differentiableAt
      (hTo.mem_nhds (hBT hy)))
  have hdiffl : ∀ y ∈ closedBall c r, DifferentiableAt ℝ (chartComp x₀ K (γ l)) y := fun y hy ↦
    (((contDiffOn_chartComp x₀ K (γ l) (hγ l)).differentiableOn (by simp)).differentiableAt
      (hTo.mem_nhds (hBT hy)))
  have hL : d * ∫ y in closedBall c r, chartComp x₀ K β y ^ 2 ≤
      ∫ z, formInner (β z) (β z) ∂μ := hd β hβ K
  have hH := hC β hβ K
  have hG := hKG β hβ
  have a1 : 0 ≤ ∫ z, formInner (β z) (β z) ∂μ := integral_nonneg fun z ↦ formInner_self_nonneg _
  constructor
  · have e1 : ∫ y in closedBall c r, ‖chartComp x₀ K (γ k) y - chartComp x₀ K (γ l) y‖ ^ 2 =
        ∫ y in closedBall c r, chartComp x₀ K β y ^ 2 :=
      setIntegral_congr_fun isClosed_closedBall.measurableSet fun y _ ↦ by
        rw [Real.norm_eq_abs, sq_abs]; rfl
    rw [e1]
    have : ∫ y in closedBall c r, chartComp x₀ K β y ^ 2 ≤ (∫ z, formInner (β z) (β z) ∂μ) / d := by
      rw [le_div_iff₀ hd0, mul_comm]; exact hL
    have h3 : (∫ z, formInner (β z) (β z) ∂μ) / d < ε' / d :=
      div_lt_div_of_pos_right hk1 hd0
    have h4 : ε' / d ≤ ε := by
      rw [hε', div_div, div_le_iff₀ (by positivity)]
      have : 1 ≤ Dn * d := by
        have : Dn * d ≥ (1 / d) * d := by
          apply mul_le_mul_of_nonneg_right _ hd0.le
          rw [hDn]; nlinarith [mul_nonneg hC₂ (by linarith : (0:ℝ) ≤ 2 + KG)]
        rw [one_div, inv_mul_cancel₀ hd0.ne'] at this; exact this
      nlinarith
    linarith
  · have e1 : ∫ y in closedBall c r, ‖gradient (chartComp x₀ K (γ k)) y -
        gradient (chartComp x₀ K (γ l)) y‖ ^ 2 =
        ∫ y in closedBall c r, ‖gradient (chartComp x₀ K β) y‖ ^ 2 :=
      setIntegral_congr_fun isClosed_closedBall.measurableSet fun y hy ↦ by
        rw [localReg_chartComp_sub, gradient_sub_apply (hdiffk y hy) (hdiffl y hy)]
    rw [e1]
    have h5 : ∫ z, covNormSq β z ∂μ + ∫ z, formInner (β z) (β z) ∂μ ≤
        (2 + KG) * ε' := by
      have hD' : hodgeDirichlet μ q β < ε' := hk2
      nlinarith [hD', hk1, hKG0, hG, a1]
    have h6 : ∫ y in closedBall c r, ‖gradient (chartComp x₀ K β) y‖ ^ 2 ≤
        C₂ * ((2 + KG) * ε') := hH.trans (mul_le_mul_of_nonneg_left h5 hC₂)
    refine h6.trans_lt ?_
    have : C₂ * ((2 + KG) * ε') = (C₂ * (2 + KG)) * ε / Dn := by rw [hε']; ring
    rw [this, div_lt_iff₀ hDn0]
    have : 0 < 2 + 1 / d := by positivity
    nlinarith [mul_pos hε this]

theorem localReg_solve_eq (hμ : IsRiemannianVolume n M μ) {q : ℕ} (β φ : Form (𝔼 n) M q)
    (hβ : IsSmoothForm β) (hφ : IsSmoothForm φ) :
    solveDirichlet μ q β φ =
      ∫ x, covInner β φ x ∂μ + ∫ x, formInner (weitz q (β x)) (φ x) ∂μ := by
  cases q with
  | zero =>
    have h0 : ∫ x, formInner (weitz 0 (β x)) (φ x) ∂μ = 0 := by
      have : ∀ x, formInner (weitz 0 (β x)) (φ x) = 0 := fun x ↦ by
        simp [weitz, formInner, formToVec_zero]
      simp [this]
    rw [h0, add_zero]
    exact integral_formD_inner_zero hμ β φ hβ hφ
  | succ p => exact integral_formD_codiff_inner_succ hμ β φ hβ hφ

/-- **The chart weak equation for `D(β, φ_{ψ,J}) − ∫ ⟨ζ, φ_{ψ,J}⟩`.** -/
theorem localReg_solve_chart (hμ : IsRiemannianVolume n M μ) (x₀ : M) {q : ℕ}
    (hr : ∀ J K : Set.powersetCard (Fin n) q,
      ContDiffOn ℝ ∞ (chartCoefr x₀ J K) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    (β ζ : Form (𝔼 n) M q) (hβ : IsSmoothForm β) (hζ : IsSmoothForm ζ)
    (J : Set.powersetCard (Fin n) q) {ψ : (𝔼 n) → ℝ}
    (hψ : IsTestFunctionOn (chartΩ (n := n) x₀ (univ : Set M)) ψ) :
    solveDirichlet μ q β (chartTestForm x₀ J ψ) -
        ∫ x, formInner (ζ x) (chartTestForm x₀ J ψ x) ∂μ =
      (∫ y, lregInt (chartA x₀) (chartCoefB x₀) (chartCoefC x₀)
        (fun J K y ↦ chartCoefc x₀ J K y + chartCoefr x₀ J K y * √(chartGram x₀ y).det)
        (fun K ↦ chartComp x₀ K β) J ψ y) -
        ∫ y, (chartComp x₀ J ζ y * √(chartGram x₀ y).det) * ψ y := by
  have hTo := isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x₀
  have hψT : tsupport ψ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := hψ.2.2.trans inter_subset_left
  have hφs := isSmoothForm_chartTestForm x₀ J hψ.1 hψ.2.1 hψT
  have hcov : ∫ z, covInner β (chartTestForm x₀ J ψ) z ∂μ =
      ∫ y, lregInt (chartA x₀) (chartCoefB x₀) (chartCoefC x₀) (fun J K y ↦ chartCoefc x₀ J K y)
        (fun K ↦ chartComp x₀ K β) J ψ y := integral_covInner_chartTestForm x₀ hμ J β hβ hψ
  rw [localReg_solve_eq hμ β _ hβ hφs, hcov,
    integral_weitz_chartTestForm x₀ hμ J β hβ hψ, integral_formInner_chartTestForm x₀ hμ J ζ hζ hψ]
  set K₀ := tsupport ψ with hK₀
  have hK₀c : IsCompact K₀ := hψ.2.1
  have hψc : Continuous ψ := hψ.1.continuous
  have hgψ : Continuous (gradient ψ) :=
    continuousOn_univ.1 (continuousOn_gradient isOpen_univ (hψ.1.contDiffOn.of_le (by simp)))
  have hgψ0 : ∀ y ∉ K₀, gradient ψ y = 0 := fun y hy ↦ by
    rw [(notMem_tsupport_iff_eventuallyEq.mp hy).gradient_eq]; simp [gradient]
  have hψ0 : ∀ y ∉ K₀, ψ y = 0 := fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  have hint : ∀ f : (𝔼 n) → ℝ, ContinuousOn f (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target →
      (∀ y ∉ K₀, f y = 0) → Integrable f := fun f hf h0 ↦
    (lreg_continuous_of_zero_off hTo (isClosed_tsupport ψ) hψT hf h0).integrable_of_hasCompactSupport
      (hK₀c.of_isClosed_subset (isClosed_tsupport _) (tsupport_subset_of_eq_zero
        (isClosed_tsupport ψ) h0))
  have hbs : ∀ K, ContDiffOn ℝ ∞ (chartComp x₀ K β) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
    fun K ↦ contDiffOn_chartComp x₀ K β hβ
  have hF1c := lreg_continuousOn_lregInt hTo (A := chartA x₀) (Bc := chartCoefB x₀)
    (Cc := chartCoefC x₀) (cc := fun J K y ↦ chartCoefc x₀ J K y) (b := fun K ↦ chartComp x₀ K β)
    (contDiffOn_chartA x₀) (fun J K ↦ contDiffOn_chartCoefB x₀ J K)
    (fun J K ↦ contDiffOn_chartCoefC x₀ J K) (fun J K ↦ contDiffOn_chartCoefc x₀ J K) hbs J hψc hgψ
  have hF1 : Integrable (lregInt (chartA x₀) (chartCoefB x₀) (chartCoefC x₀)
      (fun J K y ↦ chartCoefc x₀ J K y) (fun K ↦ chartComp x₀ K β) J ψ) :=
    hint _ hF1c fun y hy ↦ by
      simp only [lregInt, hgψ0 y hy, hψ0 y hy, inner_zero_right, zero_mul, mul_zero,
        add_zero, Finset.sum_const_zero]
  have hF2c : ContinuousOn (fun y ↦ (∑ K, chartCoefr x₀ J K y * chartComp x₀ K β y) * ψ y *
      √(chartGram x₀ y).det) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
    ((continuousOn_finsetSum _ fun K _ ↦ (hr J K).continuousOn.mul (hbs K).continuousOn).mul
      hψc.continuousOn).mul (contDiffOn_sqrt_det_chartGram (n := n) (M := M) x₀).continuousOn
  have hF2 : Integrable (fun y ↦ (∑ K, chartCoefr x₀ J K y * chartComp x₀ K β y) * ψ y *
      √(chartGram x₀ y).det) :=
    hint _ hF2c fun y hy ↦ by simp [hψ0 y hy]
  have hsplit : ∀ y, lregInt (chartA x₀) (chartCoefB x₀) (chartCoefC x₀)
      (fun J K y ↦ chartCoefc x₀ J K y + chartCoefr x₀ J K y * √(chartGram x₀ y).det)
      (fun K ↦ chartComp x₀ K β) J ψ y =
      lregInt (chartA x₀) (chartCoefB x₀) (chartCoefC x₀) (fun J K y ↦ chartCoefc x₀ J K y)
        (fun K ↦ chartComp x₀ K β) J ψ y +
      (∑ K, chartCoefr x₀ J K y * chartComp x₀ K β y) * ψ y * √(chartGram x₀ y).det := by
    intro y
    unfold lregInt
    have h : ∀ K, (⟪chartCoefC x₀ J K y, gradient (chartComp x₀ K β) y⟫ +
        (chartCoefc x₀ J K y + chartCoefr x₀ J K y * √(chartGram x₀ y).det) *
          chartComp x₀ K β y) * ψ y =
        (⟪chartCoefC x₀ J K y, gradient (chartComp x₀ K β) y⟫ +
          chartCoefc x₀ J K y * chartComp x₀ K β y) * ψ y +
        chartCoefr x₀ J K y * chartComp x₀ K β y * ψ y * √(chartGram x₀ y).det := fun K ↦ by ring
    simp_rw [h, Finset.sum_add_distrib, Finset.sum_mul]
    ring
  simp_rw [hsplit]
  rw [integral_add hF1 hF2]
  have : ∫ y, (chartComp x₀ J ζ y * √(chartGram x₀ y).det) * ψ y =
      ∫ y, chartComp x₀ J ζ y * ψ y * √(chartGram x₀ y).det :=
    integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
  rw [this]

/-- **Chart-local regularity** (the hypothesis `hSub` of `localRegConclusion_of_subseq`; the
subsequence is the identity).  Takes the smoothness of the Weitzenböck coefficients as `hr`. -/
theorem localReg_subseq (hμ : IsRiemannianVolume n M μ)
    (hr : ∀ (x₀ : M) (q : ℕ) (J K : Set.powersetCard (Fin n) q),
      ContDiffOn ℝ ∞ (chartCoefr x₀ J K) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    (q : ℕ) (γ : ℕ → Form (𝔼 n) M q) (ζ : Form (𝔼 n) M q) (hdata : HodgeRegData μ γ ζ)
    (x₀ : M) : ∃ r : ℝ, 0 < r ∧
        closedBall (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x₀) r ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ũ : Set.powersetCard (Fin n) q → (𝔼 n) → ℝ,
          (∀ K, ContDiffOn ℝ ∞ (ũ K) (ball (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x₀) r)) ∧
          ∀ K, (∀ k, IntegrableOn (fun y ↦ (chartComp x₀ K (γ (φ k)) y - ũ K y) ^ 2)
              (ball (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x₀) r)) ∧
            Tendsto (fun k ↦ ∫ y in ball (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x₀) r,
              (chartComp x₀ K (γ (φ k)) y - ũ K y) ^ 2) atTop (𝓝 0) := by
  obtain ⟨hγ, hζ, hL2, hD, hW⟩ := hdata
  set c := extChartAt 𝓘(ℝ, 𝔼 n) x₀ x₀ with hc
  have hTo := isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x₀
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 hTo c (mem_extChartAt_target x₀)
  have hBT : closedBall c (ε₀ / 2) ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
    (closedBall_subset_ball (by linarith)).trans hball
  have hΩT : ball c (ε₀ / 2) ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
    ball_subset_closedBall.trans hBT
  have hcau := localReg_cauchy hμ x₀ hBT hγ hL2 hD
  have hAsymm : ∀ y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target, ∀ a a' : 𝔼 n,
      ⟪chartA x₀ y a, a'⟫ = ⟪a, chartA x₀ y a'⟫ := fun y hy a a' ↦ inner_chartA_comm hy a a'
  have hsd := contDiffOn_sqrt_det_chartGram (n := n) (M := M) x₀
  have key := fun J ↦ lreg_chart_regularity (ι := Set.powersetCard (Fin n) q)
    (EuclideanSpace.basisFun (Fin n) ℝ) hTo hBT (contDiffOn_chartA x₀) hAsymm
    (fun K hK hc ↦ exists_elliptic_chartA x₀ hc hK)
    (fun J K ↦ contDiffOn_chartCoefB x₀ J K) (fun J K ↦ contDiffOn_chartCoefC x₀ J K)
    (cc := fun J K y ↦ chartCoefc x₀ J K y + chartCoefr x₀ J K y * √(chartGram x₀ y).det)
    (fun J K ↦ (contDiffOn_chartCoefc x₀ J K).add ((hr x₀ q J K).mul hsd))
    (zz := fun J y ↦ chartComp x₀ J ζ y * √(chartGram x₀ y).det)
    (fun J ↦ (contDiffOn_chartComp x₀ J ζ hζ).mul hsd)
    (b := fun k K ↦ chartComp x₀ K (γ k)) (fun k K ↦ contDiffOn_chartComp x₀ K (γ k) (hγ k))
    (fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hcau ε hε
      exact ⟨N, fun k hk l hl K ↦ hN k hk l hl K⟩)
    (fun J ψ hψ ↦ by
      have hψ' : IsTestFunctionOn (chartΩ (n := n) x₀ (univ : Set M)) ψ :=
        ⟨hψ.1, hψ.2.1, fun y hy ↦ ⟨hΩT (hψ.2.2 hy), by simp⟩⟩
      have := hW (chartTestForm x₀ J ψ)
        (isSmoothForm_chartTestForm x₀ J hψ.1 hψ.2.1 (hψ'.2.2.trans inter_subset_left))
      refine this.congr fun k ↦ ?_
      exact localReg_solve_chart hμ x₀ (hr x₀ q) (γ k) ζ (hγ k) hζ J hψ') J
  choose ũ hũ hrest using key
  exact ⟨ε₀ / 2, by positivity, hBT, id, strictMono_id, ũ, hũ, fun K ↦ hrest K⟩

end RicciGeometry
