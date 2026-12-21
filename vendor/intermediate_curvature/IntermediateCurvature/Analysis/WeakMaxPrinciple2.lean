module

public import IntermediateCurvature.Analysis.WeakMaxPrinciple
public import IntermediateCurvature.PDE.Poincare4

/-!
# The weak maximum principle

**`le_zero_of_isDistSubsolOn`**: let `Ω` be open with compact closure `≠ M`, `Φ` smooth on `Ω`
with `Φ ∈ H¹₀(Ω)` (`PDE.IsH10Limit`), and `K` Lipschitz on `M` with `K ≤ 0` on `∂Ω`. If
`Δ(Φ + K) ≥ 0` weakly on `Ω`, then `Φ + K ≤ 0` on `Ω`. No continuity of `Φ` up to `∂Ω` is used.

Proof (Stampacchia). Fix `δ > 0`, let `φ_k` be the test functions approximating `Φ` (along a
subsequence converging a.e.), `G` the smooth step, `w = Φ + K - δ`, and `ψ_k = 1_Ω G(φ_k + K - δ)`;
these are Lipschitz test functions with compact support in `Ω` (`lipschitzWith_wmpTest`), and
`∇ψ_k = a_k (X + e_k)` a.e. on `Ω` with `X = ∇(Φ + K)`, `a_k = G'(φ_k + K - δ)`,
`e_k = ∇φ_k - ∇Φ → 0` in `L²(Ω)`. Testing gives `∫_Ω a_k ‖X‖² + ∫_Ω a_k ⟪X, e_k⟫ ≤ 0`, hence in the
limit `∫_Ω G'(w) ‖X‖² ≤ 0`. The Poincaré inequality for `ψ_k` then gives
`∫_Ω G(w)² = lim ∫ ψ_k² ≤ C lim ∫ ‖∇ψ_k‖² ≤ 2 C B ∫_Ω G'(w) ‖X‖² ≤ 0`, so `G(w) = 0` on `Ω`
(continuity), i.e. `Φ + K ≤ δ`.

Corollaries with smooth boundary data: `le_of_isDistSubsolOn_of_isH10Limit`,
`le_of_rlap_nonneg_of_isH10Limit`, `abs_le_of_harmonic_of_isH10Limit`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

omit [CompleteSpace M] [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
theorem aestronglyMeasurable_norm_rgrad_sq (f : M → ℝ) {ν : Measure M} :
    AEStronglyMeasurable (fun y ↦ ‖rgrad (E := 𝔼 n) f y‖ ^ 2) ν :=
  (aemeasurable_inner_rgrad (n := n) (μ := ν) f f).aestronglyMeasurable.congr
    (Eventually.of_forall fun _ ↦ real_inner_self_eq_norm_sq _)

/-- The core estimate of the weak maximum principle: `Φ + K ≤ δ` on `Ω` for every `δ > 0`. -/
theorem le_of_isDistSubsolOn_aux (hμ : IsRiemannianVolume n M μ) {Ω : Set M} (hΩ : IsOpen Ω)
    (hΩc : IsCompact (closure Ω)) (hΩM : closure Ω ≠ univ) {Φ K : M → ℝ}
    (hΦ : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ Φ Ω) (hΦ0 : PDE.IsH10Limit (n := n) μ Ω Φ)
    {L : ℝ≥0} (hK : LipschitzWith L K) (hKb : ∀ y ∈ frontier Ω, K y ≤ 0)
    (hsub : IsDistSubsolOn (n := n) μ Ω (fun y ↦ Φ y + K y) 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ y ∈ Ω, Φ y + K y ≤ δ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hΩm : MeasurableSet Ω := hΩ.measurableSet
  have hμΩ : μ Ω < ⊤ := (measure_mono subset_closure).trans_lt hΩc.measure_lt_top
  have : IsFiniteMeasure (μ.restrict Ω) := isFiniteMeasure_restrict.2 hμΩ.ne
  obtain ⟨B, hB0, hBd, -⟩ := exists_bound_deriv_smoothTransition
  have hG'c : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC0, hP⟩ := PDE.dirichletPoincare_of_closure_ne_univ hμ hΩc hΩM
  obtain ⟨φ₀, hφt, hi1, hi2, hl1, hl2⟩ := hΦ0
  have hΦm : AEStronglyMeasurable Φ (μ.restrict Ω) := hΦ.continuousOn.aestronglyMeasurable hΩm
  obtain ⟨ns, hns, hae⟩ := exists_subseq_ae_tendsto_of_integral_sq (ν := μ.restrict Ω)
    (f := φ₀) (g := Φ) (fun k ↦ (hφt k).1.continuous.aestronglyMeasurable.sub hΦm) hi1 hl1
  set φ : ℕ → M → ℝ := fun k ↦ φ₀ (ns k) with hφ
  have hφT : ∀ k, PDE.IsTestFnOn (𝔼 n) Ω (φ k) := fun k ↦ hφt _
  set E : ℕ → ℝ := fun k ↦ ∫ y in Ω, ‖rgrad (E := 𝔼 n) (φ k) y - rgrad (E := 𝔼 n) Φ y‖ ^ 2 ∂μ
    with hEdef
  have hE : Tendsto E atTop (𝓝 0) := hl2.comp hns.tendsto_atTop
  have hEi : ∀ k, IntegrableOn
      (fun y ↦ ‖rgrad (E := 𝔼 n) (φ k) y - rgrad (E := 𝔼 n) Φ y‖ ^ 2) Ω μ := fun k ↦ hi2 _
  have hE0 : ∀ k, 0 ≤ E k := fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _
  -- the gradient `X` of `Φ + K`
  set X : (y : M) → TangentSpace 𝓘(ℝ, 𝔼 n) y := fun y ↦ rgrad (E := 𝔼 n) (fun z ↦ Φ z + K z) y
    with hXdef
  have hXeq : ∀ᵐ y ∂μ, y ∈ Ω →
      X y = rgrad (E := 𝔼 n) Φ y + rgrad (E := 𝔼 n) K y ∧ MDiffAt K y := by
    filter_upwards [ae_mdifferentiableAt_of_lipschitzWith hμ hK] with y hy hyΩ
    refine ⟨?_, hy⟩
    have := PDE.rgrad_add (E := 𝔼 n)
      ((hΦ.contMDiffAt (hΩ.mem_nhds hyΩ)).mdifferentiableAt (by simp)) hy
    simpa only [Pi.add_def] using this
  have hXm : AEStronglyMeasurable (fun y ↦ ‖X y‖ ^ 2) (μ.restrict Ω) :=
    aestronglyMeasurable_norm_rgrad_sq _
  have hX2 : IntegrableOn (fun y ↦ ‖X y‖ ^ 2) Ω μ := by
    obtain ⟨L0, hL0⟩ := exists_lipschitzWith_of_contMDiff (hφt 0).1 (hφt 0).2.1
    have h0 := integrable_norm_rgrad_sq_of_lipschitzWith hμ hL0 (hφt 0).2.1
    have hbd : IntegrableOn (fun y ↦ 2 * (2 * ‖rgrad (E := 𝔼 n) (φ₀ 0) y‖ ^ 2 +
        2 * ‖rgrad (E := 𝔼 n) (φ₀ 0) y - rgrad (E := 𝔼 n) Φ y‖ ^ 2) + 2 * (L : ℝ) ^ 2) Ω μ :=
      (((h0.integrableOn.const_mul 2).add ((hi2 0).const_mul 2)).const_mul 2).add
        (integrableOn_const hμΩ.ne)
    refine hbd.mono' hXm ((ae_restrict_iff' hΩm).2 ?_)
    filter_upwards [hXeq] with y hy hyΩ
    rw [Real.norm_of_nonneg (sq_nonneg _), (hy hyΩ).1]
    have h1 := norm_sq_le_of_sub (rgrad (E := 𝔼 n) Φ y + rgrad (E := 𝔼 n) K y)
      (rgrad (E := 𝔼 n) Φ y) one_pos
    have h2 := norm_sq_le_of_sub (rgrad (E := 𝔼 n) Φ y) (rgrad (E := 𝔼 n) (φ₀ 0) y) one_pos
    have h3 := norm_rgrad_le_of_lipschitzWith (E := 𝔼 n) hK y
    rw [add_sub_cancel_left] at h1
    rw [norm_sub_rev] at h2
    have h4 : ‖rgrad (E := 𝔼 n) K y‖ ^ 2 ≤ (L : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h3 2
    norm_num at h1 h2
    nlinarith
  set IX := ∫ y in Ω, ‖X y‖ ^ 2 ∂μ with hIX
  -- the test functions
  set a : ℕ → M → ℝ := fun k y ↦ deriv Real.smoothTransition (φ k y + K y - δ) with ha
  set e : ℕ → (y : M) → TangentSpace 𝓘(ℝ, 𝔼 n) y :=
    fun k y ↦ rgrad (E := 𝔼 n) (φ k) y - rgrad (E := 𝔼 n) Φ y with he
  set ψ : ℕ → M → ℝ := fun k ↦ wmpTest Ω (φ k) K δ with hψ
  have hψp : ∀ k, (∃ L' : ℝ≥0, LipschitzWith L' (ψ k)) ∧ HasCompactSupport (ψ k) ∧
      tsupport (ψ k) ⊆ Ω := fun k ↦ lipschitzWith_wmpTest hΩ hΩc (hφT k) hK hKb hδ
  have hgψ : ∀ k, ∀ᵐ y ∂μ, y ∈ Ω → rgrad (E := 𝔼 n) (ψ k) y = a k y • (X y + e k y) := by
    intro k
    filter_upwards [hXeq] with y hy hyΩ
    rw [hψ, rgrad_wmpTest hΩ (hφT k).1 hyΩ (hy hyΩ).2, (hy hyΩ).1]
    congr 1
    simp only [he]
    abel
  have ham : ∀ k, AEStronglyMeasurable (a k) (μ.restrict Ω) := fun k ↦
    (hG'c.comp (((hφT k).1.continuous.add hK.continuous).sub continuous_const)).aestronglyMeasurable
  have ha0 : ∀ k y, 0 ≤ a k y ∧ a k y ≤ B := fun k y ↦ hBd _
  -- integrability on `Ω`
  have hI1 : ∀ k, IntegrableOn (fun y ↦ a k y * ‖X y‖ ^ 2) Ω μ := fun k ↦
    (hX2.const_mul B).mono' ((ham k).mul hXm) (Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (ha0 k y).1 (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (ha0 k y).2 (sq_nonneg _))
  have hJm : ∀ k, AEStronglyMeasurable (fun y ↦ a k y * ⟪X y, e k y⟫) (μ.restrict Ω) := by
    intro k
    refine (ham k).mul ?_
    have h := ((aemeasurable_inner_rgrad (n := n) (μ := μ.restrict Ω) (fun z ↦ Φ z + K z)
      (φ k)).sub (aemeasurable_inner_rgrad (n := n) (μ := μ.restrict Ω)
        (fun z ↦ Φ z + K z) Φ)).aestronglyMeasurable
    exact h.congr (Eventually.of_forall fun y ↦ by simp only [he, inner_sub_right]; rfl)
  have hJb : ∀ k s, 0 < s → ∀ y, |a k y * ⟪X y, e k y⟫| ≤
      B * (‖e k y‖ ^ 2 / (2 * s) + s * ‖X y‖ ^ 2 / 2) := by
    intro k s hs y
    rw [abs_mul, abs_of_nonneg (ha0 k y).1, real_inner_comm]
    exact mul_le_mul (ha0 k y).2 (abs_inner_le_sq _ _ hs) (abs_nonneg _) (by positivity)
  have hJbi : ∀ k s, IntegrableOn (fun y ↦ B * (‖e k y‖ ^ 2 / (2 * s) + s * ‖X y‖ ^ 2 / 2)) Ω μ :=
    fun k s ↦ (((hEi k).div_const _).add (((hX2.const_mul s).div_const 2))).const_mul _
  have hI2 : ∀ k, IntegrableOn (fun y ↦ a k y * ⟪X y, e k y⟫) Ω μ := fun k ↦
    (hJbi k 1).mono' (hJm k) (Eventually.of_forall fun y ↦ (Real.norm_eq_abs _).symm ▸
      hJb k 1 one_pos y)
  -- Step 1: testing the subsolution inequality
  have hS : ∀ k, ∫ y in Ω, a k y * ‖X y‖ ^ 2 ∂μ + ∫ y in Ω, a k y * ⟪X y, e k y⟫ ∂μ ≤ 0 := by
    intro k
    have h := hsub (ψ k) (hψp k).1 (hψp k).2.1 (hψp k).2.2
      (fun y ↦ (wmpTest_mem_Icc Ω (φ k) K δ y).1)
    rw [zero_mul, neg_zero] at h
    have h1 : ∫ y, ⟪X y, rgrad (E := 𝔼 n) (ψ k) y⟫ ∂μ =
        ∫ y in Ω, (a k y * ‖X y‖ ^ 2 + a k y * ⟪X y, e k y⟫) ∂μ := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun y hy ↦ by
        rw [rgrad_eq_zero_of_notMem_tsupport (fun h ↦ hy ((hψp k).2.2 h)), inner_zero_right]]
      refine setIntegral_congr_ae hΩm ?_
      filter_upwards [hgψ k] with y hy hyΩ
      rw [hy hyΩ, inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq]
      ring
    rw [← integral_add (hI1 k) (hI2 k), ← h1]
    exact h
  -- Step 2: the limit of the first term
  set ainf : M → ℝ := fun y ↦ deriv Real.smoothTransition (Φ y + K y - δ) with hainf
  have hlimpt : ∀ᵐ y ∂μ.restrict Ω, Tendsto (fun k ↦ a k y) atTop (𝓝 (ainf y)) := by
    filter_upwards [hae] with y hy
    exact (hG'c.tendsto _).comp ((hy.add tendsto_const_nhds).sub tendsto_const_nhds)
  have hIlim : Tendsto (fun k ↦ ∫ y in Ω, a k y * ‖X y‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ y in Ω, ainf y * ‖X y‖ ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun y ↦ B * ‖X y‖ ^ 2)
      (fun k ↦ (ham k).mul hXm) (hX2.const_mul B) (fun k ↦ Eventually.of_forall fun y ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (mul_nonneg (ha0 k y).1 (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (ha0 k y).2 (sq_nonneg _)
    · filter_upwards [hlimpt] with y hy
      exact hy.mul_const _
  -- Step 3: `∫_Ω G'(w) ‖X‖² ≤ 0`
  have hIinf : ∫ y in Ω, ainf y * ‖X y‖ ^ 2 ∂μ ≤ 0 := by
    have hs : ∀ s : ℝ, 0 < s → ∫ y in Ω, ainf y * ‖X y‖ ^ 2 ∂μ ≤ B * (s * IX / 2) := by
      intro s hs
      have hup : Tendsto (fun k ↦ B * (E k / (2 * s) + s * IX / 2)) atTop
          (𝓝 (B * (0 / (2 * s) + s * IX / 2))) :=
        ((hE.div_const _).add_const _).const_mul _
      rw [zero_div, zero_add] at hup
      refine le_of_tendsto_of_tendsto' hIlim hup fun k ↦ ?_
      have hJ : -(∫ y in Ω, a k y * ⟪X y, e k y⟫ ∂μ) ≤ B * (E k / (2 * s) + s * IX / 2) := by
        refine (neg_le_abs _).trans ((abs_integral_le_integral_abs).trans ?_)
        refine (integral_mono_of_nonneg (Eventually.of_forall fun y ↦ abs_nonneg _) (hJbi k s)
          (Eventually.of_forall fun y ↦ hJb k s hs y)).trans (le_of_eq ?_)
        rw [integral_const_mul, integral_add ((hEi k).div_const _) ((hX2.const_mul s).div_const 2),
          integral_div, integral_div, integral_const_mul]
      linarith [hS k]
    have hlim0 : Tendsto (fun s : ℝ ↦ B * (s * IX / 2)) (𝓝[>] 0) (𝓝 (B * (0 * IX / 2))) :=
      (((continuous_id.mul continuous_const).div_const 2).const_mul _).tendsto 0
        |>.mono_left nhdsWithin_le_nhds
    rw [zero_mul, zero_div, mul_zero] at hlim0
    exact ge_of_tendsto hlim0 (eventually_nhdsWithin_of_forall fun s hs' ↦ hs s hs')
  -- Step 4: the Poincaré inequality for `ψ_k`
  have hPk : ∀ k, ∫ y, ψ k y ^ 2 ∂μ ≤
      C * (2 * B * ∫ y in Ω, a k y * ‖X y‖ ^ 2 ∂μ + 2 * B ^ 2 * E k) := by
    intro k
    obtain ⟨⟨Lk, hLk⟩, hck, hsk⟩ := hψp k
    refine (PDE.DirichletPoincare.lipschitz hP hC0 hμ hLk hck hsk hΩ).trans
      (mul_le_mul_of_nonneg_left ?_ hC0)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun y hy ↦ by
      rw [rgrad_eq_zero_of_notMem_tsupport (fun h ↦ hy (hsk h)), norm_zero]; norm_num]
    have hbd : IntegrableOn
        (fun y ↦ 2 * B * (a k y * ‖X y‖ ^ 2) + 2 * B ^ 2 * ‖e k y‖ ^ 2) Ω μ :=
      ((hI1 k).const_mul _).add ((hEi k).const_mul _)
    refine (integral_mono_of_nonneg (Eventually.of_forall fun y ↦ sq_nonneg _) hbd
      ((ae_restrict_iff' hΩm).2 ?_)).trans (le_of_eq ?_)
    · filter_upwards [hgψ k] with y hy hyΩ
      rw [hy hyΩ, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have h1 := norm_sq_le_of_sub (X y + e k y) (X y) one_pos
      rw [add_sub_cancel_left] at h1
      norm_num at h1
      obtain ⟨h0a, haB⟩ := ha0 k y
      have h2 : a k y ^ 2 ≤ B * a k y := by nlinarith
      have h3 : a k y ^ 2 ≤ (B : ℝ) ^ 2 := by nlinarith
      have hX0 := sq_nonneg ‖X y‖
      have he0 := sq_nonneg ‖e k y‖
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (a k y)),
        mul_le_mul_of_nonneg_right h2 hX0, mul_le_mul_of_nonneg_right h3 he0]
    · rw [integral_add ((hI1 k).const_mul _) ((hEi k).const_mul _), integral_const_mul,
        integral_const_mul]
  -- Step 5: passing to the limit
  have hψΩ : ∀ k, ∫ y, ψ k y ^ 2 ∂μ =
      ∫ y in Ω, Real.smoothTransition (φ k y + K y - δ) ^ 2 ∂μ := by
    intro k
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun y hy ↦ by
      simp [hψ, wmpTest, indicator_of_notMem hy]]
    exact setIntegral_congr_fun hΩm fun y hy ↦ by simp [hψ, wmpTest, indicator_of_mem hy]
  set winf : M → ℝ := fun y ↦ Real.smoothTransition (Φ y + K y - δ) ^ 2 with hwinf
  have hGcont : ContinuousOn winf Ω :=
    (Real.smoothTransition.continuous.comp_continuousOn
      ((hΦ.continuousOn.add hK.continuous.continuousOn).sub continuousOn_const)).pow 2
  have hG01 : ∀ x : ℝ, ‖Real.smoothTransition x ^ 2‖ ≤ 1 := fun x ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (Real.smoothTransition.nonneg x) (Real.smoothTransition.le_one x)
  have hWlim : Tendsto (fun k ↦ ∫ y in Ω, Real.smoothTransition (φ k y + K y - δ) ^ 2 ∂μ)
      atTop (𝓝 (∫ y in Ω, winf y ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun k ↦ ?_)
      (integrable_const 1) (fun k ↦ Eventually.of_forall fun y ↦ hG01 _) ?_
    · exact ((Real.smoothTransition.continuous.comp (((hφT k).1.continuous.add
        hK.continuous).sub continuous_const)).pow 2).aestronglyMeasurable
    · filter_upwards [hae] with y hy
      exact ((Real.smoothTransition.continuous.tendsto _).comp
        ((hy.add tendsto_const_nhds).sub tendsto_const_nhds)).pow 2
  have hUlim : Tendsto (fun k ↦ C * (2 * B * ∫ y in Ω, a k y * ‖X y‖ ^ 2 ∂μ + 2 * B ^ 2 * E k))
      atTop (𝓝 (C * (2 * B * ∫ y in Ω, ainf y * ‖X y‖ ^ 2 ∂μ + 2 * B ^ 2 * 0))) :=
    ((hIlim.const_mul _).add (hE.const_mul _)).const_mul _
  have hW0 : ∫ y in Ω, winf y ∂μ ≤ 0 := by
    have h1 := le_of_tendsto_of_tendsto' hWlim hUlim fun k ↦ (hψΩ k) ▸ hPk k
    have h2 : C * (2 * B * ∫ y in Ω, ainf y * ‖X y‖ ^ 2 ∂μ + 2 * B ^ 2 * 0) ≤ 0 := by
      rw [mul_zero, add_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hC0
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hIinf)
    linarith
  -- Step 6: `G(w) = 0` on `Ω`
  intro y₀ hy₀
  by_contra hlt
  push Not at hlt
  have hpos : 0 < winf y₀ := pow_pos (Real.smoothTransition.pos_of_pos (by linarith)) 2
  set O := Ω ∩ winf ⁻¹' Ioi (winf y₀ / 2) with hOdef
  have hO : IsOpen O := hGcont.isOpen_inter_preimage hΩ isOpen_Ioi
  have := PDE.isOpenPosMeasure_of_isRiemannianVolume hμ
  have hμO : 0 < μ O := hO.measure_pos μ ⟨y₀, hy₀, by simp only [mem_preimage, mem_Ioi]; linarith⟩
  have hμOf : μ O ≠ ⊤ := ne_top_of_le_ne_top hμΩ.ne (measure_mono inter_subset_left)
  have hint : IntegrableOn winf Ω μ :=
    (integrable_const (1 : ℝ)).mono' (hGcont.aestronglyMeasurable hΩm)
      (Eventually.of_forall fun y ↦ hG01 _)
  have h1 : winf y₀ / 2 * μ.real O ≤ ∫ y in O, winf y ∂μ :=
    setIntegral_ge_of_const_le_real hO.measurableSet hμOf (fun y hy ↦ le_of_lt hy.2)
      (hint.mono_set inter_subset_left)
  have h2 : ∫ y in O, winf y ∂μ ≤ ∫ y in Ω, winf y ∂μ :=
    setIntegral_mono_set hint (Eventually.of_forall fun y ↦ sq_nonneg _)
      (Eventually.of_forall inter_subset_left)
  have h3 : 0 < μ.real O := ENNReal.toReal_pos hμO.ne' hμOf
  nlinarith

/-- **Weak maximum principle** (`H¹₀` + Lipschitz form). -/
theorem le_zero_of_isDistSubsolOn (hμ : IsRiemannianVolume n M μ) {Ω : Set M} (hΩ : IsOpen Ω)
    (hΩc : IsCompact (closure Ω)) (hΩM : closure Ω ≠ univ) {Φ K : M → ℝ}
    (hΦ : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ Φ Ω) (hΦ0 : PDE.IsH10Limit (n := n) μ Ω Φ)
    {L : ℝ≥0} (hK : LipschitzWith L K) (hKb : ∀ y ∈ frontier Ω, K y ≤ 0)
    (hsub : IsDistSubsolOn (n := n) μ Ω (fun y ↦ Φ y + K y) 0) : ∀ y ∈ Ω, Φ y + K y ≤ 0 :=
  fun y hy ↦ le_of_forall_pos_le_add fun δ hδ ↦ by
    rw [zero_add]
    exact le_of_isDistSubsolOn_aux hμ hΩ hΩc hΩM hΦ hΦ0 hK hKb hsub hδ y hy

end IntermediateCurvature
