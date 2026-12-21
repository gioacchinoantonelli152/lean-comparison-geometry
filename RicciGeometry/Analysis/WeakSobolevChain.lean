module

public import RicciGeometry.Analysis.WeakSobolevLim

/-!
# `W^{1,2}` preliminaries for the chain rule

* `locallyIntegrableOn_of_memLp`: `L²(Ω) ⊆ L¹_loc(Ω)` for open `Ω` and locally finite `μ`;
* `IsWeakSubsolution.add_const`: `u + c` is again a weak subsolution (`λ, c ≥ 0`);
* `exists_ae_tendsto_of_lintegral_sq`: `L²(K)` convergence has an a.e. convergent subsequence;
* `lintegral_enorm_sq_lt_top_of_tendsto`: the limit gradient is in `L²(K)`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- `L²(Ω) ⊆ L¹_loc(Ω)` for an open set `Ω` and a locally finite measure. -/
theorem locallyIntegrableOn_of_memLp {μ : Measure M} [IsLocallyFiniteMeasure μ] {Ω : Set M}
    {u : M → ℝ} (hΩ : IsOpen Ω) (h : MemLp u 2 (μ.restrict Ω)) : LocallyIntegrableOn u Ω μ := by
  intro x hx
  obtain ⟨t, ht, hlt⟩ := μ.finiteAt_nhds x
  refine ⟨t ∩ Ω, ?_, ?_⟩
  · rw [hΩ.nhdsWithin_eq hx]
    exact inter_mem ht (hΩ.mem_nhds hx)
  · have hfin : μ (t ∩ Ω) < ⊤ := (measure_mono inter_subset_left).trans_lt hlt
    have : IsFiniteMeasure (μ.restrict (t ∩ Ω)) := ⟨by simpa [Measure.restrict_apply_univ] using hfin⟩
    have hle : μ.restrict (t ∩ Ω) ≤ μ.restrict Ω := Measure.restrict_mono inter_subset_right le_rfl
    exact (h.mono_measure hle).integrable (by norm_num)

/-- Adding a nonnegative constant to a weak subsolution (`λ ≥ 0`) gives a weak subsolution: the
constant is annihilated by `∫ Δφ = 0`, and `-λ c ∫ φ ≤ 0`. -/
theorem IsWeakSubsolution.add_const [SigmaCompactSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {Ω : Set M} {u : M → ℝ} {lam : ℝ}
    (hu : LocallyIntegrableOn u Ω μ) (hs : IsWeakSubsolution (n := n) μ Ω u lam) (hlam : 0 ≤ lam)
    {c : ℝ} (hc : 0 ≤ c) : IsWeakSubsolution (n := n) μ Ω (fun x ↦ u x + c) lam := by
  have hfin := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  intro φ hφ hcpt hΩ hφ0
  have h := hs φ hφ hcpt hΩ hφ0
  have hX := isTestFieldOn_rgrad (n := n) hφ hcpt hΩ
  have hK : IsCompact (tsupport φ) := hcpt
  have I1 : Integrable (fun x ↦ u x * φ x) μ :=
    integrable_mul_of_vanishing hK (hu.integrableOn_compact_subset hΩ hK) hφ.continuous
      fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have I2 : Integrable (fun x ↦ u x * rlap (𝔼 n) φ x) μ := by
    simpa only [rlap_eq] using HasWeakGradOn.integrable_mul_rdiv hu hX
  have I3 : Integrable φ μ := hφ.continuous.integrable_of_hasCompactSupport hcpt
  have I4 : Integrable (rlap (𝔼 n) φ) μ := by
    obtain ⟨K, hK', -, -, hd⟩ := hX.rdiv_eq_zero
    exact (hX.continuous_rdiv).integrable_of_hasCompactSupport (HasCompactSupport.intro hK' hd)
  have hzero : ∫ x, rlap (𝔼 n) φ x ∂μ = 0 := by
    have := integral_mul_rdiv hμ (f := fun _ : M ↦ (1 : ℝ)) contMDiff_const
      ((cmdiff_infty_rgrad (n := n) hφ).of_le (by simp)) hK
      (fun z hz ↦ rgrad_eq_zero_of_notMem_tsupport hz)
    simpa [rlap_eq, rgrad_const] using this
  have e1 : ∫ x, (u x + c) * φ x ∂μ = ∫ x, u x * φ x ∂μ + c * ∫ x, φ x ∂μ := by
    simp only [add_mul]
    rw [integral_add I1 (I3.const_mul c), integral_const_mul]
  have e2 : ∫ x, (u x + c) * rlap (𝔼 n) φ x ∂μ = ∫ x, u x * rlap (𝔼 n) φ x ∂μ := by
    simp only [add_mul]
    rw [integral_add I2 (I4.const_mul c), integral_const_mul, hzero]
    simp
  have hφint : 0 ≤ ∫ x, φ x ∂μ := integral_nonneg hφ0
  rw [e1, e2]
  nlinarith [mul_nonneg (mul_nonneg hlam hc) hφint]

/-- `(a + b)² ≤ 2 (a² + b²)` in `ℝ≥0∞`. -/
theorem ennreal_add_sq_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  norm_cast
  rw [← NNReal.coe_le_coe]
  push_cast
  nlinarith [sq_nonneg ((a : ℝ) - b)]

/-- `L²(K)` convergence has an a.e. convergent subsequence. -/
theorem exists_ae_tendsto_of_lintegral_sq {μ : Measure M} {K : Set M} {f : ℕ → M → ℝ} {g : M → ℝ}
    (hf : ∀ k, AEMeasurable (f k) (μ.restrict K)) (hg : AEMeasurable g (μ.restrict K))
    (h : Tendsto (fun k ↦ ∫⁻ x in K, ‖f k x - g x‖ₑ ^ 2 ∂μ) atTop (𝓝 0)) :
    ∃ ms : ℕ → ℕ, StrictMono ms ∧
      ∀ᵐ x ∂μ.restrict K, Tendsto (fun k ↦ f (ms k) x) atTop (𝓝 (g x)) := by
  refine TendstoInMeasure.exists_seq_tendsto_ae (tendstoInMeasure_of_ne_top fun ε hε hεt ↦ ?_)
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
  have hε2t : ε ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hεt
  have hb : Tendsto (fun k ↦ (∫⁻ x in K, ‖f k x - g x‖ₑ ^ 2 ∂μ) * (ε ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const h (Or.inr (ENNReal.inv_ne_top.2 hε2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ ↦ bot_le)
    fun k ↦ ?_
  have hm : AEMeasurable (fun x ↦ ‖f k x - g x‖ₑ ^ 2) (μ.restrict K) :=
    ((hf k).sub hg).enorm.pow_const 2
  have := meas_ge_le_lintegral_div hm hε2 hε2t
  rw [div_eq_mul_inv] at this
  refine le_trans (measure_mono fun x hx ↦ ?_) this
  simp only [mem_ofPred_eq, edist_eq_enorm_sub] at hx ⊢
  exact pow_le_pow_left' hx 2

/-- The limit gradient of an `H^{1,2}_loc` limit lies in `L²(K)` for compact `K`. -/
theorem lintegral_enorm_sq_lt_top_of_tendsto {μ : Measure M} [IsLocallyFiniteMeasure μ]
    {K : Set M} (hK : IsCompact K) {w : ℕ → M → ℝ} (hw : ∀ k, CMDiff ∞ (w k))
    {V : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x}
    (h : Tendsto (fun k ↦ ∫⁻ x in K, ‖rgrad (E := 𝔼 n) (w k) x - V x‖ₑ ^ 2 ∂μ) atTop (𝓝 0)) :
    ∫⁻ x in K, ‖V x‖ₑ ^ 2 ∂μ < ⊤ := by
  obtain ⟨k, hk⟩ := (h.eventually (gt_mem_nhds (zero_lt_one' ℝ≥0∞))).exists
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hgr : CMDiff 1 (T% (rgrad (E := 𝔼 n) (w k))) := (cmdiff_infty_rgrad (hw k)).of_le (by simp)
  have hXn : Continuous fun x ↦ ‖rgrad (E := 𝔼 n) (w k) x‖ := by
    have e : (fun x ↦ ‖rgrad (E := 𝔼 n) (w k) x‖) =
        fun x ↦ √⟪rgrad (E := 𝔼 n) (w k) x, rgrad (E := 𝔼 n) (w k) x⟫ :=
      funext fun x ↦ norm_eq_sqrt_real_inner _
    rw [e]
    exact (continuous_inner_sections hgr hgr).sqrt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hXn.continuousOn
  have hKfin : μ K < ⊤ := hK.measure_lt_top
  have hpt : ∀ x ∈ K, ‖V x‖ₑ ^ 2 ≤ 2 * ‖rgrad (E := 𝔼 n) (w k) x - V x‖ₑ ^ 2 +
      2 * (ENNReal.ofReal C) ^ 2 := by
    intro x hx
    have h1 : ‖V x‖ₑ ≤ ‖rgrad (E := 𝔼 n) (w k) x - V x‖ₑ + ENNReal.ofReal C := by
      calc ‖V x‖ₑ = ‖rgrad (E := 𝔼 n) (w k) x - (rgrad (E := 𝔼 n) (w k) x - V x)‖ₑ := by
            rw [sub_sub_cancel]
        _ ≤ ‖rgrad (E := 𝔼 n) (w k) x‖ₑ + ‖rgrad (E := 𝔼 n) (w k) x - V x‖ₑ := enorm_sub_le
        _ ≤ _ := by
          rw [add_comm]
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (by simpa using hC x hx)
    calc ‖V x‖ₑ ^ 2 ≤ (‖rgrad (E := 𝔼 n) (w k) x - V x‖ₑ + ENNReal.ofReal C) ^ 2 := by gcongr
      _ ≤ _ := by
        have := ennreal_add_sq_le ‖rgrad (E := 𝔼 n) (w k) x - V x‖ₑ (ENNReal.ofReal C)
        simpa [mul_add] using this
  calc ∫⁻ x in K, ‖V x‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ x in K, (2 * ‖rgrad (E := 𝔼 n) (w k) x - V x‖ₑ ^ 2 +
          2 * (ENNReal.ofReal C) ^ 2) ∂μ := setLIntegral_mono' hKm hpt
    _ = 2 * ∫⁻ x in K, ‖rgrad (E := 𝔼 n) (w k) x - V x‖ₑ ^ 2 ∂μ +
          2 * (ENNReal.ofReal C) ^ 2 * μ K := by
      rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by simp),
        setLIntegral_const]
    _ < ⊤ := by
        refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
        · exact ENNReal.mul_lt_top (by simp) (hk.trans ENNReal.one_lt_top)
        · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp)
            (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)) hKfin

/-- `‖G a - G b‖ₑ ≤ L ‖a - b‖ₑ` for a function with `|G'| ≤ L`. -/
theorem enorm_sub_le_of_deriv_le {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) {L : ℝ≥0}
    (hL : ∀ t, ‖deriv G t‖ ≤ L) (a b : ℝ) : ‖G a - G b‖ₑ ≤ L * ‖a - b‖ₑ := by
  have hLip : LipschitzWith L G := lipschitzWith_of_nnnorm_deriv_le (hG.differentiable (by simp))
    fun x ↦ by simpa [← NNReal.coe_le_coe] using hL x
  simpa [edist_eq_enorm_sub] using hLip.edist_le_mul a b

/-- **Chain rule, sequence form.** For smooth `w_k` with `w_k → u` and `∇w_k → V` in `L²(K)`
(`K` compact) and `G` smooth with `|G'| ≤ L`: `G ∘ w_k → G ∘ u` and `∇(G ∘ w_k) → G'(u) V` in `L²(K)`
(a.e. subsequence and dominated convergence). `u` and `‖V‖` must be a.e. measurable on `K`. -/
theorem comp_smooth_tendsto {μ : Measure M} [IsLocallyFiniteMeasure μ] {K : Set M}
    (hK : IsCompact K) {u : M → ℝ} {V : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} {w : ℕ → M → ℝ}
    (hw : ∀ k, CMDiff ∞ (w k))
    (h1 : Tendsto (fun k ↦ ∫⁻ x in K, ‖w k x - u x‖ₑ ^ 2 ∂μ) atTop (𝓝 0))
    (h2 : Tendsto (fun k ↦ ∫⁻ x in K, ‖rgrad (E := 𝔼 n) (w k) x - V x‖ₑ ^ 2 ∂μ) atTop (𝓝 0))
    (hu' : AEMeasurable u (μ.restrict K)) (hV' : AEMeasurable (fun x ↦ ‖V x‖ₑ) (μ.restrict K))
    {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) {L : ℝ≥0} (hL : ∀ t, ‖deriv G t‖ ≤ L) :
    Tendsto (fun k ↦ ∫⁻ x in K, ‖G (w k x) - G (u x)‖ₑ ^ 2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ∫⁻ x in K, ‖rgrad (E := 𝔼 n) (fun x ↦ G (w k x)) x -
      deriv G (u x) • V x‖ₑ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hGd : Continuous (deriv G) := hG.continuous_deriv (by simp)
  have hGdL : ∀ t, ‖deriv G t‖ₑ ≤ L := fun t ↦ by
    rw [← ofReal_norm]
    simpa using ENNReal.ofReal_le_ofReal (hL t)
  refine ⟨tendsto_lintegral_sq_of_le hKm (c := (L : ℝ≥0∞)) ENNReal.coe_ne_top
    (d := fun k x ↦ ‖w k x - u x‖ₑ) h1 fun k x _ ↦ enorm_sub_le_of_deriv_le hG hL _ _, ?_⟩
  have hV2 := lintegral_enorm_sq_lt_top_of_tendsto hK hw h2
  have hwm : ∀ k, Measurable (w k) := fun k ↦ (hw k).continuous.measurable
  -- the troublesome term
  set b : ℕ → M → ℝ≥0∞ := fun k x ↦ (‖deriv G (w k x) - deriv G (u x)‖ₑ * ‖V x‖ₑ) ^ 2 with hb
  have hbm : ∀ k, AEMeasurable (b k) (μ.restrict K) := fun k ↦ by
    have : AEMeasurable (fun x ↦ ‖deriv G (w k x) - deriv G (u x)‖ₑ) (μ.restrict K) :=
      (((hGd.measurable.comp (hwm k)).aemeasurable).sub (hGd.measurable.comp_aemeasurable hu')).enorm
    exact (this.mul hV').pow_const 2
  have hbt : Tendsto (fun k ↦ ∫⁻ x in K, b k x ∂μ) atTop (𝓝 0) := by
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨ms, hms, hae⟩ := exists_ae_tendsto_of_lintegral_sq (f := fun k ↦ w (ns k)) (g := u)
      (fun k ↦ (hwm _).aemeasurable) hu' (h1.comp hns)
    have hfin : ∫⁻ x in K, (2 * L * ‖V x‖ₑ) ^ 2 ∂μ ≠ ⊤ := by
      have : ∀ x, (2 * (L : ℝ≥0∞) * ‖V x‖ₑ) ^ 2 = (2 * L) ^ 2 * ‖V x‖ₑ ^ 2 := fun x ↦ by ring
      simp only [this]
      rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.mul_ne_top (by simp) (by simp)))]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.mul_ne_top (by simp) (by simp)))
        hV2.ne
    have := tendsto_lintegral_of_dominated_convergence' (μ := μ.restrict K)
      (F := fun k ↦ b (ns (ms k))) (f := fun _ ↦ 0) (fun x ↦ (2 * L * ‖V x‖ₑ) ^ 2)
      (fun k ↦ hbm _) (fun k ↦ Eventually.of_forall fun x ↦ ?_) hfin ?_
    · exact ⟨ms, by simpa using this⟩
    · simp only [hb]
      gcongr
      calc ‖deriv G (w (ns (ms k)) x) - deriv G (u x)‖ₑ
          ≤ ‖deriv G (w (ns (ms k)) x)‖ₑ + ‖deriv G (u x)‖ₑ := enorm_sub_le
        _ ≤ L + L := add_le_add (hGdL _) (hGdL _)
        _ = 2 * L := by ring
    · filter_upwards [hae] with x hx
      have h3 : Tendsto (fun k ↦ deriv G (w (ns (ms k)) x)) atTop (𝓝 (deriv G (u x))) :=
        (hGd.tendsto _).comp hx
      have h4 : Tendsto (fun k ↦ ‖deriv G (w (ns (ms k)) x) - deriv G (u x)‖ₑ) atTop (𝓝 0) := by
        have := ((continuous_enorm (E := ℝ)).tendsto (deriv G (u x) - deriv G (u x))).comp
          (h3.sub_const (deriv G (u x)))
        simpa [Function.comp_def] using this
      have h5 := ENNReal.Tendsto.mul_const h4 (Or.inr (by simp : ‖V x‖ₑ ≠ ⊤))
      have h6 := ((ENNReal.continuous_pow 2).tendsto _).comp h5
      simpa [hb, Function.comp_def] using h6
  -- the pointwise bound
  have hpt : ∀ k, ∀ x ∈ K, ‖rgrad (E := 𝔼 n) (fun x ↦ G (w k x)) x - deriv G (u x) • V x‖ₑ ^ 2 ≤
      2 * (L : ℝ≥0∞) ^ 2 * ‖rgrad (E := 𝔼 n) (w k) x - V x‖ₑ ^ 2 + 2 * b k x := by
    intro k x _
    have hw1 : CMDiff 1 (w k) := (hw k).of_le (by simp)
    have hd : MDiffAt (w k) x := (hw1 x).mdifferentiableAt one_ne_zero
    rw [rgrad_comp ((hG.differentiable (by simp)) _) hd]
    have e : deriv G (w k x) • rgrad (E := 𝔼 n) (w k) x - deriv G (u x) • V x =
        deriv G (w k x) • (rgrad (E := 𝔼 n) (w k) x - V x) +
          (deriv G (w k x) - deriv G (u x)) • V x := by
      rw [smul_sub, sub_smul]; abel
    rw [e]
    calc _ ≤ (L * ‖rgrad (E := 𝔼 n) (w k) x - V x‖ₑ +
          ‖deriv G (w k x) - deriv G (u x)‖ₑ * ‖V x‖ₑ) ^ 2 := by
          gcongr
          refine enorm_add_le _ _ |>.trans (add_le_add ?_ ?_)
          · rw [enorm_smul]; gcongr; exact hGdL _
          · rw [enorm_smul]
      _ ≤ 2 * ((L * ‖rgrad (E := 𝔼 n) (w k) x - V x‖ₑ) ^ 2 +
          (‖deriv G (w k x) - deriv G (u x)‖ₑ * ‖V x‖ₑ) ^ 2) := ennreal_add_sq_le _ _
      _ = _ := by simp only [hb]; ring
  have hc1 : (2 * (L : ℝ≥0∞) ^ 2) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
  have hup : Tendsto (fun k ↦ 2 * (L : ℝ≥0∞) ^ 2 *
      ∫⁻ x in K, ‖rgrad (E := 𝔼 n) (w k) x - V x‖ₑ ^ 2 ∂μ + 2 * ∫⁻ x in K, b k x ∂μ) atTop
      (𝓝 0) := by
    have a1 := ENNReal.Tendsto.const_mul h2 (Or.inr hc1)
    have a2 := ENNReal.Tendsto.const_mul hbt (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ⊤))
    simpa using a1.add a2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ ↦ bot_le)
    fun k ↦ ?_
  calc _ ≤ ∫⁻ x in K, (2 * (L : ℝ≥0∞) ^ 2 * ‖rgrad (E := 𝔼 n) (w k) x - V x‖ₑ ^ 2 +
        2 * b k x) ∂μ := setLIntegral_mono' hKm (hpt k)
    _ = _ := by
      rw [lintegral_add_right' _ ((hbm k).const_mul 2), lintegral_const_mul' _ _ hc1,
        lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]

/-- **Chain rule in `H^{1,2}_loc`.** If `u` is an `H^{1,2}_loc(Ω)` limit with gradient `V` and `G` is
smooth with bounded derivative `|G'| ≤ L`, then `G ∘ u` is an `H^{1,2}_loc(Ω)` limit with gradient
`G'(u) V` (approximants `G ∘ w_k`).  `u` and `‖V‖` must be a.e. measurable (this cannot be derived
from `IsH12LocLimit`). -/
theorem IsH12LocLimit.comp_smooth {μ : Measure M} [IsLocallyFiniteMeasure μ] {Ω : Set M}
    {u : M → ℝ} {V : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} (h : IsH12LocLimit μ Ω u V)
    (hu : AEMeasurable u (μ.restrict Ω)) (hVn : AEMeasurable (fun x ↦ ‖V x‖ₑ) (μ.restrict Ω))
    {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) {L : ℝ≥0} (hL : ∀ t, ‖deriv G t‖ ≤ L) :
    IsH12LocLimit μ Ω (fun x ↦ G (u x)) (fun x ↦ deriv G (u x) • V x) := by
  obtain ⟨w, hw, hlim⟩ := h
  refine ⟨fun k x ↦ G (w k x), fun k ↦ hG.comp_contMDiff (hw k), fun K hK hKΩ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hlim K hK hKΩ
  have hmono : μ.restrict K ≤ μ.restrict Ω := Measure.restrict_mono hKΩ le_rfl
  exact comp_smooth_tendsto hK hw h1 h2 (hu.mono_measure hmono) (hVn.mono_measure hmono) hG hL

end RicciGeometry
