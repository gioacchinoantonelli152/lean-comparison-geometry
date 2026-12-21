module

public import RicciGeometry.Analysis.WeakSobolevPoincare
public import RicciGeometry.Analysis.Sobolev
public import RicciGeometry.Analysis.SobolevPoincareLocalLayer
public import RicciGeometry.Analysis.SobolevPoincareLocalConst

/-!
# Level estimates for Theorem 14.5

For a smooth `f`, Lemma 14.9 applied to the smooth truncation `truncLevel t ∘ f` bounds the measure
of `{f ≥ 2t} ∩ B` by the gradient of `f` on the dyadic shell `{t ≤ f ≤ 2t}` (for
`t ≥ 2 ⨍_{B_{R/8}} |f|`); the dyadic layer cake then bounds `∫_B (f⁺)^q`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Finset
open scoped ENNReal NNReal Manifold ContDiff

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace RicciGeometry

theorem truncLevel_le_abs {t : ℝ} (ht : 0 < t) (y : ℝ) : truncLevel t y ≤ |y| := by
  by_cases h : y ≤ t
  · rw [truncLevel_eq_zero ht h]; exact abs_nonneg _
  · push Not at h
    exact (truncLevel_le ht.le y).trans (h.le.trans (le_abs_self y))

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M]

/-- The dyadic-shell indicator times the gradient norm, as a function on `M`. -/
theorem integrableOn_ind_mul_norm_rgrad {μ : Measure M} [IsLocallyFiniteMeasure μ]
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ f) (p : M) (r : ℝ) (t : ℝ) :
    IntegrableOn (fun x ↦ (if t ≤ f x ∧ f x ≤ 2 * t then (1 : ℝ) else 0) *
      ‖rgrad (E := 𝔼 n) f x‖) (eball p (ENNReal.ofReal r)) μ := by
  have hcpt : IsCompact (closedEBall p (ENNReal.ofReal r)) :=
    isCompact_closedEBall_of_complete n p ENNReal.ofReal_ne_top
  have hgc := continuous_norm_rgrad hf
  have hgi : IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) f x‖) (eball p (ENNReal.ofReal r)) μ :=
    (hgc.continuousOn.integrableOn_compact hcpt).mono_set eball_subset_closedEBall
  have hindm : Measurable fun x ↦ (if t ≤ f x ∧ f x ≤ 2 * t then (1 : ℝ) else 0) :=
    Measurable.ite ((measurableSet_le measurable_const hf.continuous.measurable).inter
      (measurableSet_le hf.continuous.measurable measurable_const)) measurable_const
      measurable_const
  refine hgi.mono' (hindm.mul hgc.measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have h01 : (0 : ℝ) ≤ (if t ≤ f x ∧ f x ≤ 2 * t then (1 : ℝ) else 0) ∧
      (if t ≤ f x ∧ f x ≤ 2 * t then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h01.1 (norm_nonneg _))]
  exact mul_le_of_le_one_left (norm_nonneg _) h01.2

/-- **Level estimate**: Lemma 14.9 on the truncation `truncLevel t ∘ f`. -/
theorem level_estimate (hn : 2 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ f) (p : M) {R : ℝ} (hR : 0 < R)
    {t : ℝ} (ht : 0 < t)
    (hta : 2 * ⨍ y in eball p (ENNReal.ofReal (R / 8)), |f y| ∂μ ≤ t) :
    t ^ hedbergExp n * μ.real ({x | 2 * t ≤ f x} ∩ eball p (ENNReal.ofReal R)) ≤
      4 ^ hedbergExp n * (weakSobConst n (k * R ^ 2) * R ^ hedbergExp n *
        (μ.real (eball p (ENNReal.ofReal R)) *
          ((μ.real (eball p (ENNReal.ofReal R)))⁻¹) ^ hedbergExp n) *
        stBound ^ hedbergExp n) *
      (∫ x in eball p (ENNReal.ofReal R),
        (if t ≤ f x ∧ f x ≤ 2 * t then (1 : ℝ) else 0) * ‖rgrad (E := 𝔼 n) f x‖ ∂μ) ^
          hedbergExp n := by
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set q := hedbergExp n with hqd
  have hq1 : 1 ≤ q := one_le_hedbergExp hn
  have hq0 : 0 < q := by linarith
  set B := eball p (ENNReal.ofReal R) with hB
  set B' := eball p (ENNReal.ofReal (R / 8)) with hB'
  have hcpt : ∀ (z : M) (r : ℝ), IsCompact (closedEBall z (ENNReal.ofReal r)) := fun z r ↦
    isCompact_closedEBall_of_complete n z ENNReal.ofReal_ne_top
  have hfinb : ∀ (z : M) (r : ℝ), μ (eball z (ENNReal.ofReal r)) ≠ ⊤ := fun z r ↦
    ((measure_mono eball_subset_closedEBall).trans_lt (hcpt z r).measure_lt_top).ne
  set V := μ.real B with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hst := stBound_nonneg
  set φ : M → ℝ := fun x ↦ truncLevel t (f x) with hφd
  have hφ : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ φ := (contDiff_truncLevel t).comp_contMDiff hf
  set m := ⨍ y in B', φ y ∂μ with hm
  have h149 : (t / 4) ^ q * μ.real {x | x ∈ B ∧ t / 4 < |φ x - ⨍ y in B', φ y ∂μ|} ≤
      weakSobConst n (k * R ^ 2) * R ^ q * V * (⨍ x in B, ‖rgrad (E := 𝔼 n) φ x‖ ∂μ) ^ q :=
    weak_sobolev_poincare hn hk hRic hμ hφ p hR (t := t / 4) (by positivity)
  -- the average of the truncation
  have hφi : IntegrableOn φ B' μ :=
    (hφ.continuous.continuousOn.integrableOn_compact (hcpt p (R / 8))).mono_set
      eball_subset_closedEBall
  have hfi : IntegrableOn (fun y ↦ |f y|) B' μ :=
    (hf.continuous.abs.continuousOn.integrableOn_compact (hcpt p (R / 8))).mono_set
      eball_subset_closedEBall
  have hmle : m ≤ t / 2 := by
    have h1 : ∫ y in B', φ y ∂μ ≤ ∫ y in B', |f y| ∂μ :=
      setIntegral_mono_on hφi hfi isOpen_eball.measurableSet fun y _ ↦ truncLevel_le_abs ht _
    have h2 : m ≤ ⨍ y in B', |f y| ∂μ := by
      rw [hm, setAverage_eq, setAverage_eq]
      simp only [smul_eq_mul]
      exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 measureReal_nonneg)
    linarith
  -- the level set
  have hsub : {x | 2 * t ≤ f x} ∩ B ⊆ {x | x ∈ B ∧ t / 4 < |φ x - m|} := by
    intro x hx
    refine ⟨hx.2, ?_⟩
    have hφx : φ x = t := truncLevel_eq_self ht hx.1
    rw [hφx]
    have := le_abs_self (t - m)
    linarith
  have hS : μ {x | x ∈ B ∧ t / 4 < |φ x - m|} ≠ ⊤ :=
    ne_top_of_le_ne_top (hfinb p R) (measure_mono fun x hx ↦ hx.1)
  have hmono := measureReal_mono hsub hS
  -- the gradient of the truncation
  have hI := integrableOn_ind_mul_norm_rgrad (μ := μ) hf p R t
  have hgφ : ∫ x in B, ‖rgrad (E := 𝔼 n) φ x‖ ∂μ ≤
      stBound * ∫ x in B, (if t ≤ f x ∧ f x ≤ 2 * t then (1 : ℝ) else 0) *
        ‖rgrad (E := 𝔼 n) f x‖ ∂μ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on
      (((continuous_norm_rgrad hφ).continuousOn.integrableOn_compact (hcpt p R)).mono_set
        eball_subset_closedEBall) (hI.const_mul _) isOpen_eball.measurableSet fun x _ ↦ ?_
    exact norm_rgrad_truncLevel_le (hf.of_le (by simp)) ht x
  set I := ∫ x in B, (if t ≤ f x ∧ f x ≤ 2 * t then (1 : ℝ) else 0) *
        ‖rgrad (E := 𝔼 n) f x‖ ∂μ with hId
  have hI0 : 0 ≤ I := setIntegral_nonneg isOpen_eball.measurableSet fun x _ ↦
    mul_nonneg (by split_ifs <;> norm_num) (norm_nonneg _)
  have havg : ⨍ x in B, ‖rgrad (E := 𝔼 n) φ x‖ ∂μ ≤ V⁻¹ * (stBound * I) := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hgφ (inv_nonneg.2 hV0)
  have havg0 : 0 ≤ ⨍ x in B, ‖rgrad (E := 𝔼 n) φ x‖ ∂μ := average_nonneg fun _ ↦ norm_nonneg _
  have hpow : (⨍ x in B, ‖rgrad (E := 𝔼 n) φ x‖ ∂μ) ^ q ≤
      (V⁻¹) ^ q * (stBound ^ q * I ^ q) := by
    rw [← Real.mul_rpow hst hI0, ← Real.mul_rpow (inv_nonneg.2 hV0) (by positivity)]
    exact Real.rpow_le_rpow havg0 havg hq0.le
  have hW0 : 0 ≤ weakSobConst n (k * R ^ 2) := by
    unfold weakSobConst
    have := massConst_nonneg' n (k * R ^ 2)
    have := massConst'_nonneg n (k * R ^ 2)
    have := poincareConst_pos n (k * R ^ 2)
    positivity
  have h4 : (4 : ℝ) ^ q * (t / 4) ^ q = t ^ q := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; ring
  have h5 : (t / 4) ^ q * μ.real ({x | 2 * t ≤ f x} ∩ B) ≤
      weakSobConst n (k * R ^ 2) * R ^ q * V * ((V⁻¹) ^ q * (stBound ^ q * I ^ q)) := by
    refine le_trans (mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg (by positivity) _)) ?_
    refine h149.trans ?_
    have h6 : 0 ≤ weakSobConst n (k * R ^ 2) * R ^ q * V := by positivity
    exact mul_le_mul_of_nonneg_left hpow h6 |>.trans (le_of_eq (by ring))
  calc t ^ q * μ.real ({x | 2 * t ≤ f x} ∩ B)
      = 4 ^ q * ((t / 4) ^ q * μ.real ({x | 2 * t ≤ f x} ∩ B)) := by rw [← h4]; ring
    _ ≤ 4 ^ q * (weakSobConst n (k * R ^ 2) * R ^ q * V * ((V⁻¹) ^ q * (stBound ^ q * I ^ q))) :=
        mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg (by norm_num) _)
    _ = _ := by ring

/-- **Layer-cake bound**: for `s₀ ≥ 2 ⨍_{B_{R/8}} |f|`,
`∫_B (f⁺)^q ≤ (2 s₀)^q |B| + 8^q E (∫_B |∇f|)^q`. -/
theorem integral_max_rpow_le (hn : 2 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ f) (p : M) {R : ℝ} (hR : 0 < R)
    {s₀ : ℝ} (hs₀ : 0 < s₀) (hs : 2 * ⨍ y in eball p (ENNReal.ofReal (R / 8)), |f y| ∂μ ≤ s₀) :
    ∫ x in eball p (ENNReal.ofReal R), (max (f x) 0) ^ hedbergExp n ∂μ ≤
      (2 * s₀) ^ hedbergExp n * μ.real (eball p (ENNReal.ofReal R)) +
        8 ^ hedbergExp n * (4 ^ hedbergExp n * (weakSobConst n (k * R ^ 2) * R ^ hedbergExp n *
          (μ.real (eball p (ENNReal.ofReal R)) *
            ((μ.real (eball p (ENNReal.ofReal R)))⁻¹) ^ hedbergExp n) *
          stBound ^ hedbergExp n)) *
        (∫ x in eball p (ENNReal.ofReal R), ‖rgrad (E := 𝔼 n) f x‖ ∂μ) ^ hedbergExp n := by
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set q := hedbergExp n with hqd
  have hq1 : 1 ≤ q := one_le_hedbergExp hn
  set B := eball p (ENNReal.ofReal R) with hB
  have hcpt : IsCompact (closedEBall p (ENNReal.ofReal R)) :=
    isCompact_closedEBall_of_complete n p ENNReal.ofReal_ne_top
  have hfin : μ B ≠ ⊤ := ((measure_mono eball_subset_closedEBall).trans_lt hcpt.measure_lt_top).ne
  have : IsFiniteMeasure (μ.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hfin⟩
  have hgc := continuous_norm_rgrad hf
  have hgi : IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) f x‖) B μ :=
    (hgc.continuousOn.integrableOn_compact hcpt).mono_set eball_subset_closedEBall
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (C / s₀) (one_lt_two : (1 : ℝ) < 2)
  have hyN : ∀ᵐ x ∂(μ.restrict B), f x ≤ s₀ * 2 ^ N := by
    refine (ae_restrict_iff' isOpen_eball.measurableSet).2 (Filter.Eventually.of_forall
      fun x hx ↦ ?_)
    have h1 := hC x (eball_subset_closedEBall hx)
    rw [Real.norm_eq_abs] at h1
    have h2 : C < s₀ * 2 ^ N := by rwa [div_lt_iff₀ hs₀, mul_comm] at hN
    linarith [le_abs_self (f x)]
  have hlev : ∀ j : ℕ, (s₀ * 2 ^ j) ^ q * (μ.restrict B).real {x | s₀ * 2 ^ (j + 1) ≤ f x} ≤
      (4 ^ q * (weakSobConst n (k * R ^ 2) * R ^ q * (μ.real B * ((μ.real B)⁻¹) ^ q) *
          stBound ^ q)) *
        (∫ x, (if s₀ * 2 ^ j ≤ f x ∧ f x ≤ s₀ * 2 ^ (j + 1) then (1 : ℝ) else 0) *
          ‖rgrad (E := 𝔼 n) f x‖ ∂(μ.restrict B)) ^ q := by
    intro j
    have ht : 0 < s₀ * 2 ^ j := by positivity
    have h1 : s₀ ≤ s₀ * 2 ^ j := le_mul_of_one_le_right hs₀.le (one_le_pow₀ (by norm_num))
    have h := level_estimate hn hk hRic hμ hf p hR ht (by linarith)
    have e2 : 2 * (s₀ * 2 ^ j) = s₀ * 2 ^ (j + 1) := by ring
    simp only [e2] at h
    rwa [measureReal_restrict_apply (measurableSet_le measurable_const hf.continuous.measurable)]
  have hE : 0 ≤ 4 ^ q * (weakSobConst n (k * R ^ 2) * R ^ q * (μ.real B * ((μ.real B)⁻¹) ^ q) *
          stBound ^ q) := by
    have hW0 : 0 ≤ weakSobConst n (k * R ^ 2) := by
      unfold weakSobConst
      have := massConst_nonneg' n (k * R ^ 2)
      have := massConst'_nonneg n (k * R ^ 2)
      have := poincareConst_pos n (k * R ^ 2)
      positivity
    have := stBound_nonneg
    have : 0 ≤ μ.real B := measureReal_nonneg
    positivity
  have h := integral_max_rpow_le_layer (ν := μ.restrict B) hq1 hs₀ hf.continuous.measurable
    hgc.measurable (fun x ↦ norm_nonneg _) hgi hyN hE hlev
  rwa [measureReal_restrict_apply_univ] at h

end RicciGeometry
