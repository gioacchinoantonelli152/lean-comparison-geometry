module

public import RicciGeometry.Comparison.LaplacianComparisonPointwise
public import IntermediateCurvature.Geometry.GeodesicReverse
public import IntermediateCurvature.Geometry.ExpLocalInverse

/-!
# Continuity of the cut time

For `p : M` the cut time `cutTime p v = sup {t ≥ 0 | t • v ∈ seg(p)} ∈ [0, ∞]` of a tangent vector
(`IntermediateCurvature.cutTime`) depends continuously on `v`, as a map into `ℝ≥0∞` with the order
topology.

* `smul_mem_segDom_iff_ofReal_le_cutTime`: `R • v ∈ seg(p) ↔ R ≤ c(v)` for `R ≥ 0`;
* `cutTime_upperSemicontinuous`: upper semicontinuity (closedness of `seg(p)`);
* `isOpen_segInt`: the radial interior `seg°(p)` is open (the classical argument by contradiction:
  a sequence of cut points `exp_p(s_j v_j)` is minimized by `u_j ∈ seg(p)`, `u_j → u* ∈ seg(p)`,
  and `u* = t* v ∈ seg°(p)` where `exp_p` is locally injective);
* `cutTime_lowerSemicontinuous`: lower semicontinuity (from `isOpen_segInt`);
* `continuous_cutTime`, `continuousOn_cutTime`: the cut time is continuous (in particular on
  `{v ≠ 0}`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]

/-- For `R ≥ 0`, the vector `R • v` lies in the segment domain iff `R ≤ c(v)`. -/
theorem smul_mem_segDom_iff_ofReal_le_cutTime [CompleteSpace M] (p : M) (v : 𝔼 (m + 1)) {R : ℝ}
    (hR : 0 ≤ R) :
    (R • v : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) p ↔ ENNReal.ofReal R ≤ cutTime p v := by
  constructor
  · intro h
    exact le_iSup₂ (f := fun (t : ℝ) (_ : 0 ≤ t ∧ (t • v : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) p) ↦
      ENNReal.ofReal t) R ⟨hR, h⟩
  · intro h
    by_contra hn
    have hRpos : 0 < R := by
      refine lt_of_le_of_ne hR fun h0 ↦ hn ?_
      rw [← h0, zero_smul]
      exact zero_mem_segDom p
    have hopen : IsOpen {t : ℝ | (t • v : 𝔼 (m + 1)) ∉ segDom (𝔼 (m + 1)) p} :=
      (isClosed_segDom p).isOpen_compl.preimage (continuous_id.smul continuous_const)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen R hn
    have hle : cutTime p v ≤ ENNReal.ofReal (R - ε) := by
      refine iSup₂_le fun t ⟨ht0, ht⟩ ↦ ENNReal.ofReal_le_ofReal ?_
      by_contra hlt
      push Not at hlt
      by_cases hRt : R ≤ t
      · have htpos : 0 < t := hRpos.trans_le hRt
        have := smul_mem_segDom ht (t := R / t)
          ⟨div_nonneg hR ht0, (div_le_one htpos).mpr hRt⟩
        rw [smul_smul, div_mul_cancel₀ _ htpos.ne'] at this
        exact hn this
      · exact hball (show t ∈ Metric.ball R ε by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith) ht
    have h2 : ENNReal.ofReal R ≤ ENNReal.ofReal (R - ε) := h.trans hle
    by_cases hRε : 0 ≤ R - ε
    · have h3 := (ENNReal.ofReal_le_ofReal_iff hRε).mp h2
      linarith [h3]
    · rw [ENNReal.ofReal_of_nonpos (not_le.mp hRε).le] at h2
      have := ENNReal.ofReal_eq_zero.mp (le_antisymm h2 zero_le)
      linarith

/-- **Upper semicontinuity of the cut time** (closedness of the segment domain). -/
theorem cutTime_upperSemicontinuous [CompleteSpace M] (p : M) :
    UpperSemicontinuous (cutTime (E := 𝔼 (m + 1)) p) := by
  intro v y hy
  obtain ⟨R, hR0, hcR, hRy⟩ := ENNReal.lt_iff_exists_real_btwn.mp hy
  have hnot : (R • v : 𝔼 (m + 1)) ∉ segDom (𝔼 (m + 1)) p := fun h ↦
    absurd ((smul_mem_segDom_iff_ofReal_le_cutTime p v hR0).mp h) (not_le.mpr hcR)
  have hopen : IsOpen {w : 𝔼 (m + 1) | (R • w : 𝔼 (m + 1)) ∉ segDom (𝔼 (m + 1)) p} :=
    (isClosed_segDom p).isOpen_compl.preimage (continuous_const_smul R)
  filter_upwards [hopen.mem_nhds hnot] with w hw
  exact lt_of_lt_of_le (lt_of_not_ge fun h ↦
    hw ((smul_mem_segDom_iff_ofReal_le_cutTime p w hR0).mpr h)) hRy.le

/-- **The radial interior of the segment domain is open.** -/
theorem isOpen_segInt [CompleteSpace M] [ConnectedSpace M] (p : M) :
    IsOpen (segInt (𝔼 (m + 1)) p) := by
  rw [← isClosed_compl_iff]
  refine isClosed_of_closure_subset fun w hw ↦ ?_
  by_contra hwin
  have hwseg : w ∈ segInt (𝔼 (m + 1)) p := not_not.mp hwin
  obtain ⟨x, hx, hxw⟩ := mem_closure_iff_seq_limit.mp hw
  have hxn : ∀ n, x n ∉ segInt (𝔼 (m + 1)) p := hx
  -- cut times of the sequence
  have hcle : ∀ n, cutTime p (x n) ≤ ENNReal.ofReal 1 := by
    intro n
    by_contra hlt
    refine hxn n ?_
    have := (smul_mem_segInt_iff (p := p) (θ := x n) one_pos).mpr (not_le.mp hlt)
    rwa [one_smul] at this
  set c : ℕ → ℝ := fun n ↦ (cutTime p (x n)).toReal with hc
  have hcfin : ∀ n, cutTime p (x n) = ENNReal.ofReal (c n) := fun n ↦
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hcle n))).symm
  have hc0 : ∀ n, 0 ≤ c n := fun n ↦ ENNReal.toReal_nonneg
  have hc1 : ∀ n, c n ≤ 1 := fun n ↦ by
    have := hcle n
    rw [hcfin n, ENNReal.ofReal_le_ofReal_iff zero_le_one] at this
    exact this
  set s : ℕ → ℝ := fun n ↦ c n + 1 / ((n : ℝ) + 1) with hs
  have hs0 : ∀ n, 0 ≤ s n := fun n ↦ by positivity [hc0 n]
  have hsc : ∀ n, c n < s n := fun n ↦ by simp only [hs]; have : (0:ℝ) < 1 / ((n:ℝ)+1) := by positivity
                                          linarith
  have hs2 : ∀ n, s n ≤ 2 := fun n ↦ by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    simp only [hs]; linarith [hc1 n]
  have hsnot : ∀ n, (s n • x n : 𝔼 (m + 1)) ∉ segDom (𝔼 (m + 1)) p := fun n h ↦ by
    have := (smul_mem_segDom_iff_ofReal_le_cutTime p (x n) (hs0 n)).mp h
    rw [hcfin n, ENNReal.ofReal_le_ofReal_iff (hc0 n)] at this
    linarith [hsc n]
  -- minimizing preimages
  have hex : ∀ n, ∃ v ∈ segDom (𝔼 (m + 1)) p,
      expMap (E := 𝔼 (m + 1)) p v = expMap (E := 𝔼 (m + 1)) p (s n • x n : 𝔼 (m + 1)) :=
    fun n ↦ exists_mem_segDom_expMap_eq p _
  choose U hUseg hUexp using hex
  -- bounds
  have hnx : Tendsto (fun n ↦ @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (x n)) atTop
      (𝓝 (@norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ w)) :=
    ((continuous_tnorm p).tendsto w).comp hxw
  obtain ⟨B, hB⟩ := hnx.bddAbove_range
  have hB' : ∀ n, @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (x n) ≤ B :=
    fun n ↦ hB ⟨n, rfl⟩
  have hB0 : 0 ≤ B := (tnorm_nonneg p _).trans (hB' 0)
  have hU : ∀ n, @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (U n) ≤ 2 * B := by
    intro n
    have h1 : edist p (expMap (E := 𝔼 (m + 1)) p (U n)) =
        ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (U n)) := hUseg n
    have h2 := edist_expMap_le (E := 𝔼 (m + 1)) p (s n • x n : 𝔼 (m + 1))
    rw [← hUexp n, h1, ENNReal.ofReal_le_ofReal_iff (tnorm_nonneg p _), tnorm_smul,
      abs_of_nonneg (hs0 n)] at h2
    calc _ ≤ s n * @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (x n) := h2
      _ ≤ 2 * B := mul_le_mul (hs2 n) (hB' n) (tnorm_nonneg p _) (by norm_num)
  -- compactness
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) :=
    inferInstanceAs (FiniteDimensional ℝ (𝔼 (m + 1)))
  obtain ⟨ts, hts01, φ₁, hφ₁, hc_lim⟩ := isCompact_Icc.tendsto_subseq
    (x := c) (s := Icc (0 : ℝ) 1) fun n ↦ ⟨hc0 n, hc1 n⟩
  have hfc : FirstCountableTopology (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) := by infer_instance
  obtain ⟨us', -, φ₂, hφ₂, hu_lim'⟩ :=
    @IsCompact.tendsto_subseq (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ hfc
      (@Metric.closedBall (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ 0 (2 * B))
      (fun k ↦ (U (φ₁ k) : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p))
      (isCompact_closedBall (α := TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) 0 (2 * B)) fun k ↦
    (@mem_closedBall_zero_iff (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ _ _).mpr (hU (φ₁ k))
  obtain ⟨us, hus_def⟩ : ∃ us : 𝔼 (m + 1), us = us' := ⟨us', rfl⟩
  have hu_lim : Tendsto (fun k ↦ U (φ₁ (φ₂ k))) atTop (𝓝 us) := hus_def ▸ hu_lim'
  set φ : ℕ → ℕ := φ₁ ∘ φ₂ with hφdef
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  have hts : Tendsto (fun k ↦ c (φ k)) atTop (𝓝 ts) := hc_lim.comp hφ₂.tendsto_atTop
  have hus : Tendsto (fun k ↦ U (φ k)) atTop (𝓝 us) := hu_lim
  have hxφ : Tendsto (fun k ↦ x (φ k)) atTop (𝓝 w) := hxw.comp hφ.tendsto_atTop
  have hinv : Tendsto (fun k ↦ 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact h1.comp hφ.tendsto_atTop
  have hsφ : Tendsto (fun k ↦ s (φ k)) atTop (𝓝 ts) := by
    have := hts.add hinv
    rwa [add_zero] at this
  have hsx : Tendsto (fun k ↦ (s (φ k) • x (φ k) : 𝔼 (m + 1))) atTop (𝓝 (ts • w)) :=
    hsφ.smul hxφ
  have hexp_cont := continuous_expMap_fiber (E := 𝔼 (m + 1)) p
  have h1 : Tendsto (fun k ↦ expMap (E := 𝔼 (m + 1)) p (U (φ k))) atTop
      (𝓝 (expMap (E := 𝔼 (m + 1)) p us)) := (hexp_cont.tendsto us).comp hus
  have h2 : Tendsto (fun k ↦ expMap (E := 𝔼 (m + 1)) p (U (φ k))) atTop
      (𝓝 (expMap (E := 𝔼 (m + 1)) p (ts • w : 𝔼 (m + 1)))) := by
    have := (hexp_cont.tendsto (ts • w : 𝔼 (m + 1))).comp hsx
    refine this.congr fun k ↦ ?_
    simp only [Function.comp, hUexp (φ k)]
  have hexpeq : expMap (E := 𝔼 (m + 1)) p us = expMap (E := 𝔼 (m + 1)) p (ts • w : 𝔼 (m + 1)) :=
    tendsto_nhds_unique h1 h2
  have husseg : us ∈ segDom (𝔼 (m + 1)) p :=
    (isClosed_segDom p).mem_of_tendsto hus (Eventually.of_forall fun k ↦ hUseg (φ k))
  have htsw : (ts • w : 𝔼 (m + 1)) ∈ segInt (𝔼 (m + 1)) p := smul_mem_segInt hwseg hts01
  have hus_eq : us = ts • w := eq_of_mem_segInt_of_mem_segDom htsw husseg hexpeq
  -- injectivity of the differential
  have hinj : Injective (dExp p (ts • w : 𝔼 (m + 1))) := by
    by_cases h0 : (ts • w : 𝔼 (m + 1)) = 0
    · rw [h0]
      have := mfderiv_expMap_zero (E := 𝔼 (m + 1)) p
      rw [show dExp p (0 : 𝔼 (m + 1)) = _ from this]
      exact fun _ _ h ↦ h
    · have hw0 : w ≠ 0 := fun h ↦ h0 (by rw [h, smul_zero])
      have hts0 : ts ≠ 0 := fun h ↦ h0 (by rw [h, zero_smul])
      have htspos : 0 < ts := lt_of_le_of_ne hts01.1 (Ne.symm hts0)
      obtain ⟨σ, hσ, hσseg⟩ := htsw
      set N := @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ w with hN
      have hNpos : 0 < N := lt_of_le_of_ne (tnorm_nonneg p w) (Ne.symm ((tnorm_eq_zero p).not.mpr hw0))
      have hθ : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (N⁻¹ • w : 𝔼 (m + 1)) = 1 := by
        rw [tnorm_smul, abs_of_pos (inv_pos.mpr hNpos), ← hN, inv_mul_cancel₀ hNpos.ne']
      have hTθ : ((σ * ts * N) • (N⁻¹ • w : 𝔼 (m + 1)) : 𝔼 (m + 1)) =
          σ • (ts • w : 𝔼 (m + 1)) := by
        rw [smul_smul, smul_smul]
        congr 1
        field_simp
      have htθ : ((ts * N) • (N⁻¹ • w : 𝔼 (m + 1)) : 𝔼 (m + 1)) = ts • w := by
        rw [smul_smul]
        congr 1
        field_simp
      have := injective_dExp_of_segDom (E := 𝔼 (m + 1)) (m := m)
        (finrank_euclideanSpace_fin) hθ (T := σ * ts * N) (hTθ ▸ hσseg) (t := ts * N)
        ⟨by positivity, by nlinarith [mul_pos htspos hNpos]⟩
      rwa [htθ] at this
  -- local inverse
  obtain ⟨V, -, -, -, hV⟩ := exists_expMap_localInverse hinj
  have hus' : Tendsto (fun k ↦ U (φ k)) atTop (𝓝 (ts • w : 𝔼 (m + 1))) := hus_eq ▸ hus
  obtain ⟨k, hk1, hk2⟩ := ((hus'.eventually hV).and (hsx.eventually hV)).exists
  have heq : U (φ k) = s (φ k) • x (φ k) := by
    rw [← hk1, ← hk2, hUexp (φ k)]
  exact hsnot (φ k) (heq ▸ hUseg (φ k))

/-- **Lower semicontinuity of the cut time** (from the openness of `seg°(p)`). -/
theorem cutTime_lowerSemicontinuous [CompleteSpace M] [ConnectedSpace M] (p : M) :
    LowerSemicontinuous (cutTime (E := 𝔼 (m + 1)) p) := by
  intro v y hy
  obtain ⟨R, hR0, hyR, hRc⟩ := ENNReal.lt_iff_exists_real_btwn.mp hy
  have hRpos : 0 < R := by
    by_contra h
    have : R = 0 := le_antisymm (not_lt.mp h) hR0
    rw [this, ENNReal.ofReal_zero] at hyR
    exact not_lt_zero hyR
  have hmem : (R • v : 𝔼 (m + 1)) ∈ segInt (𝔼 (m + 1)) p :=
    (smul_mem_segInt_iff hRpos).mpr hRc
  have hopen : IsOpen {w : 𝔼 (m + 1) | (R • w : 𝔼 (m + 1)) ∈ segInt (𝔼 (m + 1)) p} :=
    (isOpen_segInt p).preimage (continuous_const_smul R)
  filter_upwards [hopen.mem_nhds hmem] with w hw
  exact hyR.trans ((smul_mem_segInt_iff hRpos).mp hw)

/-- **The cut time is continuous** (as a map into `ℝ≥0∞`). -/
theorem continuous_cutTime [CompleteSpace M] [ConnectedSpace M] (p : M) :
    Continuous (cutTime (E := 𝔼 (m + 1)) p) :=
  continuous_iff_lower_upperSemicontinuous.mpr
    ⟨cutTime_lowerSemicontinuous p, cutTime_upperSemicontinuous p⟩

/-- **Continuity of the cut time on nonzero tangent vectors.** -/
theorem continuousOn_cutTime [CompleteSpace M] [ConnectedSpace M] (p : M) :
    ContinuousOn (cutTime (E := 𝔼 (m + 1)) p) {v | v ≠ 0} :=
  (continuous_cutTime p).continuousOn

end RicciGeometry
