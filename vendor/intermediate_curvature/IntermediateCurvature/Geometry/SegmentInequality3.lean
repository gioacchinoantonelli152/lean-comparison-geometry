module

public import IntermediateCurvature.Geometry.SegmentInequality2
public import IntermediateCurvature.Geometry.BishopGromov2

/-!
# Segment inequality, part 3: the upper-half estimate at a fixed point (P8)

Setting (BG5): `M` modelled on `𝔼 (m + 1)`, `m > 0`, complete, connected, distance = Riemannian
distance, `μ` the Riemannian volume, `Ric ≥ m κ` (`RicciGE (m + 1) M (m * κ)`), `κ ≤ 0`.

* `sn_le_two_cosh_mul_sn`, `polarDensity_le_mul`: `J(t) ≤ (2 cosh √(-κ R²))^m J(s)` for
  `0 < s ≤ t ≤ 2 s`, `t < min(c(θ), R)` (from `polarDensity_comparison`);
* `lintegral_upper_half_le`: the one-dimensional Tonelli estimate
  `∫_0^c (∫_{t/2}^t F) J(t) dt ≤ Λ R ∫_0^c F J` (`c ≤ R`);
* `isUnitSegment_expMap`: the radial geodesic of `v ∈ segDom` is a unit segment;
* **`lintegral_segPartInf_upper_le`**: for `x, A ⊆ B(p, r)`,
  `∫_A F_{[½,1]}(x, ·) dμ ≤ (2 cosh √(-4κr²))^m · 2r · ∫_{B(p, 2r)} f dμ`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### One-dimensional lemmas -/

/-- `sn κ t ≤ 2 cosh √Λ · sn κ s` for `0 < s`, `0 ≤ t ≤ 2 s`, `-κ t² ≤ Λ`, `κ ≤ 0`. -/
lemma sn_le_two_cosh_mul_sn {κ s t Λ : ℝ} (hκ : κ ≤ 0) (hs : 0 < s) (ht : 0 ≤ t)
    (hst : t ≤ 2 * s) (hΛ : -κ * t ^ 2 ≤ Λ) :
    sn κ t ≤ 2 * Real.cosh √Λ * sn κ s := by
  have hc : 0 < Real.cosh √Λ := Real.cosh_pos _
  calc sn κ t ≤ Real.cosh √Λ * t := sn_le_cosh_mul hκ ht hΛ
    _ ≤ Real.cosh √Λ * (2 * s) := mul_le_mul_of_nonneg_left hst hc.le
    _ = 2 * Real.cosh √Λ * s := by ring
    _ ≤ 2 * Real.cosh √Λ * sn κ s :=
      mul_le_mul_of_nonneg_left (self_le_sn hκ hs.le) (by positivity)

/-- **Ratio bound for a comparison density.** If `J / sn_κ^m` is antitone on `(0, c)`, `sn_κ > 0`
there, `J ≥ 0`, then `J t ≤ (2 cosh √Λ)^m J s` for `s ≤ t ≤ 2 s` in `(0, c)`, `-κ t² ≤ Λ`. -/
lemma le_mul_of_antitoneOn_div_sn {m : ℕ} {κ c Λ : ℝ} (hκ : κ ≤ 0) {J : ℝ → ℝ}
    (hsn : ∀ t ∈ Ioo 0 c, 0 < sn κ t) (hanti : AntitoneOn (fun t ↦ J t / sn κ t ^ m) (Ioo 0 c))
    (hJ0 : ∀ t ∈ Ioo 0 c, 0 ≤ J t) {s t : ℝ} (hs : s ∈ Ioo 0 c) (ht : t ∈ Ioo 0 c)
    (hst : s ≤ t) (hts : t ≤ 2 * s) (hΛ : -κ * t ^ 2 ≤ Λ) :
    J t ≤ (2 * Real.cosh √Λ) ^ m * J s := by
  have hss := hsn s hs
  have hst' := hsn t ht
  have h1 : J t / sn κ t ^ m ≤ J s / sn κ s ^ m := hanti hs ht hst
  have h2 : sn κ t ^ m ≤ (2 * Real.cosh √Λ) ^ m * sn κ s ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hst'.le (sn_le_two_cosh_mul_sn hκ hs.1 ht.1.le hts hΛ) m
  have hpt : 0 < sn κ t ^ m := pow_pos hst' m
  have hps : 0 < sn κ s ^ m := pow_pos hss m
  have h3 := (div_le_div_iff₀ hpt hps).mp h1
  have h4 : J t * sn κ s ^ m ≤ ((2 * Real.cosh √Λ) ^ m * J s) * sn κ s ^ m :=
    calc J t * sn κ s ^ m ≤ J s * sn κ t ^ m := h3
      _ ≤ J s * ((2 * Real.cosh √Λ) ^ m * sn κ s ^ m) := mul_le_mul_of_nonneg_left h2 (hJ0 s hs)
      _ = ((2 * Real.cosh √Λ) ^ m * J s) * sn κ s ^ m := by ring
  exact le_of_mul_le_mul_right h4 hps

/-- **One-dimensional Tonelli estimate**: if `J t ≤ Λ J s` for `s ≤ t ≤ 2 s` in `(0, c)` and
`c ≤ R`, then `∫_0^c (∫_{t/2}^t F) J(t) dt ≤ Λ R ∫_0^c F J`. -/
lemma lintegral_upper_half_le {c R Λ : ℝ} (hcR : c ≤ R) (hΛ : 0 ≤ Λ) {F : ℝ → ℝ≥0∞}
    (hF : Measurable F) {J : ℝ → ℝ} (hJm : Measurable J)
    (hJ : ∀ s ∈ Ioo 0 c, ∀ t ∈ Ioo 0 c, s ≤ t → t ≤ 2 * s → J t ≤ Λ * J s) :
    ∫⁻ t in Ioo 0 c, (∫⁻ s in Ioo (t / 2) t, F s) * ENNReal.ofReal (J t) ≤
      ENNReal.ofReal (Λ * R) * ∫⁻ s in Ioo 0 c, F s * ENNReal.ofReal (J s) := by
  set G : ℝ → ℝ≥0∞ := fun s ↦ F s * ENNReal.ofReal (J s) with hG
  have hGm : Measurable G := hF.mul hJm.ennreal_ofReal
  -- Step 1: comparison of the densities
  have step1 : ∫⁻ t in Ioo 0 c, (∫⁻ s in Ioo (t / 2) t, F s) * ENNReal.ofReal (J t) ≤
      ENNReal.ofReal Λ * ∫⁻ t in Ioo 0 c, ∫⁻ s in Ioo (t / 2) t, G s := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
    have hs0 : s ∈ Ioo 0 c := ⟨by linarith [ht.1, hs.1], hs.2.trans ht.2⟩
    have hle : ENNReal.ofReal (J t) ≤ ENNReal.ofReal Λ * ENNReal.ofReal (J s) := by
      rw [← ENNReal.ofReal_mul hΛ]
      exact ENNReal.ofReal_le_ofReal (hJ s hs0 t ht hs.2.le (by linarith [hs.1]))
    calc F s * ENNReal.ofReal (J t) ≤ F s * (ENNReal.ofReal Λ * ENNReal.ofReal (J s)) := by
          gcongr
      _ = ENNReal.ofReal Λ * G s := by simp only [hG]; ring
  -- Step 2: Tonelli
  set P : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ q.1 < c ∧ q.1 / 2 < q.2 ∧ q.2 < q.1} with hP
  have hPm : MeasurableSet P := by
    refine (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_const).inter
        ((measurableSet_lt (measurable_fst.div_const 2) measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst)))
  have hΦm : Measurable (P.indicator fun q : ℝ × ℝ ↦ G q.2) := (hGm.comp measurable_snd).indicator hPm
  have step2 : ∫⁻ t in Ioo 0 c, ∫⁻ s in Ioo (t / 2) t, G s =
      ∫⁻ t, ∫⁻ s, P.indicator (fun q : ℝ × ℝ ↦ G q.2) (t, s) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Ioo 0 c
    · rw [indicator_of_mem ht]
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs : s ∈ Ioo (t / 2) t
      · rw [indicator_of_mem hs, indicator_of_mem (show (t, s) ∈ P from ⟨ht.1, ht.2, hs.1, hs.2⟩)]
      · rw [indicator_of_notMem hs,
          indicator_of_notMem (fun hh : (t, s) ∈ P ↦ hs ⟨hh.2.2.1, hh.2.2.2⟩)]
    · rw [indicator_of_notMem ht]
      have h0 : ∀ s, P.indicator (fun q : ℝ × ℝ ↦ G q.2) (t, s) = 0 := fun s ↦
        indicator_of_notMem (fun hh : (t, s) ∈ P ↦ ht ⟨hh.1, hh.2.1⟩) _
      simp only [h0, lintegral_zero]
  have step3 : ∫⁻ t, ∫⁻ s, P.indicator (fun q : ℝ × ℝ ↦ G q.2) (t, s) ≤
      ENNReal.ofReal R * ∫⁻ s in Ioo 0 c, G s := by
    rw [lintegral_lintegral_swap (f := fun t s ↦ P.indicator (fun q : ℝ × ℝ ↦ G q.2) (t, s))
        hΦm.aemeasurable, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun s ↦ ?_
    calc ∫⁻ t, P.indicator (fun q : ℝ × ℝ ↦ G q.2) (t, s)
        ≤ ∫⁻ t, (Ioo 0 c).indicator G s * (Ioo s (2 * s)).indicator 1 t := by
          refine lintegral_mono fun t ↦ ?_
          by_cases h : (t, s) ∈ P
          · have hs : s ∈ Ioo 0 c := ⟨by linarith [h.1, h.2.2.1], h.2.2.2.trans h.2.1⟩
            have ht : t ∈ Ioo s (2 * s) := ⟨h.2.2.2, by linarith [h.2.2.1]⟩
            rw [indicator_of_mem h, indicator_of_mem hs, indicator_of_mem ht, Pi.one_apply,
              mul_one]
          · rw [indicator_of_notMem h]
            exact bot_le
      _ = (Ioo 0 c).indicator G s * ENNReal.ofReal s := by
          rw [lintegral_const_mul _ (measurable_one.indicator measurableSet_Ioo),
            lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo,
            show 2 * s - s = s by ring]
      _ ≤ ENNReal.ofReal R * (Ioo 0 c).indicator G s := by
          by_cases hs : s ∈ Ioo 0 c
          · rw [indicator_of_mem hs, mul_comm]
            gcongr
            exact hs.2.le.trans hcR
          · rw [indicator_of_notMem hs]
            simp
  calc ∫⁻ t in Ioo 0 c, (∫⁻ s in Ioo (t / 2) t, F s) * ENNReal.ofReal (J t)
      ≤ ENNReal.ofReal Λ * ∫⁻ t in Ioo 0 c, ∫⁻ s in Ioo (t / 2) t, G s := step1
    _ = ENNReal.ofReal Λ * ∫⁻ t, ∫⁻ s, P.indicator (fun q : ℝ × ℝ ↦ G q.2) (t, s) := by
      rw [step2]
    _ ≤ ENNReal.ofReal Λ * (ENNReal.ofReal R * ∫⁻ s in Ioo 0 c, G s) := by gcongr
    _ = ENNReal.ofReal (Λ * R) * ∫⁻ s in Ioo 0 c, F s * ENNReal.ofReal (J s) := by
      rw [ENNReal.ofReal_mul hΛ, mul_assoc]

/-! ### Radial segments -/

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] {p : M}

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] in
theorem toReal_edist_expMap_of_mem_segDom {v : E} (hv : v ∈ segDom E p) :
    (edist p (expMap (E := E) p v)).toReal = @norm (TangentSpace 𝓘(ℝ, E) p) _ v := by
  rw [show edist p (expMap (E := E) p v) = _ from hv, ENNReal.toReal_ofReal (tnorm_nonneg p v)]

/-- **The radial geodesic of `v ∈ segDom` is a unit segment** from `p` to `exp_p v`. -/
theorem isUnitSegment_expMap [CompleteSpace M] {v : E} (hv : v ∈ segDom E p) :
    IsUnitSegment p (expMap (E := E) p v)
      (fun t ↦ expMap (E := E) p (t • ((@norm (TangentSpace 𝓘(ℝ, E) p) _ v)⁻¹ • v) : E)) := by
  have hDt := toReal_edist_expMap_of_mem_segDom hv
  by_cases hv0 : v = 0
  · subst hv0
    have hc : ∀ t : ℝ, expMap (E := E) p
        (t • ((@norm (TangentSpace 𝓘(ℝ, E) p) _ (0 : E))⁻¹ • (0 : E)) : E) = p := fun t ↦ by
      rw [smul_zero, smul_zero]; exact expMap_zero p
    have hy : expMap (E := E) p (0 : E) = p := expMap_zero p
    refine ⟨hc 0, ?_, ?_⟩
    · simp only [hc, hy]
    · intro s hs t ht
      rw [hy, edist_self, ENNReal.toReal_zero] at hs ht
      rw [le_antisymm hs.2 hs.1, le_antisymm ht.2 ht.1, sub_self, abs_zero, ENNReal.ofReal_zero]
      exact edist_self _
  set D := @norm (TangentSpace 𝓘(ℝ, E) p) _ v with hDdef
  have hD : 0 < D := lt_of_le_of_ne (tnorm_nonneg p v) (Ne.symm ((tnorm_eq_zero p).not.mpr hv0))
  set θ : E := D⁻¹ • v with hθ
  have hu : @norm (TangentSpace 𝓘(ℝ, E) p) _ θ = 1 := by
    rw [hθ, tnorm_smul, abs_of_pos (inv_pos.mpr hD), ← hDdef, inv_mul_cancel₀ hD.ne']
  have hvθ : (D • θ : E) = v := by rw [hθ, smul_smul, mul_inv_cancel₀ hD.ne', one_smul]
  have hT : (D • θ : E) ∈ segDom E p := by rw [hvθ]; exact hv
  refine ⟨expMap_zero_smul p θ, ?_, ?_⟩
  · simp only [hDt]
    rw [hvθ]
  · intro s hs t ht
    rw [hDt] at hs ht
    exact edist_expMap_smul_of_mem_segDom hu hT hs ht

end Generic

/-! ### The upper-half estimate -/

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]

/-- **The upper half of the segment inequality at a fixed point.** For `x ∈ B(p, r)` and
measurable `A ⊆ B(p, r)`:
`∫_A F_{[½,1]}(x, y) dμ(y) ≤ (2 cosh √(-κ (2r)²))^m · 2r · ∫_{B(p, 2r)} f dμ`. -/
theorem lintegral_segPartInf_upper_le [CompleteSpace M] [ConnectedSpace M] (hm : 0 < m)
    {μ : Measure M} (hμ : IsRiemannianVolume (m + 1) M μ) {κ : ℝ} (hκ : κ ≤ 0)
    (hRic : RicciGE (m + 1) M (m * κ)) {f : M → ℝ≥0∞} (hf : Measurable f) {x p : M}
    (hU : Measurable fun y ↦ segPartInf f (1 / 2) 1 x y) {r : ℝ} (hr : 0 < r)
    (hx : x ∈ Metric.eball p (ENNReal.ofReal r)) {A : Set M} (hA : MeasurableSet A)
    (hAp : A ⊆ Metric.eball p (ENNReal.ofReal r)) :
    ∫⁻ y in A, segPartInf f (1 / 2) 1 x y ∂μ ≤
      ENNReal.ofReal ((2 * Real.cosh √(-κ * (2 * r) ^ 2)) ^ m * (2 * r)) *
        ∫⁻ y in Metric.eball p (ENNReal.ofReal (2 * r)), f y ∂μ := by
  set R := 2 * r with hR
  have hR0 : 0 ≤ R := by positivity
  set Λ := (2 * Real.cosh √(-κ * R ^ 2)) ^ m with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  set B := Metric.eball p (ENNReal.ofReal R) with hB
  set φ : M → ℝ≥0∞ := B.indicator f with hφ
  have hφm : Measurable φ := hf.indicator Metric.isOpen_eball.measurableSet
  set U : M → ℝ≥0∞ := fun y ↦ segPartInf f (1 / 2) 1 x y with hUdef
  set N : (𝔼 (m + 1)) → ℝ := fun v ↦ @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x) _ v with hN
  have hNm : Measurable N := (continuous_tnorm x).measurable
  set ex : (𝔼 (m + 1)) → M := fun v ↦ expMap (E := 𝔼 (m + 1)) x v with hex
  have hexc : Continuous ex := continuous_expMap_fiber x
  set g : (𝔼 (m + 1)) → ℝ≥0∞ := fun v ↦
    ∫⁻ s in Ioo (N v / 2) (N v), φ (ex (s • ((N v)⁻¹ • v))) with hg
  have hgm : Measurable g := by
    have hPm : MeasurableSet {q : (𝔼 (m + 1)) × ℝ | N q.1 / 2 < q.2 ∧ q.2 < N q.1} :=
      (measurableSet_lt ((hNm.comp measurable_fst).div_const 2) measurable_snd).inter
        (measurableSet_lt measurable_snd (hNm.comp measurable_fst))
    have hΨ : Measurable ({q : (𝔼 (m + 1)) × ℝ | N q.1 / 2 < q.2 ∧ q.2 < N q.1}.indicator
        fun q ↦ φ (ex (q.2 • ((N q.1)⁻¹ • q.1)))) :=
      (hφm.comp (hexc.measurable.comp
        (measurable_snd.smul ((hNm.comp measurable_fst).inv.smul measurable_fst)))).indicator hPm
    have := hΨ.lintegral_prod_right' (ν := (volume : Measure ℝ))
    convert this using 1
    funext v
    simp only [hg]
    rw [← lintegral_indicator measurableSet_Ioo]
    rfl
  have hrr : ENNReal.ofReal r + ENNReal.ofReal r = ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_add hr.le hr.le, hR, two_mul]
  have hAx : A ⊆ Metric.eball x (ENNReal.ofReal R) := fun y hy ↦ by
    rw [Metric.mem_eball] at hx ⊢
    calc edist y x ≤ edist y p + edist p x := edist_triangle _ _ _
      _ < ENNReal.ofReal r + ENNReal.ofReal r :=
        ENNReal.add_lt_add (Metric.mem_eball.mp (hAp hy)) (by rwa [edist_comm])
      _ = _ := hrr
  -- pointwise bound by the radial upper half
  have hpt : ∀ v ∈ segDom (𝔼 (m + 1)) x, A.indicator U (ex v) ≤ g v := by
    intro v hv
    by_cases hA' : ex v ∈ A
    swap
    · rw [indicator_of_notMem hA']
      exact bot_le
    rw [indicator_of_mem hA']
    have hseg : IsUnitSegment x (ex v) (fun t ↦ ex (t • ((N v)⁻¹ • v))) := isUnitSegment_expMap hv
    have hDt : (edist x (ex v)).toReal = N v := toReal_edist_expMap_of_mem_segDom hv
    have hDR : N v < R := by
      rw [← hDt]
      have h1 := hAx hA'
      rw [Metric.mem_eball, edist_comm] at h1
      exact ((ENNReal.toReal_lt_toReal h1.ne_top ENNReal.ofReal_ne_top).mpr h1).trans_eq
        (ENNReal.toReal_ofReal hR0)
    refine (segPartInf_le (f := f) (a := 1 / 2) (b := 1) hseg).trans (le_of_eq ?_)
    obtain ⟨-, h1, h2⟩ := hseg
    rw [hDt] at h1 h2
    rw [hDt, one_mul, show (1 / 2 : ℝ) * N v = N v / 2 by ring]
    show ∫⁻ t in Ioo (N v / 2) (N v), f (ex (t • ((N v)⁻¹ • v))) =
      ∫⁻ t in Ioo (N v / 2) (N v), φ (ex (t • ((N v)⁻¹ • v)))
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hN0 : 0 ≤ N v := tnorm_nonneg x v
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have hγ : edist (ex (t • ((N v)⁻¹ • v))) (ex v) = ENNReal.ofReal (N v - t) := by
      have := h2 t ⟨ht0, ht.2.le⟩ (N v) ⟨hN0, le_rfl⟩
      rw [h1, abs_sub_comm, abs_of_nonneg (by linarith [ht.2] : (0 : ℝ) ≤ N v - t)] at this
      exact this
    have hmemB : ex (t • ((N v)⁻¹ • v)) ∈ B := by
      rw [hB, Metric.mem_eball]
      calc edist (ex (t • ((N v)⁻¹ • v))) p
          ≤ edist (ex (t • ((N v)⁻¹ • v))) (ex v) + edist (ex v) p := edist_triangle _ _ _
        _ < ENNReal.ofReal r + ENNReal.ofReal r := by
          refine ENNReal.add_lt_add ?_ (Metric.mem_eball.mp (hAp hA'))
          rw [hγ]
          exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith [ht.1])
        _ = _ := hrr
    exact (indicator_of_mem hmemB f).symm
  -- polar coordinates at `x`
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := m + 1) x
  set S := segInt (𝔼 (m + 1)) x ∩ tangentBall (𝔼 (m + 1)) x R with hS
  have hSm : MeasurableSet S :=
    (measurableSet_segInt x).inter (isOpen_tangentBall x R).measurableSet
  have hray : ∀ θ : sphere (0 : 𝔼 (m + 1)) 1,
      ∫⁻ t in Ioo 0 (truncCutTime x (L θ) R),
          g (t • L θ) * ENNReal.ofReal (polarDensity x L θ t) ≤
        ENNReal.ofReal (Λ * R) * ∫⁻ s in Ioo 0 (truncCutTime x (L θ) R),
          φ (ex (s • L θ)) * ENNReal.ofReal (polarDensity x L θ s) := by
    intro θ
    have hθ : ‖(θ : 𝔼 (m + 1))‖ = 1 := by simp
    obtain ⟨hsn, hanti, -⟩ := polarDensity_comparison hm hRic hL hθ R
    set c := truncCutTime x (L θ) R with hc
    have hcR : c ≤ R := truncCutTime_le x (L θ) hR0
    have hJ0 : ∀ t ∈ Ioo 0 c, 0 ≤ polarDensity x L θ t := fun t ht ↦
      polarDensity_nonneg x L θ ht.1.le
    have hJ : ∀ s ∈ Ioo 0 c, ∀ t ∈ Ioo 0 c, s ≤ t → t ≤ 2 * s →
        polarDensity x L θ t ≤ Λ * polarDensity x L θ s := fun s hs t ht hst hts ↦
      le_mul_of_antitoneOn_div_sn hκ hsn hanti hJ0 hs ht hst hts
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le (ht.2.le.trans hcR) 2)
          (neg_nonneg.mpr hκ))
    have hu : N (L θ) = 1 := (hL.tnorm θ).trans hθ
    have hgeq : ∀ t ∈ Ioo 0 c, g (t • L θ) = ∫⁻ s in Ioo (t / 2) t, φ (ex (s • L θ)) := by
      intro t ht
      have hNt : N (t • L θ) = t := tnorm_unit_smul x hu ht.1.le
      show ∫⁻ s in Ioo (N (t • L θ) / 2) (N (t • L θ)),
          φ (ex (s • ((N (t • L θ))⁻¹ • (t • L θ)))) = _
      rw [hNt, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul]
    calc ∫⁻ t in Ioo 0 c, g (t • L θ) * ENNReal.ofReal (polarDensity x L θ t)
        = ∫⁻ t in Ioo 0 c, (∫⁻ s in Ioo (t / 2) t, φ (ex (s • L θ))) *
            ENNReal.ofReal (polarDensity x L θ t) :=
          setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [hgeq t ht]
      _ ≤ _ := lintegral_upper_half_le hcR hΛ0
          (hφm.comp (hexc.comp (continuous_id.smul continuous_const)).measurable)
          (continuous_polarDensity x L θ).measurable hJ
  calc ∫⁻ y in A, segPartInf f (1 / 2) 1 x y ∂μ
      = ∫⁻ y in Metric.eball x (ENNReal.ofReal R), A.indicator U y ∂μ := by
        rw [setLIntegral_indicator hA, inter_eq_left.mpr hAx]
    _ = ∫⁻ v in S, ENNReal.ofReal √(expGram x v).det * A.indicator U (ex v) :=
        lintegral_eball_eq_lintegral_segInt hμ x (hU.indicator hA) R
    _ ≤ ∫⁻ v in S, ENNReal.ofReal √(expGram x v).det * g v :=
        setLIntegral_mono' hSm fun v hv ↦ by
          gcongr
          exact hpt v (segInt_subset_segDom hv.1)
    _ = ∫⁻ θ : sphere (0 : 𝔼 (m + 1)) 1, (∫⁻ t in Ioo 0 (truncCutTime x (L θ) R),
          g (t • L θ) * ENNReal.ofReal (polarDensity x L θ t))
            ∂(volume : Measure (𝔼 (m + 1))).toSphere :=
        lintegral_segInt_eq_polar (Nat.succ_pos m) hL hgm R
    _ ≤ ∫⁻ θ : sphere (0 : 𝔼 (m + 1)) 1, ENNReal.ofReal (Λ * R) *
          (∫⁻ s in Ioo 0 (truncCutTime x (L θ) R),
            φ (ex (s • L θ)) * ENNReal.ofReal (polarDensity x L θ s))
            ∂(volume : Measure (𝔼 (m + 1))).toSphere := lintegral_mono hray
    _ = ENNReal.ofReal (Λ * R) * ∫⁻ θ : sphere (0 : 𝔼 (m + 1)) 1,
          (∫⁻ s in Ioo 0 (truncCutTime x (L θ) R),
            φ (ex (s • L θ)) * ENNReal.ofReal (polarDensity x L θ s))
            ∂(volume : Measure (𝔼 (m + 1))).toSphere :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Λ * R) * ∫⁻ v in S, ENNReal.ofReal √(expGram x v).det * φ (ex v) := by
        congr 1
        exact (lintegral_segInt_eq_polar (h := fun v ↦ φ (ex v)) (Nat.succ_pos m) hL
          (hφm.comp hexc.measurable) R).symm
    _ = ENNReal.ofReal (Λ * R) * ∫⁻ y in Metric.eball x (ENNReal.ofReal R), φ y ∂μ := by
        congr 1
        exact (lintegral_eball_eq_lintegral_segInt hμ x hφm R).symm
    _ ≤ ENNReal.ofReal (Λ * R) * ∫⁻ y in B, f y ∂μ := by
        refine mul_le_mul_right ?_ _
        calc ∫⁻ y in Metric.eball x (ENNReal.ofReal R), φ y ∂μ ≤ ∫⁻ y, φ y ∂μ :=
              setLIntegral_le_lintegral _ _
          _ = ∫⁻ y in B, f y ∂μ := lintegral_indicator Metric.isOpen_eball.measurableSet _

end IntermediateCurvature
