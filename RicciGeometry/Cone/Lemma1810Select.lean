module

public import RicciGeometry.Cone.ColdingAverage
public import RicciGeometry.Cone.CosLaw

/-!
# Averaging along stopped flow lines (supporting Lemma 18.10)

Lecture notes, proof of Lemma 18.10 (p. 128): "use the segment inequality to find `x̃, z̃₁, z̃₂`
such that …". Here the segment `σ` of the notes is replaced by a flow line of the gradient of the
almost conical function (see `RicciGeometry.cone_cosLaw_flow`), and the good points are chosen by
averaging over balls, using that the flow expands volume where `Δw = c ≥ 0`
(`flow_lintegral_comp_eq_exp`). As in `exists_good_flow_start`, flow lines are stopped when they
leave a closed region `K` (`flowStaySet`).

* `flow_image_eq_preimage`, `measurableSet_flow_image`;
* `lintegral_stay_le` — `∫_S ∫_0^{T₀} 1_E G(Φ_s y) ≤ T₀ ∫_K G`;
* `lintegral_stay_pair_le` — the version with a second variable `q`, controlled by a bound for
  `∫_{A₁ × A} F` over the measurable `A ⊆ K` (the segment inequality);
* `ae_mdifferentiableAt_stay` — for every `q`, a.e. flow line meets the non-differentiability
  set of `d_q` in a null set of times;
* `exists_le_of_lintegral_le` — a point where a function is at most its average;
* `flow_reaches_level_le` — a flow line reaches a prescribed level `L ≤ (1 − η)²` before the time
  `1/(16 ε₁²)`, staying in `trajRegion`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

/-- A point of `S` with a given almost-everywhere property where `f ≤ κ`, if `∫_S f ≤ B < κ c`
and `c ≤ μ S`. -/
theorem exists_le_of_lintegral_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}
    (hS : MeasurableSet S) {P : X → Prop} (hP : ∀ᵐ x ∂μ.restrict S, P x) {f : X → ℝ≥0∞}
    {κ c B : ℝ≥0∞} (hcS : c ≤ μ S) (hf : ∫⁻ x in S, f x ∂μ ≤ B) (hB : B < κ * c) :
    ∃ x ∈ S, P x ∧ f x ≤ κ := by
  by_contra h
  push Not at h
  have h1 : ∫⁻ _ in S, κ ∂μ ≤ ∫⁻ x in S, f x ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [hP, ae_restrict_mem hS] with x hx hxS
    exact (h x hxS hx).le
  rw [setLIntegral_const] at h1
  have h2 : κ * c ≤ κ * μ S := by gcongr
  exact absurd (h2.trans (h1.trans hf)) (not_le.2 hB)

section Flow

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  {w : M → ℝ} {Φ : ℝ → M → M} {μ : Measure M}

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] in
theorem flow_image_eq_preimage (hΦ : IsGradFlow (n := n) w Φ) (t : ℝ) (S : Set M) :
    Φ t '' S = Φ (-t) ⁻¹' S := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    show Φ (-t) (Φ t x) ∈ S
    rw [← hΦ.add, neg_add_cancel, hΦ.zero]; exact hx
  · intro hz
    refine ⟨Φ (-t) z, hz, ?_⟩
    rw [← hΦ.add, add_neg_cancel, hΦ.zero]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [SigmaCompactSpace M] in
theorem measurableSet_flow_image (hΦ : IsGradFlow (n := n) w Φ) (t : ℝ) {S : Set M}
    (hS : MeasurableSet S) : MeasurableSet (Φ t '' S) := by
  rw [flow_image_eq_preimage hΦ]
  exact (hΦ.contMDiff_apply (-t)).continuous.measurable hS

/-- The slice of the stopped integrand at a time `t ∈ [0, T₀]` is controlled through the flow
change of variables: `∫_S 1_E(·, t) G(Φ_t ·) ≤ ∫_{Φ_t(S ∩ E_t)} G`, `Φ_t(S ∩ E_t) ⊆ K`. -/
theorem lintegral_stay_slice_le (hμ : IsRiemannianVolume n M μ) (hΦ : IsGradFlow (n := n) w Φ)
    (hw : CMDiff ∞ w) {U : Set M} (hU : IsOpen U) {c : ℝ} (hc : 0 ≤ c)
    (hlap : ∀ y ∈ U, rlap (𝔼 n) w y = c) {K : Set M} (hK : IsClosed K) (hKU : K ⊆ U)
    {T₀ : ℝ} {S : Set M} (hS : MeasurableSet S) {G : M → ℝ≥0∞} (hG : Measurable G)
    {t : ℝ} (ht : t ∈ Icc 0 T₀) :
    ∃ A : Set M, MeasurableSet A ∧ A ⊆ K ∧
      ∫⁻ y in S, (flowStaySet Φ K T₀).indicator (fun q ↦ G (Φ q.2 q.1)) (y, t) ∂μ ≤
        ∫⁻ z in A, G z ∂μ := by
  set E := flowStaySet Φ K T₀ with hE
  have hEc : IsClosed E := isClosed_flowStaySet hΦ hK T₀
  set Et : Set M := {x | (x, t) ∈ E} with hEt
  have hEtc : IsClosed Et := hEc.preimage (continuous_id.prodMk continuous_const)
  have h1 : ∫⁻ y in S, E.indicator (fun q ↦ G (Φ q.2 q.1)) (y, t) ∂μ =
      ∫⁻ x in S ∩ Et, G (Φ t x) ∂μ := by
    have : (fun x ↦ E.indicator (fun q ↦ G (Φ q.2 q.1)) (x, t)) =
        Et.indicator (fun x ↦ G (Φ t x)) := by
      funext x
      by_cases hx : x ∈ Et
      · simp only [indicator_of_mem hx, indicator_of_mem (show (x, t) ∈ E from hx)]
      · simp only [indicator_of_notMem hx, indicator_of_notMem (show (x, t) ∉ E from hx)]
    rw [this, lintegral_indicator hEtc.measurableSet, Measure.restrict_restrict
      hEtc.measurableSet, inter_comm]
  have hSU : ∀ τ ∈ Icc 0 t, Φ τ '' (S ∩ Et) ⊆ U := by
    rintro τ hτ _ ⟨z, hz, rfl⟩
    have := hz.2 τ ⟨hτ.1, hτ.2.trans ht.2⟩
    rw [min_eq_left hτ.2] at this
    exact hKU this
  have hSK : Φ t '' (S ∩ Et) ⊆ K := by
    rintro _ ⟨z, hz, rfl⟩
    have := hz.2 t ht
    rwa [min_self] at this
  have hV : ∀ y, rgrad (E := 𝔼 n) w y = (1 : ℝ) • rgrad (E := 𝔼 n) w y := fun y ↦
    (one_smul ℝ _).symm
  have hcv := flow_lintegral_comp_eq_exp hΦ hμ hV hw hU hlap ht.1
    (hS.inter hEtc.measurableSet) hSU hG
  have hexp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (1 * c * t)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by have := ht.1; positivity))
  refine ⟨Φ t '' (S ∩ Et), measurableSet_flow_image hΦ t (hS.inter hEtc.measurableSet), hSK, ?_⟩
  rw [h1]
  calc ∫⁻ x in S ∩ Et, G (Φ t x) ∂μ
      ≤ ENNReal.ofReal (Real.exp (1 * c * t)) * ∫⁻ x in S ∩ Et, G (Φ t x) ∂μ :=
        le_mul_of_one_le_left (zero_le) hexp
    _ = ∫⁻ z in Φ t '' (S ∩ Et), G z ∂μ := hcv

/-- **Averaging along stopped flow lines**: `∫_S ∫_0^{T₀} 1_E G(Φ_s y) ≤ T₀ ∫_K G`. -/
theorem lintegral_stay_le (hμ : IsRiemannianVolume n M μ) [SFinite μ]
    (hΦ : IsGradFlow (n := n) w Φ) (hw : CMDiff ∞ w) {U : Set M} (hU : IsOpen U) {c : ℝ}
    (hc : 0 ≤ c) (hlap : ∀ y ∈ U, rlap (𝔼 n) w y = c) {K : Set M} (hK : IsClosed K)
    (hKU : K ⊆ U) {T₀ : ℝ} {S : Set M} (hS : MeasurableSet S)
    {G : M → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y in S, (∫⁻ s in Icc 0 T₀,
        (flowStaySet Φ K T₀).indicator (fun q ↦ G (Φ q.2 q.1)) (y, s)) ∂μ ≤
      ENNReal.ofReal T₀ * ∫⁻ z in K, G z ∂μ := by
  set E := flowStaySet Φ K T₀ with hE
  have hEc : IsClosed E := isClosed_flowStaySet hΦ hK T₀
  have hFm : Measurable (E.indicator fun q : M × ℝ ↦ G (Φ q.2 q.1)) :=
    (hG.comp (hΦ.continuous.comp (continuous_snd.prodMk continuous_fst)).measurable).indicator
      hEc.measurableSet
  rw [lintegral_lintegral_swap (f := fun y s ↦ E.indicator (fun q ↦ G (Φ q.2 q.1)) (y, s))
    hFm.aemeasurable]
  calc ∫⁻ t in Icc 0 T₀, ∫⁻ y in S, E.indicator (fun q ↦ G (Φ q.2 q.1)) (y, t) ∂μ
      ≤ ∫⁻ _ in Icc 0 T₀, ∫⁻ z in K, G z ∂μ := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
        obtain ⟨A, -, hAK, hA⟩ := lintegral_stay_slice_le hμ hΦ hw hU hc hlap hK hKU hS hG ht
        exact hA.trans (lintegral_mono_set hAK)
    _ = ENNReal.ofReal T₀ * ∫⁻ z in K, G z ∂μ := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero, mul_comm]

/-- **Averaging along stopped flow lines, with a second variable** `q ∈ A₁`:
`∫_{A₁} ∫_S ∫_0^{T₀} 1_E F(q, Φ_s y) ≤ T₀ B` if `∫_{A₁ × A} F ≤ B` for measurable `A ⊆ K`. -/
theorem lintegral_stay_pair_le (hμ : IsRiemannianVolume n M μ) [SFinite μ]
    (hΦ : IsGradFlow (n := n) w Φ) (hw : CMDiff ∞ w) {U : Set M} (hU : IsOpen U) {c : ℝ}
    (hc : 0 ≤ c) (hlap : ∀ y ∈ U, rlap (𝔼 n) w y = c) {K : Set M} (hK : IsClosed K)
    (hKU : K ⊆ U) {T₀ : ℝ} {S A₁ : Set M} (hS : MeasurableSet S)
    {F : M × M → ℝ≥0∞} (hF : Measurable F) {B : ℝ≥0∞}
    (hFB : ∀ A : Set M, MeasurableSet A → A ⊆ K → ∫⁻ z in A₁ ×ˢ A, F z ∂(μ.prod μ) ≤ B) :
    ∫⁻ q in A₁, (∫⁻ y in S, (∫⁻ s in Icc 0 T₀,
        (flowStaySet Φ K T₀).indicator (fun z ↦ F (q, Φ z.2 z.1)) (y, s)) ∂μ) ∂μ ≤
      ENNReal.ofReal T₀ * B := by
  set E := flowStaySet Φ K T₀ with hE
  have hEc : IsClosed E := isClosed_flowStaySet hΦ hK T₀
  set H : M × (M × ℝ) → ℝ≥0∞ := fun z ↦ E.indicator (fun z' ↦ F (z.1, Φ z'.2 z'.1)) z.2
    with hH
  have hHm : Measurable H := by
    have hm : Measurable fun z : M × (M × ℝ) ↦ F (z.1, Φ z.2.2 z.2.1) :=
      hF.comp (measurable_fst.prodMk
        (hΦ.continuous.comp ((continuous_snd.comp continuous_snd).prodMk
          (continuous_fst.comp continuous_snd))).measurable)
    have : H = (Prod.snd ⁻¹' E).indicator fun z : M × (M × ℝ) ↦ F (z.1, Φ z.2.2 z.2.1) := by
      funext z
      by_cases hz : z.2 ∈ E
      · simp only [hH, indicator_of_mem hz, indicator_of_mem (show z ∈ Prod.snd ⁻¹' E from hz)]
      · simp only [hH, indicator_of_notMem hz,
          indicator_of_notMem (show z ∉ Prod.snd ⁻¹' E from hz)]
    rw [this]
    exact hm.indicator (measurable_snd hEc.measurableSet)
  -- swap `y` and `s`
  have hswap1 : ∀ q, ∫⁻ y in S, (∫⁻ s in Icc 0 T₀, H (q, (y, s))) ∂μ =
      ∫⁻ s in Icc 0 T₀, ∫⁻ y in S, H (q, (y, s)) ∂μ := fun q ↦
    lintegral_lintegral_swap (f := fun y s ↦ H (q, (y, s)))
      ((hHm.comp (measurable_const.prodMk measurable_id)).aemeasurable)
  simp only [hH] at hswap1
  simp_rw [hswap1]
  -- swap `q` and `s`
  have hm2 : Measurable fun z : M × ℝ ↦ ∫⁻ y in S, H (z.1, (y, z.2)) ∂μ := by
    have : Measurable fun z : (M × ℝ) × M ↦ H (z.1.1, (z.2, z.1.2)) :=
      hHm.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    exact this.lintegral_prod_right'
  rw [lintegral_lintegral_swap (f := fun q s ↦ ∫⁻ y in S, H (q, (y, s)) ∂μ) hm2.aemeasurable]
  calc ∫⁻ s in Icc 0 T₀, ∫⁻ q in A₁, ∫⁻ y in S, H (q, (y, s)) ∂μ ∂μ
      ≤ ∫⁻ _ in Icc 0 T₀, B := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
        -- the slice set does not depend on `q`
        set Et : Set M := {x | (x, t) ∈ E} with hEt
        have hEtc : IsClosed Et := hEc.preimage (continuous_id.prodMk continuous_const)
        have hSU : ∀ τ ∈ Icc 0 t, Φ τ '' (S ∩ Et) ⊆ U := by
          rintro τ hτ _ ⟨z, hz, rfl⟩
          have := hz.2 τ ⟨hτ.1, hτ.2.trans ht.2⟩
          rw [min_eq_left hτ.2] at this
          exact hKU this
        have hSK : Φ t '' (S ∩ Et) ⊆ K := by
          rintro _ ⟨z, hz, rfl⟩
          have := hz.2 t ht
          rwa [min_self] at this
        have hV : ∀ y, rgrad (E := 𝔼 n) w y = (1 : ℝ) • rgrad (E := 𝔼 n) w y := fun y ↦
          (one_smul ℝ _).symm
        have hexp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (1 * c * t)) := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by have := ht.1; positivity))
        have hAm := measurableSet_flow_image hΦ t (hS.inter hEtc.measurableSet)
        have hslice : ∀ q, ∫⁻ y in S, H (q, (y, t)) ∂μ ≤
            ∫⁻ z in Φ t '' (S ∩ Et), F (q, z) ∂μ := by
          intro q
          have h1 : ∫⁻ y in S, H (q, (y, t)) ∂μ = ∫⁻ x in S ∩ Et, F (q, Φ t x) ∂μ := by
            have : (fun x ↦ H (q, (x, t))) = Et.indicator (fun x ↦ F (q, Φ t x)) := by
              funext x
              by_cases hx : x ∈ Et
              · simp only [hH, indicator_of_mem hx, indicator_of_mem (show (x, t) ∈ E from hx)]
              · simp only [hH, indicator_of_notMem hx,
                  indicator_of_notMem (show (x, t) ∉ E from hx)]
            rw [this, lintegral_indicator hEtc.measurableSet, Measure.restrict_restrict
              hEtc.measurableSet, inter_comm]
          have hcv := flow_lintegral_comp_eq_exp hΦ hμ hV hw hU hlap ht.1
            (hS.inter hEtc.measurableSet) hSU (g := fun z ↦ F (q, z))
            (hF.comp (measurable_const.prodMk measurable_id))
          rw [h1]
          calc ∫⁻ x in S ∩ Et, F (q, Φ t x) ∂μ
              ≤ ENNReal.ofReal (Real.exp (1 * c * t)) * ∫⁻ x in S ∩ Et, F (q, Φ t x) ∂μ :=
                le_mul_of_one_le_left (zero_le) hexp
            _ = ∫⁻ z in Φ t '' (S ∩ Et), F (q, z) ∂μ := hcv
        calc ∫⁻ q in A₁, ∫⁻ y in S, H (q, (y, t)) ∂μ ∂μ
            ≤ ∫⁻ q in A₁, ∫⁻ z in Φ t '' (S ∩ Et), F (q, z) ∂μ ∂μ :=
              lintegral_mono fun q ↦ hslice q
          _ = ∫⁻ z in A₁ ×ˢ (Φ t '' (S ∩ Et)), F z ∂(μ.prod μ) := by
              rw [← Measure.prod_restrict, lintegral_prod _ hF.aemeasurable]
          _ ≤ B := hFB _ hAm hSK
    _ = ENNReal.ofReal T₀ * B := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero, mul_comm]

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M]

/-- For every `q`, almost every stopped flow line meets the non-differentiability set of `d_q`
in a null set of times. -/
theorem ae_mdifferentiableAt_stay (hμ : IsRiemannianVolume n M μ) [SFinite μ]
    (hΦ : IsGradFlow (n := n) w Φ) (hw : CMDiff ∞ w) {U : Set M} (hU : IsOpen U) {c : ℝ}
    (hc : 0 ≤ c) (hlap : ∀ y ∈ U, rlap (𝔼 n) w y = c) {K : Set M} (hK : IsClosed K)
    (hKU : K ⊆ U) {T₀ : ℝ} {S : Set M} (hS : MeasurableSet S) (q : M) :
    ∀ᵐ y ∂μ.restrict S, ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T₀)),
      (y, s) ∈ flowStaySet Φ K T₀ → MDiffAt (distFn q) (Φ s y) := by
  set E := flowStaySet Φ K T₀ with hE
  have hEc : IsClosed E := isClosed_flowStaySet hΦ hK T₀
  set N := toMeasurable μ {z | ¬ MDiffAt (distFn q) z} with hN
  have hN0 : μ N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 (ae_mdifferentiableAt_of_lipschitzWith hμ (lipschitzWith_distFn q))
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  set G : M → ℝ≥0∞ := N.indicator 1 with hG
  have hGm : Measurable G := measurable_one.indicator hNm
  have h0 := lintegral_stay_le (T₀ := T₀) hμ hΦ hw hU hc hlap hK hKU hS hGm
  have hK0 : ∫⁻ z in K, G z ∂μ = 0 := by
    refine le_antisymm ?_ zero_le
    calc ∫⁻ z in K, G z ∂μ ≤ ∫⁻ z, G z ∂μ := setLIntegral_le_lintegral _ _
      _ = 0 := by rw [hG, lintegral_indicator_one hNm, hN0]
  rw [hK0, mul_zero, nonpos_iff_eq_zero] at h0
  have hFm : Measurable (E.indicator fun q : M × ℝ ↦ G (Φ q.2 q.1)) :=
    (hGm.comp (hΦ.continuous.comp (continuous_snd.prodMk continuous_fst)).measurable).indicator
      hEc.measurableSet
  have hae := (lintegral_eq_zero_iff (hFm.lintegral_prod_right'
    (ν := volume.restrict (Icc (0 : ℝ) T₀)))).1 h0
  filter_upwards [hae] with y hy
  have hy' : ∫⁻ s in Icc (0 : ℝ) T₀, E.indicator (fun q : M × ℝ ↦ G (Φ q.2 q.1)) (y, s) = 0 := hy
  filter_upwards [(lintegral_eq_zero_iff (hFm.comp measurable_prodMk_left)).1 hy'] with s hs hsE
  by_contra hd
  have hmem : Φ s y ∈ N := subset_toMeasurable _ _ hd
  have : E.indicator (fun q : M × ℝ ↦ G (Φ q.2 q.1)) (y, s) = 1 := by
    simp [indicator_of_mem hsE, hG, indicator_of_mem hmem]
  exact one_ne_zero (this.symm.trans hs)

end Flow

section Stop

variable {M : Type*} {Φ : ℝ → M → M}

theorem mem_flowStaySet_of_le {K : Set M} {T T₀ : ℝ} {y : M}
    (hK : ∀ s ∈ Icc 0 T, Φ s y ∈ K) {s : ℝ} (hs : s ∈ Icc 0 T) :
    (y, s) ∈ flowStaySet Φ K T₀ := fun _ hτ ↦
  hK _ ⟨le_min hτ.1 hs.1, (min_le_right _ _).trans hs.2⟩

/-- The integral along a flow line that stays in `K` up to `T ≤ T₀` is bounded by the stopped
integral up to `T₀`. -/
theorem lintegral_le_stay [MeasurableSpace M] {K : Set M} {T T₀ : ℝ} (hT : T ≤ T₀) {y : M}
    (hK : ∀ s ∈ Icc 0 T, Φ s y ∈ K) (G : M → ℝ≥0∞) :
    ∫⁻ s in Icc 0 T, G (Φ s y) ≤
      ∫⁻ s in Icc 0 T₀, (flowStaySet Φ K T₀).indicator (fun z ↦ G (Φ z.2 z.1)) (y, s) := by
  calc ∫⁻ s in Icc 0 T, G (Φ s y)
      = ∫⁻ s in Icc 0 T, (flowStaySet Φ K T₀).indicator (fun z ↦ G (Φ z.2 z.1)) (y, s) :=
        setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
          rw [indicator_of_mem (mem_flowStaySet_of_le hK hs)]
    _ ≤ _ := lintegral_mono_set (Icc_subset_Icc le_rfl hT)

end Stop

section Reach

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [ConnectedSpace M] {w : M → ℝ} {Φ : ℝ → M → M}

/-- **Reaching a prescribed level**: a flow line starting at `x` with `w x ≤ L ≤ (1 − η)²` and
small `∫ ||∇w|² − 4w|` while it stays in `trajRegion` reaches the level `L` at a time
`T ≤ 1/(16 ε₁²)`, staying in `trajRegion` up to `T`. -/
theorem flow_reaches_level_le (hΦ : IsGradFlow (n := n) w Φ) (hw : CMDiff ∞ w) {p x : M}
    {ε₁ η θ κ L : ℝ} (hε₁ : 0 < ε₁) (hη : 0 < η) (hη1 : η ≤ 1 / 4) (hθ : θ ≤ ε₁ ^ 2)
    (hθη : θ < η / 8) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hd : ∀ y ∈ annulus p ε₁ 1, |w y - distFn p y ^ 2| ≤ θ)
    (hx : 3 * ε₁ ≤ distFn p x) (hx1 : distFn p x < 1) (hwx : w x ≤ L) (hL : L ≤ (1 - η) ^ 2)
    (hI : ∀ T ∈ Icc 0 (1 / (16 * ε₁ ^ 2)), (∀ s ∈ Icc 0 T, Φ s x ∈ trajRegion p ε₁ η) →
      ∫⁻ s in Icc 0 T, ENNReal.ofReal |‖rgrad (E := 𝔼 n) w (Φ s x)‖ ^ 2 - 4 * w (Φ s x)| ≤
        ENNReal.ofReal κ) :
    ∃ T ∈ Icc 0 (1 / (16 * ε₁ ^ 2)), (∀ s ∈ Icc 0 T, Φ s x ∈ trajRegion p ε₁ η) ∧
      w (Φ T x) = L := by
  set T₀ : ℝ := 1 / (16 * ε₁ ^ 2) with hT₀
  have hT₀0 : 0 < T₀ := by positivity
  have hc : Continuous fun s ↦ Φ s x := (hΦ.contMDiff_curve x).continuous
  have hmono := flow_monotone_comp_self hΦ hw x
  have hder := flow_hasDerivAt_comp_self hΦ hw x
  have hxA : x ∈ annulus p ε₁ 1 := mem_annulus_iff_distFn.2 ⟨by linarith, hx1⟩
  have hwx8 : 8 * ε₁ ^ 2 ≤ w x := by
    have := abs_le.1 (hd x hxA); nlinarith
  have hws : ∀ s, 0 ≤ s → 8 * ε₁ ^ 2 ≤ w (Φ s x) := fun s hs ↦ by
    have := hmono hs; simp only [hΦ.zero] at this; linarith
  set g : ℝ → ℝ := fun s ↦ |‖rgrad (E := 𝔼 n) w (Φ s x)‖ ^ 2 - 4 * w (Φ s x)| with hg
  have hgc : Continuous g := (continuous_conicalErr_of_contMDiff hw).comp hc
  have hNc : Continuous fun s ↦ ‖rgrad (E := 𝔼 n) w (Φ s x)‖ :=
    (continuous_norm_rgrad_of_contMDiff hw).comp hc
  have hwc : Continuous fun s ↦ w (Φ s x) := hw.continuous.comp hc
  have hreach : (1 - η) ^ 2 < w (Φ T₀ x) := by
    by_contra hle
    push Not at hle
    have hreg := flow_mem_trajRegion hΦ hw hε₁ hη hη1 hθ hθη hd hx hx1 hle
    have hint := intervalIntegral_le_of_lintegral_le hT₀0.le hκ0 hgc.continuousOn
      (fun s _ ↦ abs_nonneg _) (hI T₀ ⟨hT₀0.le, le_rfl⟩ hreg)
    have hftc : w (Φ T₀ x) - w (Φ 0 x) =
        ∫ s in (0 : ℝ)..T₀, ‖rgrad (E := 𝔼 n) w (Φ s x)‖ ^ 2 :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hder s)
        ((hNc.pow 2).intervalIntegrable _ _)).symm
    have hlow : ∫ s in (0 : ℝ)..T₀, (32 * ε₁ ^ 2 - g s) ≤
        ∫ s in (0 : ℝ)..T₀, ‖rgrad (E := 𝔼 n) w (Φ s x)‖ ^ 2 := by
      refine intervalIntegral.integral_mono_on hT₀0.le
        ((continuous_const.sub hgc).intervalIntegrable _ _)
        ((hNc.pow 2).intervalIntegrable _ _) fun s hs ↦ ?_
      have h1 := hws s hs.1
      have h2 := neg_abs_le (‖rgrad (E := 𝔼 n) w (Φ s x)‖ ^ 2 - 4 * w (Φ s x))
      simp only [hg]
      linarith
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hgc.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hlow
    have hT₀e : T₀ * (32 * ε₁ ^ 2) = 2 := by
      rw [hT₀]; field_simp; norm_num
    rw [hΦ.zero] at hftc
    have hw0 : 0 ≤ w x := by nlinarith
    nlinarith
  obtain ⟨T, hTI, hTw⟩ : ∃ T ∈ Icc 0 T₀, w (Φ T x) = L := by
    have := intermediate_value_Icc hT₀0.le hwc.continuousOn
    simp only [hΦ.zero] at this
    exact this ⟨hwx, hL.trans hreach.le⟩
  exact ⟨T, hTI, flow_mem_trajRegion hΦ hw hε₁ hη hη1 hθ hθη hd hx hx1 (hTw.le.trans hL), hTw⟩

end Reach

end RicciGeometry
