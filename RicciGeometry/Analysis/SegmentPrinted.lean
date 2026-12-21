module

public import RicciGeometry.Analysis.SegmentInequality
public import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory

/-!
# Theorem 14.2 (segment inequality) in the notes' `[0, 1]` parametrization

Lecture notes, Theorem 14.2, inequality (7) (pp. 82–83), for connected `M`, in
the unit-interval parametrization of the notes: the integrand is `∫_0^1 f(c_{x,y}(t)) dt` with
`c_{x,y}` the constant-speed segment on `[0, 1]`, i.e. `F_f(x, y)/d(x, y)` off the diagonal. This
form is stronger than the arclength form of the source project.

Readings: `f : M → [0, ∞]` measurable, lintegrals; the left side is the lower Lebesgue
integral of `(x, y) ↦ inf_γ ∫_0^1 f(γ(t d(x,y))) dt` over the unit-speed minimizing segments `γ`
(`segUnitIntegral`); the hypothesis "`c_{x,y}(t) ∈ W` for a.e. `(x, y) ∈ A × B`" is read for
every minimizing segment of the pair (assertion (1) makes the segment unique almost everywhere, so
both readings agree with the printed one almost everywhere). `diam W ≤ D` is `ediam W ≤ D`.
`Ric ≥ (n − 1)k` is `RicciGE (m + 1) M (m * k)` (`n = m + 1`).

* `lintegral_Ioo_comp_mul`, `segUnitPart_eq`: the change of variables `s = t d(x, y)`;
* `measure_singleton_eq_zero_of_isRiemannianVolume`: the Riemannian volume has no atoms;
* `lintegral_upper_half_unit_le`: the one-dimensional estimate with the weight `1/t`
  (`∫_s^{2s} dt/t ≤ 1`);
* `lintegral_inv_mul_segPartInf_upper_le`: the upper half at a fixed point, unit form;
* `segment_inequality_unit`: the unit form on balls, `f` lower semicontinuous;
* `ae_existsUnique_unitSegment`: assertion (1) in slice form (for every `x`, a.e. `y`); the
  `(μ ⊗ μ)`-a.e. form needs the measurability of the set of pairs and is not formalized;
* **`segment_inequality_printed`** (Theorem 14.2 (7), connected `M`): measurable `f`, `W`, `A`,
  `B`, constant `segPrintedConst m (k D²) = (2 cosh √(−16 k D²))^m` (`= 2^m` if `k = 0`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### The unit-interval segment functional -/

section Generic

variable {X : Type*} [EMetricSpace X]

/-- `inf_γ ∫_a^b f(γ(t d(x, y))) dt` over the unit-speed minimizing segments `γ` from `x` to `y`
(`t ↦ γ(t d(x, y))` is the constant-speed segment on `[0, 1]`). -/
def segUnitPart (f : X → ℝ≥0∞) (a b : ℝ) (x y : X) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → X) (_ : IsUnitSegment x y γ), ∫⁻ t in Ioo a b, f (γ (t * (edist x y).toReal))

/-- The notes' `∫_0^1 f(c_{x,y}(t)) dt`, as an infimum over the minimizing segments. -/
def segUnitIntegral (f : X → ℝ≥0∞) (x y : X) : ℝ≥0∞ := segUnitPart f 0 1 x y

/-- Change of variables `s = t D` on an interval. -/
theorem lintegral_Ioo_comp_mul (g : ℝ → ℝ≥0∞) {D : ℝ} (hD : 0 < D) (a b : ℝ) :
    ∫⁻ t in Ioo a b, g (t * D) = ENNReal.ofReal D⁻¹ * ∫⁻ s in Ioo (a * D) (b * D), g s := by
  set e := (Homeomorph.mulRight₀ D hD.ne').toMeasurableEquiv with he
  have h1 : ∫⁻ t, (Ioo (a * D) (b * D)).indicator g (t * D) =
      ∫⁻ s, (Ioo (a * D) (b * D)).indicator g s ∂(Measure.map (· * D) volume) := by
    have := lintegral_map_equiv (μ := (volume : Measure ℝ)) ((Ioo (a * D) (b * D)).indicator g) e
    exact this.symm
  rw [Real.map_volume_mul_right hD.ne', lintegral_smul_measure] at h1
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  have h2 : (Ioo a b).indicator (fun t ↦ g (t * D)) =
      fun t ↦ (Ioo (a * D) (b * D)).indicator g (t * D) := by
    funext t
    by_cases ht : t ∈ Ioo a b
    · rw [indicator_of_mem ht, indicator_of_mem]
      exact ⟨mul_lt_mul_of_pos_right ht.1 hD, mul_lt_mul_of_pos_right ht.2 hD⟩
    · rw [indicator_of_notMem ht, indicator_of_notMem]
      rintro ⟨h1, h2⟩
      exact ht ⟨lt_of_mul_lt_mul_right h1 hD.le, lt_of_mul_lt_mul_right h2 hD.le⟩
  rw [h2, h1, abs_of_pos (inv_pos.mpr hD), smul_eq_mul]

/-- Off the diagonal, `segUnitPart = d(x, y)⁻¹ · segPartInf`. -/
theorem segUnitPart_eq (f : X → ℝ≥0∞) (a b : ℝ) {x y : X} (hD : 0 < (edist x y).toReal) :
    segUnitPart f a b x y =
      ENNReal.ofReal ((edist x y).toReal)⁻¹ * segPartInf f a b x y := by
  have h0 : ENNReal.ofReal ((edist x y).toReal)⁻¹ ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact inv_pos.mpr hD
  have ht : ENNReal.ofReal ((edist x y).toReal)⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
  unfold segUnitPart segPartInf
  rw [ENNReal.mul_iInf_of_ne h0 ht]
  refine iInf_congr fun γ ↦ ?_
  rw [ENNReal.mul_iInf_of_ne h0 ht]
  refine iInf_congr fun _ ↦ ?_
  exact lintegral_Ioo_comp_mul (fun s ↦ f (γ s)) hD a b

/-- Monotonicity in `f`. -/
theorem segUnitPart_mono {f g : X → ℝ≥0∞} {a b : ℝ} {x y : X}
    (h : ∀ γ, IsUnitSegment x y γ → ∀ t ∈ Ioo a b, f (γ (t * (edist x y).toReal)) ≤
      g (γ (t * (edist x y).toReal))) :
    segUnitPart f a b x y ≤ segUnitPart g a b x y :=
  iInf₂_mono fun γ hγ ↦ setLIntegral_mono' measurableSet_Ioo (h γ hγ)

end Generic

/-! ### The one-dimensional estimate with the weight `1/t` -/

/-- **One-dimensional Tonelli estimate, unit form**: if `J t ≤ Λ J s` for `s ≤ t ≤ 2 s` in
`(0, c)`, then `∫_0^c (t⁻¹ ∫_{t/2}^t F) J(t) dt ≤ Λ ∫_0^c F J`. -/
theorem lintegral_upper_half_unit_le {c Λ : ℝ} (hΛ : 0 ≤ Λ) {F : ℝ → ℝ≥0∞}
    (hF : Measurable F) {J : ℝ → ℝ} (hJm : Measurable J)
    (hJ : ∀ s ∈ Ioo 0 c, ∀ t ∈ Ioo 0 c, s ≤ t → t ≤ 2 * s → J t ≤ Λ * J s) :
    ∫⁻ t in Ioo 0 c, (ENNReal.ofReal t⁻¹ * ∫⁻ s in Ioo (t / 2) t, F s) *
        ENNReal.ofReal (J t) ≤
      ENNReal.ofReal Λ * ∫⁻ s in Ioo 0 c, F s * ENNReal.ofReal (J s) := by
  set G : ℝ → ℝ≥0∞ := fun s ↦ F s * ENNReal.ofReal (J s) with hG
  have hGm : Measurable G := hF.mul hJm.ennreal_ofReal
  set P : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ q.1 < c ∧ q.1 / 2 < q.2 ∧ q.2 < q.1} with hP
  have hPm : MeasurableSet P := by
    refine (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_const).inter
        ((measurableSet_lt (measurable_fst.div_const 2) measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst)))
  set Φ : ℝ × ℝ → ℝ≥0∞ := P.indicator fun q ↦ ENNReal.ofReal q.1⁻¹ * G q.2 with hΦ
  have hΦm : Measurable Φ :=
    ((measurable_fst.inv.ennreal_ofReal).mul (hGm.comp measurable_snd)).indicator hPm
  have step1 : ∫⁻ t in Ioo 0 c, (ENNReal.ofReal t⁻¹ * ∫⁻ s in Ioo (t / 2) t, F s) *
        ENNReal.ofReal (J t) ≤
      ENNReal.ofReal Λ * ∫⁻ t, ∫⁻ s, Φ (t, s) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono fun t ↦ ?_
    by_cases ht : t ∈ Ioo 0 c
    swap
    · rw [indicator_of_notMem ht]; exact bot_le
    rw [indicator_of_mem ht]
    have hne : ENNReal.ofReal t⁻¹ * ENNReal.ofReal (J t) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have e1 : (ENNReal.ofReal t⁻¹ * ∫⁻ s in Ioo (t / 2) t, F s) * ENNReal.ofReal (J t) =
        ∫⁻ s, (Ioo (t / 2) t).indicator
          (fun s ↦ ENNReal.ofReal t⁻¹ * ENNReal.ofReal (J t) * F s) s := by
      rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul' _ _ hne]
      ring
    rw [e1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun s ↦ ?_
    by_cases hs : s ∈ Ioo (t / 2) t
    swap
    · rw [indicator_of_notMem hs]; exact bot_le
    have hs0 : s ∈ Ioo 0 c := ⟨by linarith [ht.1, hs.1], hs.2.trans ht.2⟩
    have htP : (t, s) ∈ P := ⟨ht.1, ht.2, hs.1, hs.2⟩
    rw [indicator_of_mem hs, hΦ, indicator_of_mem htP]
    have hle : ENNReal.ofReal (J t) ≤ ENNReal.ofReal Λ * ENNReal.ofReal (J s) := by
      rw [← ENNReal.ofReal_mul hΛ]
      exact ENNReal.ofReal_le_ofReal (hJ s hs0 t ht hs.2.le (by linarith [hs.1]))
    calc ENNReal.ofReal t⁻¹ * ENNReal.ofReal (J t) * F s
        ≤ ENNReal.ofReal t⁻¹ * (ENNReal.ofReal Λ * ENNReal.ofReal (J s)) * F s := by gcongr
      _ = ENNReal.ofReal Λ * (ENNReal.ofReal t⁻¹ * G s) := by simp only [hG]; ring
  have step2 : ∫⁻ t, ∫⁻ s, Φ (t, s) ≤ ∫⁻ s in Ioo 0 c, G s := by
    rw [lintegral_lintegral_swap (f := fun t s ↦ Φ (t, s)) hΦm.aemeasurable,
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono fun s ↦ ?_
    by_cases hs : s ∈ Ioo 0 c
    swap
    · have h0 : ∀ t, Φ (t, s) = 0 := fun t ↦ indicator_of_notMem
        (fun hh : (t, s) ∈ P ↦ hs ⟨by linarith [hh.1, hh.2.2.1], hh.2.2.2.trans hh.2.1⟩) _
      simp only [h0, lintegral_zero]
      exact bot_le
    rw [indicator_of_mem hs]
    calc ∫⁻ t, Φ (t, s) ≤ ∫⁻ t, (Ioo s (2 * s)).indicator (fun _ ↦ ENNReal.ofReal s⁻¹ * G s) t := by
          refine lintegral_mono fun t ↦ ?_
          by_cases h : (t, s) ∈ P
          · have ht : t ∈ Ioo s (2 * s) := ⟨h.2.2.2, by linarith [h.2.2.1]⟩
            rw [hΦ, indicator_of_mem h, indicator_of_mem ht]
            have hs0 : 0 < s := hs.1
            exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (inv_anti₀ hs0 ht.1.le)) _
          · rw [hΦ, indicator_of_notMem h]; exact bot_le
      _ = ENNReal.ofReal s⁻¹ * G s * ENNReal.ofReal s := by
          rw [lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo,
            show 2 * s - s = s by ring]
      _ = G s := by
          rw [mul_comm (ENNReal.ofReal s⁻¹), mul_assoc,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hs.1.le), inv_mul_cancel₀ hs.1.ne', ENNReal.ofReal_one, mul_one]
  calc _ ≤ ENNReal.ofReal Λ * ∫⁻ t, ∫⁻ s, Φ (t, s) := step1
    _ ≤ ENNReal.ofReal Λ * ∫⁻ s in Ioo 0 c, G s := by gcongr

/-! ### On the manifold -/

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]

/-- **The Riemannian volume has no atoms.** -/
theorem measure_singleton_eq_zero_of_isRiemannianVolume [CompleteSpace M] [ConnectedSpace M]
    {μ : Measure M} (hμ : IsRiemannianVolume (m + 1) M μ) (x : M) : μ {x} = 0 := by
  have hφ : Measurable (({x} : Set M).indicator (1 : M → ℝ≥0∞)) :=
    measurable_one.indicator (measurableSet_singleton x)
  have hsub : ({x} : Set M) ⊆ eball x (ENNReal.ofReal 1) :=
    singleton_subset_iff.mpr (mem_eball_self (by simp))
  have h1 : μ {x} = ∫⁻ y in eball x (ENNReal.ofReal 1), ({x} : Set M).indicator 1 y ∂μ := by
    rw [setLIntegral_indicator (measurableSet_singleton x), inter_eq_left.mpr hsub]
    simp
  rw [h1, lintegral_eball_eq_lintegral_segInt hμ x hφ 1]
  refine le_antisymm ?_ bot_le
  set S := segInt (𝔼 (m + 1)) x ∩ tangentBall (𝔼 (m + 1)) x 1 with hS
  have hSm : MeasurableSet S :=
    (measurableSet_segInt x).inter (isOpen_tangentBall x 1).measurableSet
  calc ∫⁻ v in S, ENNReal.ofReal √(expGram x v).det *
          ({x} : Set M).indicator 1 (expMap (E := 𝔼 (m + 1)) x v)
      ≤ ∫⁻ v in S, ({0} : Set (𝔼 (m + 1))).indicator (fun _ ↦ ⊤) v := by
        refine setLIntegral_mono' hSm fun v hv ↦ ?_
        by_cases hx : expMap (E := 𝔼 (m + 1)) x v = x
        · have hv0 : v = 0 := by
            have hd := toReal_edist_expMap_of_mem_segDom (segInt_subset_segDom hv.1)
            rw [hx, edist_self, ENNReal.toReal_zero] at hd
            exact (tnorm_eq_zero x).mp hd.symm
          rw [indicator_of_mem (show v ∈ ({0} : Set (𝔼 (m + 1))) from hv0)]
          exact le_top
        · rw [indicator_of_notMem (show expMap (E := 𝔼 (m + 1)) x v ∉ ({x} : Set M) from hx),
            mul_zero]
          exact bot_le
    _ ≤ ∫⁻ v, ({0} : Set (𝔼 (m + 1))).indicator (fun _ ↦ ⊤) v := setLIntegral_le_lintegral _ _
    _ = 0 := by
        rw [lintegral_indicator_const (measurableSet_singleton _), measure_singleton, mul_zero]

/-- **The upper half at a fixed point, unit form.** For `x ∈ B(p, r)` and measurable
`A ⊆ B(p, r)`: `∫_A d(x, y)⁻¹ F_{[½,1]}(x, y) dμ(y) ≤ (2 cosh √(−κ(2r)²))^m ∫_{B(p, 2r)} f dμ`. -/
theorem lintegral_inv_mul_segPartInf_upper_le [CompleteSpace M] [ConnectedSpace M]
    {μ : Measure M} (hμ : IsRiemannianVolume (m + 1) M μ) {κ : ℝ} (hκ : κ ≤ 0)
    (hRic : RicciGE (m + 1) M (m * κ)) {f : M → ℝ≥0∞} (hf : Measurable f) {x p : M}
    (hU : Measurable fun y ↦ segPartInf f (1 / 2) 1 x y) {r : ℝ} (hr : 0 < r)
    (hx : x ∈ Metric.eball p (ENNReal.ofReal r)) {A : Set M} (hA : MeasurableSet A)
    (hAp : A ⊆ Metric.eball p (ENNReal.ofReal r)) :
    ∫⁻ y in A, ENNReal.ofReal ((edist x y).toReal)⁻¹ * segPartInf f (1 / 2) 1 x y ∂μ ≤
      ENNReal.ofReal ((2 * Real.cosh √(-κ * (2 * r) ^ 2)) ^ m) *
        ∫⁻ y in Metric.eball p (ENNReal.ofReal (2 * r)), f y ∂μ := by
  set R := 2 * r with hR
  have hR0 : 0 ≤ R := by positivity
  set Λ := (2 * Real.cosh √(-κ * R ^ 2)) ^ m with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  set B := Metric.eball p (ENNReal.ofReal R) with hB
  set φ : M → ℝ≥0∞ := B.indicator f with hφ
  have hφm : Measurable φ := hf.indicator Metric.isOpen_eball.measurableSet
  set U : M → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal ((edist x y).toReal)⁻¹ * segPartInf f (1 / 2) 1 x y with hUdef
  have hdc : Continuous fun y ↦ (edist x y).toReal :=
    continuous_iff_continuousAt.mpr fun y ↦
      (ENNReal.continuousAt_toReal (edist_ne_top_of_connectedSpace x y)).comp
        ((continuous_const.edist continuous_id).continuousAt)
  have hUm : Measurable U := (hdc.measurable.inv.ennreal_ofReal).mul hU
  set N : (𝔼 (m + 1)) → ℝ := fun v ↦ @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x) _ v with hN
  have hNm : Measurable N := (continuous_tnorm x).measurable
  set ex : (𝔼 (m + 1)) → M := fun v ↦ expMap (E := 𝔼 (m + 1)) x v with hex
  have hexc : Continuous ex := continuous_expMap_fiber x
  set g₀ : (𝔼 (m + 1)) → ℝ≥0∞ := fun v ↦
    ∫⁻ s in Ioo (N v / 2) (N v), φ (ex (s • ((N v)⁻¹ • v))) with hg₀
  have hg₀m : Measurable g₀ := by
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
    simp only [hg₀]
    rw [← lintegral_indicator measurableSet_Ioo]
    rfl
  set g : (𝔼 (m + 1)) → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (N v)⁻¹ * g₀ v with hg
  have hgm : Measurable g := (hNm.inv.ennreal_ofReal).mul hg₀m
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
    show ENNReal.ofReal ((edist x (ex v)).toReal)⁻¹ * segPartInf f (1 / 2) 1 x (ex v) ≤
      ENNReal.ofReal (N v)⁻¹ * g₀ v
    rw [hDt]
    gcongr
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
          exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith [ht.1, hDR])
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
        ENNReal.ofReal Λ * ∫⁻ s in Ioo 0 (truncCutTime x (L θ) R),
          φ (ex (s • L θ)) * ENNReal.ofReal (polarDensity x L θ s) := by
    intro θ
    have hθ : ‖(θ : 𝔼 (m + 1))‖ = 1 := by simp
    set c := truncCutTime x (L θ) R with hc
    have hcR : c ≤ R := truncCutTime_le x (L θ) hR0
    have hJ0 : ∀ t ∈ Ioo 0 c, 0 ≤ polarDensity x L θ t := fun t ht ↦
      polarDensity_nonneg x L θ ht.1.le
    have hJ : ∀ s ∈ Ioo 0 c, ∀ t ∈ Ioo 0 c, s ≤ t → t ≤ 2 * s →
        polarDensity x L θ t ≤ Λ * polarDensity x L θ s := by
      rcases Nat.eq_zero_or_pos m with hm | hm
      · intro s hs t ht _ _
        have h1 : m + 1 = 1 := by omega
        rw [polarDensity_eq_one_of_dim_one' h1 hL hθ ht.1,
          polarDensity_eq_one_of_dim_one' h1 hL hθ hs.1, hΛ, hm, pow_zero, one_mul]
      · obtain ⟨hsn, hanti, -⟩ := polarDensity_comparison hm hRic hL hθ R
        exact fun s hs t ht hst hts ↦ le_mul_of_antitoneOn_div_sn hκ hsn hanti hJ0 hs ht hst hts
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le (ht.2.le.trans hcR) 2)
            (neg_nonneg.mpr hκ))
    have hu : N (L θ) = 1 := (hL.tnorm θ).trans hθ
    have hgeq : ∀ t ∈ Ioo 0 c, g (t • L θ) =
        ENNReal.ofReal t⁻¹ * ∫⁻ s in Ioo (t / 2) t, φ (ex (s • L θ)) := by
      intro t ht
      have hNt : N (t • L θ) = t := tnorm_unit_smul x hu ht.1.le
      show ENNReal.ofReal (N (t • L θ))⁻¹ * ∫⁻ s in Ioo (N (t • L θ) / 2) (N (t • L θ)),
          φ (ex (s • ((N (t • L θ))⁻¹ • (t • L θ)))) = _
      rw [hNt, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul]
    calc ∫⁻ t in Ioo 0 c, g (t • L θ) * ENNReal.ofReal (polarDensity x L θ t)
        = ∫⁻ t in Ioo 0 c, (ENNReal.ofReal t⁻¹ * ∫⁻ s in Ioo (t / 2) t, φ (ex (s • L θ))) *
            ENNReal.ofReal (polarDensity x L θ t) :=
          setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [hgeq t ht]
      _ ≤ _ := lintegral_upper_half_unit_le hΛ0
          (hφm.comp (hexc.comp (continuous_id.smul continuous_const)).measurable)
          (continuous_polarDensity x L θ).measurable hJ
  calc ∫⁻ y in A, U y ∂μ
      = ∫⁻ y in Metric.eball x (ENNReal.ofReal R), A.indicator U y ∂μ := by
        rw [setLIntegral_indicator hA, inter_eq_left.mpr hAx]
    _ = ∫⁻ v in S, ENNReal.ofReal √(expGram x v).det * A.indicator U (ex v) :=
        lintegral_eball_eq_lintegral_segInt hμ x (hUm.indicator hA) R
    _ ≤ ∫⁻ v in S, ENNReal.ofReal √(expGram x v).det * g v :=
        setLIntegral_mono' hSm fun v hv ↦ by
          gcongr
          exact hpt v (segInt_subset_segDom hv.1)
    _ = ∫⁻ θ : sphere (0 : 𝔼 (m + 1)) 1, (∫⁻ t in Ioo 0 (truncCutTime x (L θ) R),
          g (t • L θ) * ENNReal.ofReal (polarDensity x L θ t))
            ∂(volume : Measure (𝔼 (m + 1))).toSphere :=
        lintegral_segInt_eq_polar (Nat.succ_pos m) hL hgm R
    _ ≤ ∫⁻ θ : sphere (0 : 𝔼 (m + 1)) 1, ENNReal.ofReal Λ *
          (∫⁻ s in Ioo 0 (truncCutTime x (L θ) R),
            φ (ex (s • L θ)) * ENNReal.ofReal (polarDensity x L θ s))
            ∂(volume : Measure (𝔼 (m + 1))).toSphere := lintegral_mono hray
    _ = ENNReal.ofReal Λ * ∫⁻ θ : sphere (0 : 𝔼 (m + 1)) 1,
          (∫⁻ s in Ioo 0 (truncCutTime x (L θ) R),
            φ (ex (s • L θ)) * ENNReal.ofReal (polarDensity x L θ s))
            ∂(volume : Measure (𝔼 (m + 1))).toSphere :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal Λ * ∫⁻ v in S, ENNReal.ofReal √(expGram x v).det * φ (ex v) := by
        congr 1
        exact (lintegral_segInt_eq_polar (h := fun v ↦ φ (ex v)) (Nat.succ_pos m) hL
          (hφm.comp hexc.measurable) R).symm
    _ = ENNReal.ofReal Λ * ∫⁻ y in Metric.eball x (ENNReal.ofReal R), φ y ∂μ := by
        congr 1
        exact (lintegral_eball_eq_lintegral_segInt hμ x hφm R).symm
    _ ≤ ENNReal.ofReal Λ * ∫⁻ y in B, f y ∂μ := by
        refine mul_le_mul_right ?_ _
        calc ∫⁻ y in Metric.eball x (ENNReal.ofReal R), φ y ∂μ ≤ ∫⁻ y, φ y ∂μ :=
              setLIntegral_le_lintegral _ _
          _ = ∫⁻ y in B, f y ∂μ := lintegral_indicator Metric.isOpen_eball.measurableSet _

/-- **The segment inequality on balls, unit form** (`f` lower semicontinuous, `A₁, A₂ ⊆ B_r(p)`,
`M` complete and connected, `Ric ≥ mκ`, `κ ≤ 0`):
`∫_{A₁ × A₂} ∫_0^1 f(c(t)) dt ≤ (2 cosh √(−κ(2r)²))^m (μA₁ + μA₂) ∫_{B_{2r}(p)} f`. -/
theorem segment_inequality_unit [CompleteSpace M] [ConnectedSpace M]
    {μ : Measure M} (hμ : IsRiemannianVolume (m + 1) M μ) {κ : ℝ} (hκ : κ ≤ 0)
    (hRic : RicciGE (m + 1) M (m * κ)) {f : M → ℝ≥0∞} (hf : LowerSemicontinuous f) (p : M)
    {r : ℝ} (hr : 0 < r) {A₁ A₂ : Set M} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
    (h₁ : A₁ ⊆ Metric.eball p (ENNReal.ofReal r)) (h₂ : A₂ ⊆ Metric.eball p (ENNReal.ofReal r)) :
    ∫⁻ z in A₁ ×ˢ A₂, segUnitIntegral f z.1 z.2 ∂(μ.prod μ) ≤
      ENNReal.ofReal ((2 * Real.cosh √(-κ * (2 * r) ^ 2)) ^ m) * (μ A₁ + μ A₂) *
        ∫⁻ y in Metric.eball p (ENNReal.ofReal (2 * r)), f y ∂μ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 (m + 1)) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have : SFinite μ := inferInstance
  have hK : ∀ (x : M) (R : ℝ≥0∞), R ≠ ⊤ → IsCompact (closedEBall x R) := fun x _ hR ↦
    isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) x hR
  have hfm : Measurable f := hf.measurable
  set Dinv : M × M → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ((edist z.1 z.2).toReal)⁻¹ with hDinv
  have hDm : Measurable Dinv := by
    have hc : Continuous fun z : M × M ↦ (edist z.1 z.2).toReal :=
      continuous_iff_continuousAt.mpr fun z ↦
        ContinuousAt.comp (g := ENNReal.toReal) (f := fun z : M × M ↦ edist z.1 z.2)
          (ENNReal.continuousAt_toReal (edist_ne_top_of_connectedSpace z.1 z.2))
          (continuous_fst.edist continuous_snd).continuousAt
    exact hc.measurable.inv.ennreal_ofReal
  set Up : M × M → ℝ≥0∞ := fun z ↦ segPartInf f (1 / 2) 1 z.1 z.2 with hUpdef
  set Lo : M × M → ℝ≥0∞ := fun z ↦ segPartInf f 0 (1 / 2) z.1 z.2 with hLodef
  set F : M × M → ℝ≥0∞ := fun z ↦ segmentIntegral f z.1 z.2 with hFdef
  have hUp : Measurable Up :=
    (lowerSemicontinuous_segPartInf hK hf (by norm_num) le_rfl).measurable
  have hLo : Measurable Lo :=
    (lowerSemicontinuous_segPartInf hK hf le_rfl (by norm_num)).measurable
  have hF : Measurable F := by
    have e : F = fun z ↦ segPartInf f 0 1 z.1 z.2 :=
      funext fun z ↦ segmentIntegral_eq_segPartInf f _ _
    rw [e]
    exact (lowerSemicontinuous_segPartInf hK hf le_rfl le_rfl).measurable
  -- `F ≤ F_low + F_up` almost everywhere (source argument)
  have hbadm : MeasurableSet {z : M × M | ¬ F z ≤ Lo z + Up z} := by
    simp only [not_le]
    exact measurableSet_lt (hLo.add hUp) hF
  have hbad0 : (μ.prod μ) {z : M × M | ¬ F z ≤ Lo z + Up z} = 0 := by
    rw [Measure.prod_apply hbadm]
    have hzero : ∀ x : M, μ (Prod.mk x ⁻¹' {z : M × M | ¬ F z ≤ Lo z + Up z}) = 0 := by
      intro x
      refine measure_mono_null (fun y hy ↦ ?_) (measure_compl_expMap_segInt hμ x)
      rintro ⟨v, hv, rfl⟩
      exact hy (segmentIntegral_le_add_of_mem_segInt f hv)
    simp only [hzero, lintegral_zero]
  have hdiag0 : (μ.prod μ) (diagonal M) = 0 := by
    rw [Measure.prod_apply measurableSet_diagonal]
    have : ∀ x : M, μ (Prod.mk x ⁻¹' diagonal M) = 0 := fun x ↦ by
      have e : Prod.mk x ⁻¹' diagonal M = {x} := by
        ext y; simp [diagonal, eq_comm]
      rw [e]
      exact measure_singleton_eq_zero_of_isRiemannianVolume hμ x
    simp only [this, lintegral_zero]
  have hae : ∀ᵐ z ∂(μ.prod μ), segUnitIntegral f z.1 z.2 ≤ Dinv z * Lo z + Dinv z * Up z := by
    have hnull : (μ.prod μ) ({z : M × M | ¬ F z ≤ Lo z + Up z} ∪ diagonal M) = 0 :=
      measure_union_null hbad0 hdiag0
    refine measure_mono_null (fun z hz ↦ ?_) hnull
    by_contra hcon
    simp only [mem_union, not_or, mem_diagonal_iff] at hcon
    obtain ⟨hFz, hne⟩ := hcon
    have hFz' : F z ≤ Lo z + Up z := by
      by_contra h
      exact hFz h
    have hD : 0 < (edist z.1 z.2).toReal :=
      ENNReal.toReal_pos (edist_pos.mpr hne).ne' (edist_ne_top_of_connectedSpace _ _)
    refine hz ?_
    show segUnitPart f 0 1 z.1 z.2 ≤ Dinv z * Lo z + Dinv z * Up z
    rw [segUnitPart_eq f 0 1 hD, ← mul_add, ← segmentIntegral_eq_segPartInf]
    exact mul_le_mul_right hFz' _
  -- the upper half, integrated
  set C := ENNReal.ofReal ((2 * Real.cosh √(-κ * (2 * r) ^ 2)) ^ m) with hC
  set I := ∫⁻ y in Metric.eball p (ENNReal.ofReal (2 * r)), f y ∂μ with hI
  set Up' : M × M → ℝ≥0∞ := fun z ↦ Dinv z * Up z with hUp'
  have hUp'm : Measurable Up' := hDm.mul hUp
  have hslice : ∀ {B₁ B₂ : Set M}, MeasurableSet B₁ → MeasurableSet B₂ →
      B₁ ⊆ Metric.eball p (ENNReal.ofReal r) → B₂ ⊆ Metric.eball p (ENNReal.ofReal r) →
      ∫⁻ z, Up' z ∂((μ.restrict B₁).prod (μ.restrict B₂)) ≤ C * I * μ B₁ := by
    intro B₁ B₂ hB₁ hB₂ hB₁p hB₂p
    rw [lintegral_prod _ hUp'm.aemeasurable]
    calc ∫⁻ x in B₁, ∫⁻ y in B₂, Up' (x, y) ∂μ ∂μ ≤ ∫⁻ _ in B₁, C * I ∂μ := by
          refine setLIntegral_mono' hB₁ fun x hx ↦ ?_
          have hUx : Measurable fun y ↦ segPartInf f (1 / 2) 1 x y :=
            hUp.comp (measurable_prodMk_left (m := inferInstance))
          exact lintegral_inv_mul_segPartInf_upper_le (μ := μ) hμ hκ hRic hfm hUx hr (hB₁p hx)
            hB₂ hB₂p
      _ = C * I * μ B₁ := setLIntegral_const _ _
  have hswap : ∀ z : M × M, Dinv z * Lo z ≤ Up' z.swap := fun z ↦ by
    simp only [hUp', hDinv, Prod.fst_swap, Prod.snd_swap, edist_comm z.2 z.1]
    exact mul_le_mul_right (segPartInf_lower_le f z.1 z.2) _
  calc ∫⁻ z in A₁ ×ˢ A₂, segUnitIntegral f z.1 z.2 ∂(μ.prod μ)
      ≤ ∫⁻ z in A₁ ×ˢ A₂, Dinv z * Lo z + Up' z ∂(μ.prod μ) :=
        lintegral_mono_ae (ae_restrict_of_ae hae)
    _ = (∫⁻ z in A₁ ×ˢ A₂, Dinv z * Lo z ∂(μ.prod μ)) + ∫⁻ z in A₁ ×ˢ A₂, Up' z ∂(μ.prod μ) :=
      lintegral_add_left (hDm.mul hLo) _
    _ ≤ (∫⁻ z in A₁ ×ˢ A₂, Up' z.swap ∂(μ.prod μ)) + ∫⁻ z in A₁ ×ˢ A₂, Up' z ∂(μ.prod μ) := by
      gcongr with z
      exact hswap z
    _ = (∫⁻ z, Up' z ∂((μ.restrict A₂).prod (μ.restrict A₁))) +
          ∫⁻ z, Up' z ∂((μ.restrict A₁).prod (μ.restrict A₂)) := by
      rw [← Measure.prod_restrict, lintegral_prod_swap Up']
    _ ≤ C * I * μ A₂ + C * I * μ A₁ := add_le_add (hslice hA₂ hA₁ h₂ h₁) (hslice hA₁ hA₂ h₁ h₂)
    _ = C * (μ A₁ + μ A₂) * I := by ring


/-- **Theorem 14.2 (1), slice form** (`M` connected): for every `x`, `μ`-almost every `y` is
joined to `x` by a unique unit-speed minimizing segment (up to its values on `[0, d(x, y)]`). -/
theorem ae_existsUnique_unitSegment [CompleteSpace M] [ConnectedSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume (m + 1) M μ) (x : M) :
    ∀ᵐ y ∂μ, ∃ γ : ℝ → M, IsUnitSegment x y γ ∧
      ∀ γ' : ℝ → M, IsUnitSegment x y γ' → EqOn γ' γ (Icc 0 (edist x y).toReal) := by
  refine measure_mono_null (fun y hy ↦ ?_) (measure_compl_expMap_segInt hμ x)
  show ¬ ∃ v ∈ segInt (𝔼 (m + 1)) x, expMap (E := 𝔼 (m + 1)) x v = y
  rintro ⟨v, hv, rfl⟩
  apply hy
  have hdom := segInt_subset_segDom hv
  refine ⟨_, isUnitSegment_expMap hdom, fun γ' hγ' ↦ ?_⟩
  have hDt := toReal_edist_expMap_of_mem_segDom hdom
  rcases (tnorm_nonneg x v).lt_or_eq with hD | hD
  · intro t ht
    obtain ⟨h0, h1, h2⟩ := hγ'
    rw [hDt] at h1 h2 ht
    exact eqOn_expMap_of_mem_segInt hv hD h0 h2 h1 t ht
  · intro t ht
    rw [hDt, ← hD] at ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    rw [hγ'.1]
    exact (expMap_zero_smul (E := 𝔼 (m + 1)) x _).symm

/-- The constant of Theorem 14.2 (7): `C(n, kD²) = (2 cosh √(−16 kD²))^{n − 1}` (`n = m + 1`);
for `k = 0` it is `2^{n − 1}`, which depends only on `n`. -/
def segPrintedConst (m : ℕ) (a : ℝ) : ℝ := (2 * Real.cosh √(-16 * a)) ^ m

theorem segPrintedConst_pos (m : ℕ) (a : ℝ) : 0 < segPrintedConst m a := by
  unfold segPrintedConst
  have := Real.cosh_pos √(-16 * a)
  positivity

/-- **Theorem 14.2 (7) (segment inequality, Cheeger–Colding), `[0, 1]` parametrization**
(lecture notes pp. 82–83; `M` connected). Let `M^{m+1}` be complete and connected
with `Ric ≥ m k`, `k ≤ 0`, `μ` the Riemannian volume, `f : M → [0, ∞]` measurable, `A, B ⊆ W`
measurable, `diam W ≤ D`, and assume that for `(μ ⊗ μ)`-a.e. `(x, y) ∈ A × B` every minimizing
segment `c_{x,y} : [0, 1] → M` stays in `W`. Then
`∫_{A × B} ∫_0^1 f(c_{x,y}(t)) dt ≤ C(n, kD²)(μ(A) + μ(B)) ∫_W f`. -/
theorem segment_inequality_printed [CompleteSpace M] [ConnectedSpace M]
    {μ : Measure M} (hμ : IsRiemannianVolume (m + 1) M μ) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE (m + 1) M (m * k)) {f : M → ℝ≥0∞} (hf : Measurable f)
    {A B W : Set M} (hA : MeasurableSet A) (hB : MeasurableSet B) (hW : MeasurableSet W)
    (hAW : A ⊆ W) (hBW : B ⊆ W) {D : ℝ} (hdiam : ediam W ≤ ENNReal.ofReal D)
    (hseg : ∀ᵐ z ∂(μ.prod μ), z ∈ A ×ˢ B → ∀ γ, IsUnitSegment z.1 z.2 γ →
      ∀ t ∈ Icc (0 : ℝ) 1, γ (t * (edist z.1 z.2).toReal) ∈ W) :
    ∫⁻ z in A ×ˢ B, segUnitIntegral f z.1 z.2 ∂(μ.prod μ) ≤
      ENNReal.ofReal (segPrintedConst m (k * D ^ 2)) * (μ A + μ B) * ∫⁻ y in W, f y ∂μ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 (m + 1)) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set K := ENNReal.ofReal (segPrintedConst m (k * D ^ 2)) * (μ A + μ B) with hKdef
  -- degenerate cases: `μ A = 0` or `μ B = 0`
  by_cases hAB : μ A = 0 ∨ μ B = 0
  · have h0 : (μ.prod μ) (A ×ˢ B) = 0 := by
      rw [Measure.prod_prod]
      rcases hAB with h | h <;> simp [h]
    rw [Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]
    exact bot_le
  push Not at hAB
  obtain ⟨hA0, hB0⟩ := hAB
  obtain ⟨p, hpA⟩ := nonempty_of_measure_ne_zero hA0
  have hpW : p ∈ W := hAW hpA
  -- `D > 0`: otherwise `W` is a single point, of measure zero
  have hD : 0 < D := by
    by_contra hD
    push Not at hD
    have hsub : A ⊆ {p} := fun y hy ↦ by
      have h1 : edist y p ≤ ediam W := edist_le_ediam_of_mem (hAW hy) hpW
      rw [ENNReal.ofReal_of_nonpos hD] at hdiam
      exact edist_eq_zero.mp (le_antisymm (h1.trans hdiam) bot_le)
    exact hA0 (measure_mono_null hsub (measure_singleton_eq_zero_of_isRiemannianVolume hμ p))
  set r := 2 * D with hr
  have hr0 : 0 < r := by positivity
  have hWr : W ⊆ eball p (ENNReal.ofReal r) := fun w hw ↦ by
    rw [mem_eball]
    calc edist w p ≤ ediam W := edist_le_ediam_of_mem hw hpW
      _ ≤ ENNReal.ofReal D := hdiam
      _ < ENNReal.ofReal r := (ENNReal.ofReal_lt_ofReal_iff hr0).mpr (by linarith)
  have hconst : (2 * Real.cosh √(-k * (2 * r) ^ 2)) ^ m = segPrintedConst m (k * D ^ 2) := by
    unfold segPrintedConst
    rw [show -k * (2 * r) ^ 2 = -16 * (k * D ^ 2) by rw [hr]; ring]
  -- finiteness of `μ A`, `μ B`
  have hfin : μ (closedEBall p (ENNReal.ofReal r)) < ⊤ :=
    (isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) p
      ENNReal.ofReal_ne_top).measure_lt_top
  have hAfin : μ A < ⊤ :=
    (measure_mono ((hAW.trans hWr).trans eball_subset_closedEBall)).trans_lt hfin
  have hBfin : μ B < ⊤ :=
    (measure_mono ((hBW.trans hWr).trans eball_subset_closedEBall)).trans_lt hfin
  have hKtop : K ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hAfin.ne, hBfin.ne⟩)
  have hK0 : K ≠ 0 := by
    refine mul_ne_zero ?_ (by simp [hA0])
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact segPrintedConst_pos m _
  -- approximation of `1_W f` from above by lower semicontinuous functions
  have hε : ∀ ε : ℝ≥0∞, ε ≠ 0 →
      ∫⁻ z in A ×ˢ B, segUnitIntegral f z.1 z.2 ∂(μ.prod μ) ≤
        K * ((∫⁻ y in W, f y ∂μ) + ε) := by
    intro ε hε0
    obtain ⟨g, hfg, hg, hgint⟩ :=
      exists_le_lowerSemicontinuous_lintegral_ge μ (W.indicator f) (hf.indicator hW) hε0
    rw [lintegral_indicator hW] at hgint
    have hmono : ∫⁻ z in A ×ˢ B, segUnitIntegral f z.1 z.2 ∂(μ.prod μ) ≤
        ∫⁻ z in A ×ˢ B, segUnitIntegral g z.1 z.2 ∂(μ.prod μ) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae (s := A ×ˢ B) hseg, ae_restrict_mem (hA.prod hB)]
        with z h1 h2
      refine segUnitPart_mono fun γ hγ t ht ↦ ?_
      have hmem := h1 h2 γ hγ t (Ioo_subset_Icc_self ht)
      calc f (γ (t * (edist z.1 z.2).toReal))
          = W.indicator f (γ (t * (edist z.1 z.2).toReal)) := (indicator_of_mem hmem f).symm
        _ ≤ g (γ (t * (edist z.1 z.2).toReal)) := hfg _
    have hseg' := segment_inequality_unit hμ hk hRic hg p hr0 hA hB (hAW.trans hWr)
      (hBW.trans hWr)
    rw [hconst] at hseg'
    calc ∫⁻ z in A ×ˢ B, segUnitIntegral f z.1 z.2 ∂(μ.prod μ)
        ≤ ∫⁻ z in A ×ˢ B, segUnitIntegral g z.1 z.2 ∂(μ.prod μ) := hmono
      _ ≤ K * ∫⁻ y in eball p (ENNReal.ofReal (2 * r)), g y ∂μ := hseg'
      _ ≤ K * ∫⁻ y, g y ∂μ := mul_le_mul_right (setLIntegral_le_lintegral _ _) _
      _ ≤ K * ((∫⁻ y in W, f y ∂μ) + ε) := by gcongr
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hδK : (δ : ℝ≥0∞) / K ≠ 0 :=
    ENNReal.div_ne_zero.mpr ⟨by exact_mod_cast hδ.ne', hKtop⟩
  refine (hε _ hδK).trans (le_of_eq ?_)
  rw [mul_add, ENNReal.mul_div_cancel hK0 hKtop]

end RicciGeometry
