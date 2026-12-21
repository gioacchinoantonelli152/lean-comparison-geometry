module

public import RicciGeometry.Comparison.Doubling
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# A local Faber–Krahn inequality from doubling and a double-integral Poincaré inequality

Supporting lemmas for the local Sobolev inequality used in the Moser iteration (lecture notes,
§14–15; the route authorized for Theorem 15.14 / the mean-value inequality: doubling + Poincaré ⇒
Sobolev ⇒ Moser). The carrier is an abstract second-countable extended metric space `X` with an
s-finite Borel measure `μ`; balls are `B_t(x) = eball x (ENNReal.ofReal t)`.

* `lintegral_avg_abs_sub_le`: if `μ` is doubling (constant `D`) at the radii `t ≤ 4s` and the
  double-integral Poincaré inequality
  `∫_{B_{2s}(z)} ∫_{B_{2s}(z)} |w(x) − w(y)| ≤ P (2s) |B_{2s}(z)| ∫_{B_{4s}(z)} g` holds for every
  `z`, then `∫_X ⨍_{B_s(x)} |w(x) − w(y)| dy dx ≤ D⁶ P (2s) ∫_X g` (an averaging argument over the
  centres `z`, with Tonelli; no covering lemma).
* `lintegral_le_avg_add`: `∫ w ≤ ∫ ⨍_{B_s(x)} |w(x) − w(y)| + μ(Ω) m⁻¹ ∫ w` for `w ≥ 0`
  vanishing off `Ω` with `μ(B_s(x)) ≥ m` on `Ω`.
* `measure_eball_le_rpow_mul`: doubling at the radii `t ≤ 2R` gives
  `μ(B_{2R}(x)) ≤ D (2R/s)^ν μ(B_s(x))`, `ν = log₂ D`, for `0 < s ≤ R`.
* `toReal_lintegral_le_fk` (**local Faber–Krahn inequality**, `L¹` form): if `w ≥ 0` vanishes off
  `Ω ⊆ B_R(p)`, then `∫ w ≤ K (μ(Ω)/μ(B_R(p)))^{1/ν} (R ∫ g + ∫ w)`, `K = fkConst D P`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal

namespace RicciGeometry

/-- `a⁻¹ ≤ c b⁻¹` from `b ≤ c a` (extended nonnegative reals). -/
theorem ennreal_inv_le_mul_inv {a b c : ℝ≥0∞} (h : b ≤ c * a) (hc0 : c ≠ 0) (hct : c ≠ ⊤) :
    a⁻¹ ≤ c * b⁻¹ := by
  rcases eq_or_ne b 0 with hb | hb
  · rw [hb, ENNReal.inv_zero, ENNReal.mul_top hc0]
    exact le_top
  have e : a⁻¹ = c * (c * a)⁻¹ := by
    rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl hct), ← mul_assoc, ENNReal.mul_inv_cancel hc0 hct,
      one_mul]
  rw [e]
  gcongr

section Abstract

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} [SFinite μ]

omit [SFinite μ] in
theorem measurableSet_edist_lt (t : ℝ≥0∞) : MeasurableSet {q : X × X | edist q.1 q.2 < t} :=
  measurableSet_lt measurable_edist measurable_const

/-- The volume of the ball `B_t(z)` is a measurable function of the centre. -/
theorem measurable_measure_eball (t : ℝ≥0∞) : Measurable fun z : X ↦ μ (eball z t) := by
  have hs : MeasurableSet {q : X × X | edist q.2 q.1 < t} :=
    measurableSet_lt (measurable_edist.comp measurable_swap) measurable_const
  exact measurable_measure_prodMk_left (ν := μ) hs

omit [SecondCountableTopology X] [SFinite μ] in
theorem lintegral_eball_eq_indicator (z : X) (t : ℝ≥0∞) (f : X → ℝ≥0∞) :
    ∫⁻ y in eball z t, f y ∂μ = ∫⁻ y, (eball z t).indicator f y ∂μ :=
  (lintegral_indicator measurableSet_eball f).symm

/-- The double integral `G(x, z) = ∫_{B_t(z)} |w(x) − w(y)| dy` is jointly measurable. -/
theorem measurable_lintegral_eball_abs_sub {w : X → ℝ} (hw : Continuous w) (t : ℝ≥0∞) :
    Measurable fun q : X × X ↦
      ∫⁻ y, (eball q.2 t).indicator (fun y ↦ ENNReal.ofReal |w q.1 - w y|) y ∂μ := by
  have hS : MeasurableSet {p : (X × X) × X | edist p.2 p.1.2 < t} :=
    measurableSet_lt (measurable_edist.comp (measurable_snd.prodMk
      (measurable_snd.comp measurable_fst))) measurable_const
  have hF : Measurable fun p : (X × X) × X ↦ ENNReal.ofReal |w p.1.1 - w p.2| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ((hw.measurable.comp (measurable_fst.comp measurable_fst)).sub
        (hw.measurable.comp measurable_snd)))
  exact (hF.indicator hS).lintegral_prod_right'

/-- **Averaged Poincaré inequality** (no covering): under doubling at the radii `t ≤ 4s` and the
double-integral Poincaré inequality at radius `2s`,
`∫_X μ(B_s(x))⁻¹ ∫_{B_s(x)} |w(x) − w(y)| dy dx ≤ D⁶ P (2s) ∫_X g`. -/
theorem lintegral_avg_abs_sub_le {w : X → ℝ} (hw : Continuous w) {g : X → ℝ≥0∞}
    (hg : Measurable g) {D : ℝ≥0∞} (hD0 : D ≠ 0) (hDt : D ≠ ⊤) {P s : ℝ} (hs : 0 < s)
    (hdbl : ∀ x : X, ∀ t : ℝ, 0 < t → t ≤ 4 * s →
      μ (eball x (ENNReal.ofReal (2 * t))) ≤ D * μ (eball x (ENNReal.ofReal t)))
    (hpos : ∀ x : X, ∀ t : ℝ, 0 < t → 0 < μ (eball x (ENNReal.ofReal t)))
    (hfin : ∀ x : X, ∀ t : ℝ, μ (eball x (ENNReal.ofReal t)) ≠ ⊤)
    (hpoinc : ∀ z : X, ∫⁻ x in eball z (ENNReal.ofReal (2 * s)),
        ∫⁻ y in eball z (ENNReal.ofReal (2 * s)), ENNReal.ofReal |w x - w y| ∂μ ∂μ ≤
      ENNReal.ofReal (P * (2 * s)) * μ (eball z (ENNReal.ofReal (2 * s))) *
        ∫⁻ y in eball z (ENNReal.ofReal (2 * (2 * s))), g y ∂μ) :
    ∫⁻ x, (μ (eball x (ENNReal.ofReal s)))⁻¹ *
        ∫⁻ y in eball x (ENNReal.ofReal s), ENNReal.ofReal |w x - w y| ∂μ ∂μ ≤
      D ^ 6 * ENNReal.ofReal (P * (2 * s)) * ∫⁻ y, g y ∂μ := by
  set c := ENNReal.ofReal (P * (2 * s)) with hc
  set V₂ : X → ℝ≥0∞ := fun z ↦ μ (eball z (ENNReal.ofReal (2 * s))) with hV₂
  have hV₂m : Measurable V₂ := measurable_measure_eball _
  have hV₂0 : ∀ z, V₂ z ≠ 0 := fun z ↦ (hpos z (2 * s) (by positivity)).ne'
  have hV₂t : ∀ z, V₂ z ≠ ⊤ := fun z ↦ hfin z _
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero _ hD0
  have hD2t : D ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hDt
  -- volume comparisons
  have hdblA : ∀ x : X, μ (eball x (ENNReal.ofReal (4 * s))) ≤
      D ^ 2 * μ (eball x (ENNReal.ofReal s)) := fun x ↦ by
    have h1 := hdbl x (2 * s) (by positivity) (by linarith)
    have h2 := hdbl x s hs (by linarith)
    rw [show 2 * (2 * s) = 4 * s by ring] at h1
    calc μ (eball x (ENNReal.ofReal (4 * s))) ≤ D * μ (eball x (ENNReal.ofReal (2 * s))) := h1
      _ ≤ D * (D * μ (eball x (ENNReal.ofReal s))) := by gcongr
      _ = D ^ 2 * μ (eball x (ENNReal.ofReal s)) := by ring
  have hdblB : ∀ z : X, μ (eball z (ENNReal.ofReal (8 * s))) ≤ D ^ 2 * V₂ z := fun z ↦ by
    have h1 := hdbl z (4 * s) (by positivity) le_rfl
    have h2 := hdbl z (2 * s) (by positivity) (by linarith)
    rw [show 2 * (4 * s) = 8 * s by ring] at h1
    rw [show 2 * (2 * s) = 4 * s by ring] at h2
    calc μ (eball z (ENNReal.ofReal (8 * s))) ≤ D * μ (eball z (ENNReal.ofReal (4 * s))) := h1
      _ ≤ D * (D * V₂ z) := by gcongr
      _ = D ^ 2 * V₂ z := by ring
  -- the kernel
  set G : X × X → ℝ≥0∞ := fun q ↦
    ∫⁻ y, (eball q.2 (ENNReal.ofReal (2 * s))).indicator (fun y ↦ ENNReal.ofReal |w q.1 - w y|) y
      ∂μ with hG
  have hGm : Measurable G := measurable_lintegral_eball_abs_sub hw _
  set S2 := {q : X × X | edist q.1 q.2 < ENNReal.ofReal (2 * s)} with hS2
  set Φ : X × X → ℝ≥0∞ := fun q ↦ D ^ 4 * ((V₂ q.2)⁻¹ * ((V₂ q.2)⁻¹ * G q)) with hΦ
  have hΦm : Measurable Φ :=
    ((hV₂m.comp measurable_snd).inv.mul ((hV₂m.comp measurable_snd).inv.mul hGm)).const_mul _
  set K : X → X → ℝ≥0∞ := fun x z ↦ S2.indicator Φ (x, z) with hK
  have hKm : AEMeasurable (Function.uncurry K) (μ.prod μ) :=
    (hΦm.indicator (measurableSet_edist_lt _)).aemeasurable
  -- step A: pointwise bound
  have hA : ∀ x : X, (μ (eball x (ENNReal.ofReal s)))⁻¹ *
      ∫⁻ y in eball x (ENNReal.ofReal s), ENNReal.ofReal |w x - w y| ∂μ ≤ ∫⁻ z, K x z ∂μ := by
    intro x
    set V := μ (eball x (ENNReal.ofReal s)) with hV
    set F := ∫⁻ y in eball x (ENNReal.ofReal s), ENNReal.ofReal |w x - w y| ∂μ with hF
    have hV0 : V ≠ 0 := (hpos x s hs).ne'
    have hVt : V ≠ ⊤ := hfin x s
    have e : V⁻¹ * F = ∫⁻ _z in eball x (ENNReal.ofReal s), V⁻¹ * (V⁻¹ * F) ∂μ := by
      rw [setLIntegral_const, ← hV, show V⁻¹ * (V⁻¹ * F) * V = V⁻¹ * F * (V⁻¹ * V) by ring,
        ENNReal.inv_mul_cancel hV0 hVt, mul_one]
    rw [e]
    refine (setLIntegral_mono' measurableSet_eball fun z hz ↦ ?_).trans
      (setLIntegral_le_lintegral _ _)
    have hxz : (x, z) ∈ S2 := by
      show edist x z < ENNReal.ofReal (2 * s)
      rw [mem_eball] at hz
      calc edist x z = edist z x := edist_comm _ _
        _ < ENNReal.ofReal s := hz
        _ ≤ ENNReal.ofReal (2 * s) := ENNReal.ofReal_le_ofReal (by linarith)
    simp only [hK, indicator_of_mem hxz, hΦ]
    have hsub : eball x (ENNReal.ofReal s) ⊆ eball z (ENNReal.ofReal (2 * s)) :=
      eball_ofReal_subset_of_edist_lt hs.le hs.le (by rw [edist_comm]; exact hz) (by linarith)
    have hFG : F ≤ G (x, z) := by
      rw [hF, hG, lintegral_eball_eq_indicator]
      exact lintegral_mono fun y ↦ indicator_le_indicator_of_subset hsub (fun _ ↦ zero_le) y
    have hsub2 : eball z (ENNReal.ofReal (2 * s)) ⊆ eball x (ENNReal.ofReal (4 * s)) :=
      eball_ofReal_subset_of_edist_lt (by positivity) hs.le hz (by linarith)
    have hVV : V₂ z ≤ D ^ 2 * V := (measure_mono hsub2).trans (hdblA x)
    have hinv : V⁻¹ ≤ D ^ 2 * (V₂ z)⁻¹ := ennreal_inv_le_mul_inv hVV hD2 hD2t
    calc V⁻¹ * (V⁻¹ * F) ≤ (D ^ 2 * (V₂ z)⁻¹) * ((D ^ 2 * (V₂ z)⁻¹) * G (x, z)) := by
          gcongr
      _ = D ^ 4 * ((V₂ z)⁻¹ * ((V₂ z)⁻¹ * G (x, z))) := by ring
  -- step C: inner bound
  have hC : ∀ z : X, ∫⁻ x, K x z ∂μ ≤
      D ^ 4 * c * ((V₂ z)⁻¹ * ∫⁻ y in eball z (ENNReal.ofReal (2 * (2 * s))), g y ∂μ) := by
    intro z
    have e : ∀ x, K x z = (eball z (ENNReal.ofReal (2 * s))).indicator
        (fun x ↦ D ^ 4 * ((V₂ z)⁻¹ * ((V₂ z)⁻¹ * G (x, z)))) x := fun x ↦ rfl
    simp_rw [e]
    rw [lintegral_indicator measurableSet_eball]
    have hinv0 : (V₂ z)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (hV₂0 z)
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hDt),
      lintegral_const_mul' _ _ hinv0, lintegral_const_mul' _ _ hinv0]
    have hGx : ∀ x, G (x, z) = ∫⁻ y in eball z (ENNReal.ofReal (2 * s)),
        ENNReal.ofReal |w x - w y| ∂μ := fun x ↦ (lintegral_eball_eq_indicator _ _ _).symm
    simp_rw [hGx]
    have hp := hpoinc z
    calc D ^ 4 * ((V₂ z)⁻¹ * ((V₂ z)⁻¹ * ∫⁻ x in eball z (ENNReal.ofReal (2 * s)),
          ∫⁻ y in eball z (ENNReal.ofReal (2 * s)), ENNReal.ofReal |w x - w y| ∂μ ∂μ))
        ≤ D ^ 4 * ((V₂ z)⁻¹ * ((V₂ z)⁻¹ * (c * V₂ z *
          ∫⁻ y in eball z (ENNReal.ofReal (2 * (2 * s))), g y ∂μ))) := by gcongr
      _ = D ^ 4 * c * (((V₂ z)⁻¹ * V₂ z) * ((V₂ z)⁻¹ *
          ∫⁻ y in eball z (ENNReal.ofReal (2 * (2 * s))), g y ∂μ)) := by ring
      _ = D ^ 4 * c * ((V₂ z)⁻¹ * ∫⁻ y in eball z (ENNReal.ofReal (2 * (2 * s))), g y ∂μ) := by
          rw [ENNReal.inv_mul_cancel (hV₂0 z) (hV₂t z), one_mul]
  -- step D: the outer integral of the inner bound
  have hDstep : ∫⁻ z, (V₂ z)⁻¹ * ∫⁻ y in eball z (ENNReal.ofReal (2 * (2 * s))), g y ∂μ ∂μ ≤
      D ^ 2 * ∫⁻ y, g y ∂μ := by
    set S4 := {q : X × X | edist q.1 q.2 < ENNReal.ofReal (2 * (2 * s))} with hS4
    set L : X → X → ℝ≥0∞ := fun z u ↦ (V₂ z)⁻¹ * S4.indicator (fun q ↦ g q.1) (u, z) with hL
    have hLm : AEMeasurable (Function.uncurry L) (μ.prod μ) :=
      ((hV₂m.comp measurable_fst).inv.mul (((hg.comp measurable_fst).indicator
        (measurableSet_edist_lt _)).comp measurable_swap)).aemeasurable
    have e1 : ∀ z, (V₂ z)⁻¹ * ∫⁻ y in eball z (ENNReal.ofReal (2 * (2 * s))), g y ∂μ =
        ∫⁻ u, L z u ∂μ := by
      intro z
      rw [lintegral_eball_eq_indicator, ← lintegral_const_mul' _ _
        (ENNReal.inv_ne_top.2 (hV₂0 z))]
      rfl
    simp_rw [e1]
    rw [lintegral_lintegral_swap hLm, ← lintegral_const_mul' _ _ hD2t]
    refine lintegral_mono fun u ↦ ?_
    set V₄ := μ (eball u (ENNReal.ofReal (2 * (2 * s)))) with hV₄
    have hV₄0 : V₄ ≠ 0 := (hpos u _ (by positivity)).ne'
    have hV₄t : V₄ ≠ ⊤ := hfin u _
    have hpt : ∀ z, L z u ≤ (eball u (ENNReal.ofReal (2 * (2 * s)))).indicator
        (fun _ ↦ D ^ 2 * V₄⁻¹ * g u) z := by
      intro z
      by_cases hz : (u, z) ∈ S4
      · have hz' : z ∈ eball u (ENNReal.ofReal (2 * (2 * s))) := by
          rw [mem_eball, edist_comm]; exact hz
        simp only [hL, indicator_of_mem hz, indicator_of_mem hz']
        have hsub : eball u (ENNReal.ofReal (2 * (2 * s))) ⊆ eball z (ENNReal.ofReal (8 * s)) :=
          eball_ofReal_subset_of_edist_lt (by positivity) (by positivity) hz (by linarith)
        have hle : V₄ ≤ D ^ 2 * V₂ z := (measure_mono hsub).trans (hdblB z)
        have hinv : (V₂ z)⁻¹ ≤ D ^ 2 * V₄⁻¹ := ennreal_inv_le_mul_inv hle hD2 hD2t
        gcongr
      · simp only [hL, indicator_of_notMem hz, mul_zero]
        exact zero_le
    refine (lintegral_mono hpt).trans (le_of_eq ?_)
    rw [lintegral_indicator_const measurableSet_eball, ← hV₄]
    calc D ^ 2 * V₄⁻¹ * g u * V₄ = D ^ 2 * g u * (V₄⁻¹ * V₄) := by ring
      _ = D ^ 2 * g u := by rw [ENNReal.inv_mul_cancel hV₄0 hV₄t, mul_one]
  -- assembly
  calc ∫⁻ x, (μ (eball x (ENNReal.ofReal s)))⁻¹ *
        ∫⁻ y in eball x (ENNReal.ofReal s), ENNReal.ofReal |w x - w y| ∂μ ∂μ
      ≤ ∫⁻ x, ∫⁻ z, K x z ∂μ ∂μ := lintegral_mono hA
    _ = ∫⁻ z, ∫⁻ x, K x z ∂μ ∂μ := lintegral_lintegral_swap hKm
    _ ≤ ∫⁻ z, D ^ 4 * c * ((V₂ z)⁻¹ *
          ∫⁻ y in eball z (ENNReal.ofReal (2 * (2 * s))), g y ∂μ) ∂μ := lintegral_mono hC
    _ = D ^ 4 * c * ∫⁻ z, (V₂ z)⁻¹ *
          ∫⁻ y in eball z (ENNReal.ofReal (2 * (2 * s))), g y ∂μ ∂μ :=
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.pow_ne_top hDt) ENNReal.ofReal_ne_top)
    _ ≤ D ^ 4 * c * (D ^ 2 * ∫⁻ y, g y ∂μ) := by gcongr
    _ = D ^ 6 * c * ∫⁻ y, g y ∂μ := by ring

omit [SecondCountableTopology X] [SFinite μ] in
/-- `∫ w ≤ ∫ ⨍_{B_s(x)} |w(x) − w(y)| dy dx + μ(Ω) m⁻¹ ∫ w` for `w ≥ 0` vanishing off `Ω`, if
`μ(B_s(x)) ≥ m` for `x ∈ Ω`. -/
theorem lintegral_le_avg_add {w : X → ℝ} (hw : Continuous w) (hw0 : ∀ x, 0 ≤ w x) {Ω : Set X}
    (hΩ : MeasurableSet Ω) (hwΩ : ∀ x ∉ Ω, w x = 0) {s : ℝ} (hs : 0 < s) {m : ℝ≥0∞}
    (hm : ∀ x ∈ Ω, m ≤ μ (eball x (ENNReal.ofReal s)))
    (hpos : ∀ x : X, ∀ t : ℝ, 0 < t → 0 < μ (eball x (ENNReal.ofReal t)))
    (hfin : ∀ x : X, ∀ t : ℝ, μ (eball x (ENNReal.ofReal t)) ≠ ⊤) :
    ∫⁻ x, ENNReal.ofReal (w x) ∂μ ≤
      ∫⁻ x, (μ (eball x (ENNReal.ofReal s)))⁻¹ *
          ∫⁻ y in eball x (ENNReal.ofReal s), ENNReal.ofReal |w x - w y| ∂μ ∂μ +
        m⁻¹ * (∫⁻ x, ENNReal.ofReal (w x) ∂μ) * μ Ω := by
  set W := ∫⁻ x, ENNReal.ofReal (w x) ∂μ with hW
  have hwm : Measurable fun y ↦ ENNReal.ofReal (w y) := ENNReal.measurable_ofReal.comp hw.measurable
  have hpt : ∀ x, ENNReal.ofReal (w x) ≤ (μ (eball x (ENNReal.ofReal s)))⁻¹ *
      ∫⁻ y in eball x (ENNReal.ofReal s), ENNReal.ofReal |w x - w y| ∂μ +
        Ω.indicator (fun _ ↦ m⁻¹ * W) x := by
    intro x
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx]
      set V := μ (eball x (ENNReal.ofReal s)) with hV
      have hV0 : V ≠ 0 := (hpos x s hs).ne'
      have hVt : V ≠ ⊤ := hfin x s
      have h1 : ENNReal.ofReal (w x) * V ≤
          ∫⁻ y in eball x (ENNReal.ofReal s), ENNReal.ofReal |w x - w y| ∂μ + W := by
        rw [hV, ← setLIntegral_const]
        calc ∫⁻ _y in eball x (ENNReal.ofReal s), ENNReal.ofReal (w x) ∂μ
            ≤ ∫⁻ y in eball x (ENNReal.ofReal s),
                (ENNReal.ofReal |w x - w y| + ENNReal.ofReal (w y)) ∂μ := by
              refine lintegral_mono fun y ↦ ?_
              rw [← ENNReal.ofReal_add (abs_nonneg _) (hw0 y)]
              exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (w x - w y)])
          _ = ∫⁻ y in eball x (ENNReal.ofReal s), ENNReal.ofReal |w x - w y| ∂μ +
                ∫⁻ y in eball x (ENNReal.ofReal s), ENNReal.ofReal (w y) ∂μ :=
              lintegral_add_right _ hwm
          _ ≤ _ := by gcongr; exact setLIntegral_le_lintegral _ _
      have e : ENNReal.ofReal (w x) = V⁻¹ * (ENNReal.ofReal (w x) * V) := by
        rw [mul_comm (ENNReal.ofReal (w x)), ← mul_assoc, ENNReal.inv_mul_cancel hV0 hVt, one_mul]
      rw [e]
      calc V⁻¹ * (ENNReal.ofReal (w x) * V) ≤
            V⁻¹ * (∫⁻ y in eball x (ENNReal.ofReal s), ENNReal.ofReal |w x - w y| ∂μ + W) := by
            gcongr
        _ = V⁻¹ * ∫⁻ y in eball x (ENNReal.ofReal s), ENNReal.ofReal |w x - w y| ∂μ +
              V⁻¹ * W := mul_add _ _ _
        _ ≤ _ := by
          gcongr
          exact hm x hx
    · rw [hwΩ x hx, ENNReal.ofReal_zero]
      exact zero_le
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_add_right _ (measurable_const.indicator hΩ),
    lintegral_indicator_const hΩ]

omit [BorelSpace X] [SecondCountableTopology X] [SFinite μ] in
/-- Iterated doubling: `μ(B_{2R}(x)) ≤ D^j μ(B_t(x))` whenever `2R ≤ 2^j t`. -/
theorem measure_eball_le_pow_mul {D : ℝ≥0∞} (hD : 1 ≤ D) {R : ℝ} (x : X)
    (hdbl : ∀ t : ℝ, 0 < t → t ≤ 2 * R →
      μ (eball x (ENNReal.ofReal (2 * t))) ≤ D * μ (eball x (ENNReal.ofReal t))) :
    ∀ j : ℕ, ∀ t : ℝ, 0 < t → 2 * R ≤ 2 ^ j * t →
      μ (eball x (ENNReal.ofReal (2 * R))) ≤ D ^ j * μ (eball x (ENNReal.ofReal t)) := by
  intro j
  induction j with
  | zero =>
    intro t _ h
    rw [pow_zero, one_mul]
    rw [pow_zero, one_mul] at h
    exact measure_mono (eball_subset_eball (ENNReal.ofReal_le_ofReal h))
  | succ j ih =>
    intro t ht h
    by_cases h2 : 2 * R ≤ t
    · calc μ (eball x (ENNReal.ofReal (2 * R))) ≤ μ (eball x (ENNReal.ofReal t)) :=
            measure_mono (eball_subset_eball (ENNReal.ofReal_le_ofReal h2))
        _ ≤ D ^ (j + 1) * μ (eball x (ENNReal.ofReal t)) :=
            le_mul_of_one_le_left zero_le (one_le_pow₀ hD)
    · push Not at h2
      have h' := ih (2 * t) (by positivity) (by rw [pow_succ] at h; linarith)
      calc μ (eball x (ENNReal.ofReal (2 * R))) ≤ D ^ j * μ (eball x (ENNReal.ofReal (2 * t))) := h'
        _ ≤ D ^ j * (D * μ (eball x (ENNReal.ofReal t))) := by gcongr; exact hdbl t ht h2.le
        _ = D ^ (j + 1) * μ (eball x (ENNReal.ofReal t)) := by ring

/-- `D = 2^ν` for `ν = log₂ D`. -/
theorem eq_two_rpow_logb {D : ℝ} (hD : 0 < D) : D = (2 : ℝ) ^ Real.logb 2 D :=
  (Real.rpow_logb two_pos (by norm_num) hD).symm

/-- `D^L = y^ν` for `L = log₂ y`, `ν = log₂ D`. -/
theorem rpow_logb_eq {D y : ℝ} (hD : 0 < D) (hy : 0 < y) :
    D ^ Real.logb 2 y = y ^ Real.logb 2 D := by
  conv_lhs => rw [eq_two_rpow_logb hD]
  rw [← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
    Real.rpow_logb two_pos (by norm_num) hy]

omit [BorelSpace X] [SecondCountableTopology X] [SFinite μ] in
/-- **Volume lower bound from doubling**: `μ(B_{2R}(x)) ≤ D (2R/s)^ν μ(B_s(x))`, `ν = log₂ D`,
for `0 < s ≤ R`, if the doubling inequality holds at the radii `t ≤ 2R`. -/
theorem measure_eball_le_rpow_mul {D : ℝ} (hD : 1 ≤ D) {R : ℝ} (x : X)
    (hdbl : ∀ t : ℝ, 0 < t → t ≤ 2 * R →
      μ (eball x (ENNReal.ofReal (2 * t))) ≤ ENNReal.ofReal D * μ (eball x (ENNReal.ofReal t)))
    {s : ℝ} (hs : 0 < s) (hsR : s ≤ R) :
    μ (eball x (ENNReal.ofReal (2 * R))) ≤
      ENNReal.ofReal (D * (2 * R / s) ^ Real.logb 2 D) * μ (eball x (ENNReal.ofReal s)) := by
  have hD0 : 0 < D := by linarith
  have hy : 2 ≤ 2 * R / s := by rw [le_div_iff₀ hs]; linarith
  set L := Real.logb 2 (2 * R / s) with hL
  have hL0 : 0 ≤ L := Real.logb_nonneg (by norm_num) (by linarith)
  set j := ⌈L⌉₊ with hj
  have hjL : (j : ℝ) < L + 1 := Nat.ceil_lt_add_one hL0
  have hLj : L ≤ j := Nat.le_ceil L
  have h2j : 2 * R ≤ 2 ^ j * s := by
    have h1 : (2 : ℝ) ^ L ≤ (2 : ℝ) ^ (j : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hLj
    rw [hL, Real.rpow_logb two_pos (by norm_num) (by linarith), Real.rpow_natCast] at h1
    rwa [div_le_iff₀ hs] at h1
  have h := measure_eball_le_pow_mul (μ := μ) (D := ENNReal.ofReal D)
    (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hD) x hdbl j s hs h2j
  refine h.trans ?_
  rw [← ENNReal.ofReal_pow hD0.le]
  gcongr
  calc D ^ j = D ^ (j : ℝ) := (Real.rpow_natCast D j).symm
    _ ≤ D ^ (L + 1) := Real.rpow_le_rpow_of_exponent_le hD hjL.le
    _ = D * (2 * R / s) ^ Real.logb 2 D := by
        rw [Real.rpow_add hD0, Real.rpow_one, hL, rpow_logb_eq hD0 (by linarith), mul_comm]

/-- The constant of the local Faber–Krahn inequality (`ν = log₂ D`). -/
def fkConst (D P : ℝ) : ℝ :=
  max (8 * P * D ^ 6 * (2 * D) ^ (1 / Real.logb 2 D)) ((2 * D ^ 2) ^ (1 / Real.logb 2 D))

theorem two_le_logb_of_four_le {D : ℝ} (hD : 4 ≤ D) : 2 ≤ Real.logb 2 D := by
  have h : (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ Real.logb 2 D := by
    rw [← eq_two_rpow_logb (by linarith)]; norm_num; linarith
  exact (Real.rpow_le_rpow_left_iff (by norm_num)).1 h

/-- **Local Faber–Krahn inequality** (`L¹` form). Let `w ≥ 0` be continuous, vanishing off a
measurable `Ω ⊆ B_R(p)`, with `∫ w < ∞` and `∫ g < ∞`; assume doubling with constant `D ≥ 4` at
the radii `t ≤ 4R` and the double-integral Poincaré inequality for `(w, g)` at the radii `t ≤ 2R`.
Then `∫ w ≤ K (μ(Ω)/μ(B_R(p)))^{1/ν} (R ∫ g + ∫ w)`, `ν = log₂ D`, `K = fkConst D P`. -/
theorem toReal_lintegral_le_fk {w : X → ℝ} (hw : Continuous w) (hw0 : ∀ x, 0 ≤ w x)
    {g : X → ℝ≥0∞} (hg : Measurable g) {Ω : Set X} (hΩ : MeasurableSet Ω)
    (hwΩ : ∀ x ∉ Ω, w x = 0) {p : X} {R : ℝ} (hR : 0 < R)
    (hΩB : Ω ⊆ eball p (ENNReal.ofReal R)) {D P : ℝ} (hD : 4 ≤ D) (hP : 0 ≤ P)
    (hdbl : ∀ x : X, ∀ t : ℝ, 0 < t → t ≤ 4 * R →
      μ (eball x (ENNReal.ofReal (2 * t))) ≤ ENNReal.ofReal D * μ (eball x (ENNReal.ofReal t)))
    (hpos : ∀ x : X, ∀ t : ℝ, 0 < t → 0 < μ (eball x (ENNReal.ofReal t)))
    (hfin : ∀ x : X, ∀ t : ℝ, μ (eball x (ENNReal.ofReal t)) ≠ ⊤)
    (hpoinc : ∀ z : X, ∀ t : ℝ, 0 < t → t ≤ 2 * R →
      ∫⁻ x in eball z (ENNReal.ofReal t), ∫⁻ y in eball z (ENNReal.ofReal t),
        ENNReal.ofReal |w x - w y| ∂μ ∂μ ≤
      ENNReal.ofReal (P * t) * μ (eball z (ENNReal.ofReal t)) *
        ∫⁻ y in eball z (ENNReal.ofReal (2 * t)), g y ∂μ)
    (hW : ∫⁻ x, ENNReal.ofReal (w x) ∂μ ≠ ⊤) (hG : ∫⁻ x, g x ∂μ ≠ ⊤) :
    (∫⁻ x, ENNReal.ofReal (w x) ∂μ).toReal ≤
      fkConst D P * (μ.real Ω / μ.real (eball p (ENNReal.ofReal R))) ^ (1 / Real.logb 2 D) *
        (R * (∫⁻ x, g x ∂μ).toReal + (∫⁻ x, ENNReal.ofReal (w x) ∂μ).toReal) := by
  have hD0 : 0 < D := by linarith
  set ν := Real.logb 2 D with hν
  have hν2 : 2 ≤ ν := two_le_logb_of_four_le hD
  have hν0 : 0 < ν := by linarith
  set We := ∫⁻ x, ENNReal.ofReal (w x) ∂μ with hWe
  set W := We.toReal with hWdef
  set G := (∫⁻ x, g x ∂μ).toReal with hGdef
  set V := μ.real (eball p (ENNReal.ofReal R)) with hVdef
  have hV0 : 0 < V := ENNReal.toReal_pos (hpos p R hR).ne' (hfin p R)
  have hΩfin : μ Ω ≠ ⊤ := ne_top_of_le_ne_top (hfin p R) (measure_mono hΩB)
  set a := μ.real Ω / V with ha
  have ha0 : 0 ≤ a := div_nonneg ENNReal.toReal_nonneg hV0.le
  have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
  have hG0 : 0 ≤ G := ENNReal.toReal_nonneg
  have hK1 : 8 * P * D ^ 6 * (2 * D) ^ (1 / ν) ≤ fkConst D P := le_max_left _ _
  have hK2 : (2 * D ^ 2) ^ (1 / ν) ≤ fkConst D P := le_max_right _ _
  have hK0 : 0 ≤ fkConst D P := le_trans (by positivity) hK2
  have hRHS0 : 0 ≤ fkConst D P * a ^ (1 / ν) * (R * G + W) := by positivity
  -- the case `μ(Ω) = 0`
  rcases eq_or_ne (μ Ω) 0 with hΩ0 | hΩ0
  · have : We = 0 := by
      have e : (fun x ↦ ENNReal.ofReal (w x)) = Ω.indicator (fun x ↦ ENNReal.ofReal (w x)) := by
        funext x
        by_cases hx : x ∈ Ω
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx, hwΩ x hx, ENNReal.ofReal_zero]
      rw [hWe, e, lintegral_indicator hΩ, Measure.restrict_eq_zero.2 hΩ0, lintegral_zero_measure]
    have hW0' : W = 0 := by rw [hWdef, this, ENNReal.toReal_zero]
    calc W = 0 := hW0'
      _ ≤ _ := hRHS0
  have hμΩ : μ Ω = ENNReal.ofReal (a * V) := by
    rw [ha, div_mul_cancel₀ _ hV0.ne', measureReal_def, ENNReal.ofReal_toReal hΩfin]
  have ha_pos : 0 < a := by
    refine div_pos (ENNReal.toReal_pos hΩ0 hΩfin) hV0
  have hDν : D ^ (1 / ν) = 2 := by
    have e := eq_two_rpow_logb hD0
    calc D ^ (1 / ν) = ((2 : ℝ) ^ ν) ^ (1 / ν) := by rw [hν, ← e]
      _ = 2 := by rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hν0.ne', Real.rpow_one]
  by_cases hsmall : a ≤ 1 / (2 * D ^ 2)
  · -- the scale `s = 2R (2Da)^{1/ν} ≤ R`
    set b := (2 * D * a) ^ (1 / ν) with hb
    have hb0 : 0 < b := Real.rpow_pos_of_pos (by positivity) _
    have hb2 : b ≤ 1 / 2 := by
      have h1 : 2 * D * a ≤ 1 / D := by
        rw [le_div_iff₀ hD0]
        calc 2 * D * a * D = 2 * D ^ 2 * a := by ring
          _ ≤ 2 * D ^ 2 * (1 / (2 * D ^ 2)) := by gcongr
          _ = 1 := by field_simp
      calc b ≤ (1 / D) ^ (1 / ν) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
        _ = 1 / 2 := by rw [Real.div_rpow zero_le_one hD0.le, Real.one_rpow, hDν]
    set s := 2 * R * b with hs
    have hs0 : 0 < s := by positivity
    have hsR : s ≤ R := by rw [hs]; nlinarith
    have hbν : b ^ ν = 2 * D * a := by
      rw [hb, ← Real.rpow_mul (by positivity), one_div_mul_cancel hν0.ne', Real.rpow_one]
    have hratio : D * (2 * R / s) ^ ν = 1 / (2 * a) := by
      have e : 2 * R / s = 1 / b := by rw [hs]; field_simp
      rw [e, Real.div_rpow zero_le_one hb0.le, Real.one_rpow, hbν]
      field_simp
    set m := ENNReal.ofReal (2 * a * V) with hm
    have hm0 : m ≠ 0 := by rw [hm]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hmle : ∀ x ∈ Ω, m ≤ μ (eball x (ENNReal.ofReal s)) := by
      intro x hx
      have hvol := measure_eball_le_rpow_mul (μ := μ) (by linarith : (1 : ℝ) ≤ D) (R := R) x
        (fun t ht htR ↦ hdbl x t ht (by linarith)) hs0 hsR
      rw [hratio] at hvol
      have hpx : edist p x < ENNReal.ofReal R := by
        have := hΩB hx; rw [mem_eball] at this; rwa [edist_comm]
      have hsub : eball p (ENNReal.ofReal R) ⊆ eball x (ENNReal.ofReal (2 * R)) :=
        eball_ofReal_subset_of_edist_lt hR.le hR.le hpx (by linarith)
      have hVe : ENNReal.ofReal V = μ (eball p (ENNReal.ofReal R)) := by
        rw [hVdef, measureReal_def, ENNReal.ofReal_toReal (hfin p R)]
      calc m = ENNReal.ofReal (2 * a) * ENNReal.ofReal V := by
            rw [hm, ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (2 * a) * (ENNReal.ofReal (1 / (2 * a)) *
              μ (eball x (ENNReal.ofReal s))) := by
            gcongr; rw [hVe]; exact (measure_mono hsub).trans hvol
        _ = μ (eball x (ENNReal.ofReal s)) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              mul_one_div_cancel (by positivity), ENNReal.ofReal_one, one_mul]
    have hfk := lintegral_le_avg_add hw hw0 hΩ hwΩ hs0 hmle hpos hfin
    have havg := lintegral_avg_abs_sub_le (μ := μ) hw hg (D := ENNReal.ofReal D)
      (ENNReal.ofReal_pos.2 hD0).ne' ENNReal.ofReal_ne_top (P := P) hs0
      (fun x t ht hts ↦ hdbl x t ht (by linarith)) hpos hfin
      (fun z ↦ hpoinc z (2 * s) (by positivity) (by linarith))
    have htot : We ≤ ENNReal.ofReal D ^ 6 * ENNReal.ofReal (P * (2 * s)) * ∫⁻ y, g y ∂μ +
        m⁻¹ * We * μ Ω := hfk.trans (by gcongr)
    -- convert to real numbers
    have hWe' : We = ENNReal.ofReal W := (ENNReal.ofReal_toReal hW).symm
    have hhalf : m⁻¹ * We * μ Ω = ENNReal.ofReal (W / 2) := by
      rw [hμΩ, hm, ← ENNReal.ofReal_inv_of_pos (by positivity), hWe',
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    have hR' : ENNReal.ofReal D ^ 6 * ENNReal.ofReal (P * (2 * s)) * ∫⁻ y, g y ∂μ ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top) hG
    have hH : m⁻¹ * We * μ Ω ≠ ⊤ := by rw [hhalf]; exact ENNReal.ofReal_ne_top
    have hreal : W ≤ D ^ 6 * (P * (2 * s)) * G + W / 2 := by
      have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hR', hH⟩) htot
      rw [ENNReal.toReal_add hR' hH, hhalf, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hD0.le,
        ENNReal.toReal_ofReal (by positivity)] at h
      exact h
    have hb' : b = (2 * D) ^ (1 / ν) * a ^ (1 / ν) := by
      rw [hb]; exact Real.mul_rpow (by positivity) ha0
    have hRG : 0 ≤ R * G := mul_nonneg hR.le hG0
    have ha' : 0 ≤ a ^ (1 / ν) := Real.rpow_nonneg ha0 _
    calc W ≤ 4 * P * D ^ 6 * s * G := by linarith [hreal]
      _ = 8 * P * D ^ 6 * (2 * D) ^ (1 / ν) * a ^ (1 / ν) * (R * G) := by rw [hs, hb']; ring
      _ ≤ fkConst D P * a ^ (1 / ν) * (R * G) := by gcongr
      _ ≤ fkConst D P * a ^ (1 / ν) * (R * G + W) := by gcongr; linarith
  · push Not at hsmall
    have h1 : 1 ≤ (2 * D ^ 2) ^ (1 / ν) * a ^ (1 / ν) := by
      rw [← Real.mul_rpow (by positivity) ha0]
      refine Real.one_le_rpow ?_ (by positivity)
      rw [one_div, inv_lt_iff_one_lt_mul₀ (by positivity)] at hsmall
      linarith
    calc W = 1 * W := (one_mul W).symm
      _ ≤ (2 * D ^ 2) ^ (1 / ν) * a ^ (1 / ν) * W := by gcongr
      _ ≤ fkConst D P * a ^ (1 / ν) * (R * G + W) := by
          gcongr
          linarith [mul_nonneg hR.le hG0]

end Abstract

end RicciGeometry
