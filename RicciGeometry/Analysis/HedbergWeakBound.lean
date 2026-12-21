module

public import RicciGeometry.Analysis.HedbergChain
public import RicciGeometry.Analysis.MaximalFunction

/-!
# Bounds on the averages along the Hedberg chain

Abstract metric-measure level. `B = B_R(p)`, `g ≥ 0` integrable on `B`, `g̃ = 1_B g`.

* `HedbergLower μ p R n Cm`: the mass lower bound with exponent `n`
  `μ(B_R(p)) ≤ Cm (R/r)ⁿ μ(B_r(y))` for `y ∈ B_R(p)`, `0 < r ≤ R`. This is the shape of
  `measure_eball_le_massConst_mul`, with `Cm = massConst n (kR²)`, restricted to `r ≤ R`;
* `ofReal_setAverage_le_mul_localMaximalFunction`: for a ball `B_s(c) ⊆ B` with `d(x,c) ≤ s`,
  `ofReal(⨍_{B_s(c)} g) ≤ K 𝓜 g̃ (x)`;
* `setAverage_le_mul_setAverage`: `⨍_{B_s(c)} g ≤ Cm (R/s)ⁿ ⨍_B g`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal Topology NNReal

namespace RicciGeometry

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]

/-- Mass lower bound with exponent `n` (abstract interface; supplied by `massConst`). -/
def HedbergLower (μ : Measure X) (p : X) (R : ℝ) (n : ℕ) (Cm : ℝ) : Prop :=
  ∀ y ∈ eball p (ENNReal.ofReal R), ∀ r : ℝ, 0 < r → r ≤ R →
    μ (eball p (ENNReal.ofReal R)) ≤
      ENNReal.ofReal (Cm * (R / r) ^ n) * μ (eball y (ENNReal.ofReal r))

variable {μ : Measure X} {p : X} {R : ℝ} {g : X → ℝ} {K : ℝ≥0}

/-- The real average of a nonnegative function over a set of finite measure, in `[0, ∞]`. -/
theorem ofReal_setAverage_eq {S : Set X} (hS0 : μ S ≠ 0) (hS : μ S ≠ ∞)
    (hg0 : ∀ y, 0 ≤ g y) (hg : IntegrableOn g S μ) :
    ENNReal.ofReal (⨍ y in S, g y ∂μ) = (μ S)⁻¹ * ∫⁻ y in S, ENNReal.ofReal (g y) ∂μ := by
  rw [setAverage_eq, smul_eq_mul, Measure.real,
    ENNReal.ofReal_mul (inv_nonneg.2 ENNReal.toReal_nonneg),
    ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall hg0)]
  congr 1
  rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hS0 hS),
    ENNReal.ofReal_toReal hS]

section C1

variable [OpensMeasurableSpace X]

/-- **Maximal bound on a chain ball.** -/
theorem ofReal_setAverage_le_mul_localMaximalFunction (hfin : HedbergFinite μ p R)
    (hmass : HedbergMass μ p R K) (hg0 : ∀ y, 0 ≤ g y)
    (hgi : IntegrableOn g (eball p (ENNReal.ofReal R)) μ) {x c : X}
    (hx : x ∈ eball p (ENNReal.ofReal R)) (hc : c ∈ eball p (ENNReal.ofReal R)) {s : ℝ}
    (hs : 0 < s) (hsR : s ≤ R) (hxc : edist x c ≤ ENNReal.ofReal s)
    (hsub : eball c (ENNReal.ofReal s) ⊆ eball p (ENNReal.ofReal R)) :
    ENNReal.ofReal (⨍ y in eball c (ENNReal.ofReal s), g y ∂μ) ≤
      K * localMaximalFunction μ ((eball p (ENNReal.ofReal R)).indicator g) R x := by
  set B := eball p (ENNReal.ofReal R) with hB
  set E := eball c (ENNReal.ofReal s) with hE
  set E' := eball x (ENNReal.ofReal (2 * s)) with hE'
  obtain ⟨hE0, hEt⟩ := hfin c hc s hs hsR
  have hEE' : E ⊆ E' :=
    eball_subset_eball_of_edist_le (by rwa [edist_comm]) hs.le hs.le (by linarith)
  have hm : μ E' ≤ K * μ E := hmass x hx c hc s s hs le_rfl (by linarith) hsR hxc
  have hK0 : (K : ℝ≥0∞) ≠ 0 := by
    intro h
    rw [h, zero_mul, nonpos_iff_eq_zero] at hm
    exact hE0 (measure_mono_null hEE' hm)
  have hE'0 : μ E' ≠ 0 := fun h ↦ hE0 (measure_mono_null hEE' h)
  have hE't : μ E' ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hEt) hm
  have hgi' : IntegrableOn g E μ := hgi.mono_set hsub
  rw [ofReal_setAverage_eq hE0 hEt hg0 hgi']
  have hmax : (∫⁻ y in E', ‖(B.indicator g) y‖ₑ ∂μ) / μ E' ≤
      localMaximalFunction μ (B.indicator g) R x := by
    rw [← setLAverage_eq]
    exact le_iSup₂ (f := fun s (_ : s ∈ Ioc (0 : ℝ) (2 * R)) ↦
      ⨍⁻ y in eball x (ENNReal.ofReal s), ‖(B.indicator g) y‖ₑ ∂μ) (2 * s)
      ⟨by linarith, by linarith⟩
  have hint : ∫⁻ y in E, ENNReal.ofReal (g y) ∂μ ≤ ∫⁻ y in E', ‖(B.indicator g) y‖ₑ ∂μ := by
    calc ∫⁻ y in E, ENNReal.ofReal (g y) ∂μ = ∫⁻ y in E, ‖(B.indicator g) y‖ₑ ∂μ := by
          refine setLIntegral_congr_fun measurableSet_eball fun y hy ↦ ?_
          rw [indicator_of_mem (hsub hy), Real.enorm_of_nonneg (hg0 y)]
      _ ≤ _ := lintegral_mono_set hEE'
  have hinv : (μ E)⁻¹ ≤ K * (μ E')⁻¹ := by
    have e : (μ E)⁻¹ = K * (K * μ E)⁻¹ := by
      rw [ENNReal.mul_inv (Or.inl hK0) (Or.inl ENNReal.coe_ne_top), ← mul_assoc,
        ENNReal.mul_inv_cancel hK0 ENNReal.coe_ne_top, one_mul]
    calc (μ E)⁻¹ = K * (K * μ E)⁻¹ := e
      _ ≤ _ := mul_le_mul' le_rfl (ENNReal.inv_le_inv.2 hm)
  calc (μ E)⁻¹ * ∫⁻ y in E, ENNReal.ofReal (g y) ∂μ
      ≤ (K * (μ E')⁻¹) * ∫⁻ y in E', ‖(B.indicator g) y‖ₑ ∂μ := mul_le_mul' hinv hint
    _ = K * ((∫⁻ y in E', ‖(B.indicator g) y‖ₑ ∂μ) / μ E') := by
        rw [div_eq_mul_inv]; ring
    _ ≤ _ := by gcongr

end C1

/-- `1 ≤ Cm` follows from the mass lower bound (take `y = p`, `r = R`). -/
theorem HedbergLower.one_le {n : ℕ} {Cm : ℝ} (hR : 0 < R) (hfin : HedbergFinite μ p R)
    (hL : HedbergLower μ p R n Cm) : 1 ≤ Cm := by
  have hp : p ∈ eball p (ENNReal.ofReal R) := mem_eball_self (ENNReal.ofReal_pos.2 hR)
  obtain ⟨h0, ht⟩ := hfin p hp R hR le_rfl
  have h := hL p hp R hR le_rfl
  rw [div_self hR.ne', one_pow, mul_one] at h
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal Cm := by
    by_contra hlt
    rw [not_le] at hlt
    have : ENNReal.ofReal Cm * μ (eball p (ENNReal.ofReal R)) <
        1 * μ (eball p (ENNReal.ofReal R)) := ENNReal.mul_lt_mul_left h0 ht hlt
    rw [one_mul] at this
    exact absurd h (not_le.2 this)
  exact ENNReal.one_le_ofReal.1 h1

/-- **Tail bound.** `⨍_{B_s(c)} g ≤ Cm (R/s)ⁿ ⨍_B g` for `B_s(c) ⊆ B`. -/
theorem setAverage_le_mul_setAverage {n : ℕ} {Cm : ℝ} (hR : 0 < R) (hfin : HedbergFinite μ p R)
    (hL : HedbergLower μ p R n Cm) (hg0 : ∀ y, 0 ≤ g y)
    (hgi : IntegrableOn g (eball p (ENNReal.ofReal R)) μ) {c : X}
    (hc : c ∈ eball p (ENNReal.ofReal R)) {s : ℝ} (hs : 0 < s) (hsR : s ≤ R)
    (hsub : eball c (ENNReal.ofReal s) ⊆ eball p (ENNReal.ofReal R)) :
    ⨍ y in eball c (ENNReal.ofReal s), g y ∂μ ≤
      Cm * (R / s) ^ n * ⨍ y in eball p (ENNReal.ofReal R), g y ∂μ := by
  have hp : p ∈ eball p (ENNReal.ofReal R) := mem_eball_self (ENNReal.ofReal_pos.2 hR)
  obtain ⟨hE0, hEt⟩ := hfin c hc s hs hsR
  obtain ⟨hV0, hVt⟩ := hfin p hp R hR le_rfl
  have hCm := hL.one_le hR hfin
  set c0 : ℝ := Cm * (R / s) ^ n with hc0
  have hc0nn : 0 ≤ c0 := by
    have : 0 ≤ Cm := by linarith
    positivity
  have hEpos : 0 < μ.real (eball c (ENNReal.ofReal s)) := ENNReal.toReal_pos hE0 hEt
  have hVpos : 0 < μ.real (eball p (ENNReal.ofReal R)) := ENNReal.toReal_pos hV0 hVt
  have hmass : μ.real (eball p (ENNReal.ofReal R)) ≤ c0 * μ.real (eball c (ENNReal.ofReal s)) := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEt) (hL c hc s hs hsR)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0nn] at this
  have hG : ∫ y in eball c (ENNReal.ofReal s), g y ∂μ ≤ ∫ y in eball p (ENNReal.ofReal R), g y ∂μ :=
    setIntegral_mono_set hgi (Eventually.of_forall hg0) (Eventually.of_forall hsub)
  have hG0 : 0 ≤ ∫ y in eball c (ENNReal.ofReal s), g y ∂μ := integral_nonneg hg0
  have key : (μ.real (eball c (ENNReal.ofReal s)))⁻¹ ≤ c0 * (μ.real (eball p (ENNReal.ofReal R)))⁻¹ := by
    calc (μ.real (eball c (ENNReal.ofReal s)))⁻¹
        = (μ.real (eball p (ENNReal.ofReal R)))⁻¹ *
            (μ.real (eball p (ENNReal.ofReal R)) * (μ.real (eball c (ENNReal.ofReal s)))⁻¹) := by
          field_simp
      _ ≤ (μ.real (eball p (ENNReal.ofReal R)))⁻¹ * c0 := by
          gcongr
          rw [← div_eq_mul_inv, div_le_iff₀ hEpos]; linarith
      _ = _ := mul_comm _ _
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  calc (μ.real (eball c (ENNReal.ofReal s)))⁻¹ * ∫ y in eball c (ENNReal.ofReal s), g y ∂μ
      ≤ (c0 * (μ.real (eball p (ENNReal.ofReal R)))⁻¹) *
          ∫ y in eball p (ENNReal.ofReal R), g y ∂μ :=
        mul_le_mul key hG hG0 (by positivity)
    _ = _ := by ring

end RicciGeometry
