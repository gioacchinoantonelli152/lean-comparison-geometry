module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Model spaces of constant curvature: `sn_κ`, `cs_κ` and the model volume `V_κ`

For `κ : ℝ` the model sine `sn κ` is the solution of `y'' + κ y = 0`, `y 0 = 0`, `y' 0 = 1`:

* `sn κ t = sin (√κ t) / √κ` for `κ > 0`,
* `sn 0 t = t`,
* `sn κ t = sinh (√(-κ) t) / √(-κ)` for `κ < 0`,

and `cs κ = (sn κ)'` (`cos (√κ t)`, `1`, `cosh (√(-κ) t)`). The model volume of a ball of radius
`r` in the `n`-dimensional simply connected space form of curvature `κ` is

  `volModel n κ r = sphereArea n * ∫₀^r sn κ t ^ (n - 1) dt`,

with `sphereArea n = n · |B₁(0)|` the area of the unit sphere of `ℝⁿ` (`|B₁(0)|` the Lebesgue
measure of the unit ball of `EuclideanSpace ℝ (Fin n)`). Sanity check: `volModel n 0 r` is the
Euclidean volume of a ball of radius `r` (`volModel_zero_eq_volume_ball`).

Elementary bounds used by the Bishop–Gromov forms:

* `volModel_le_mul_volModel_zero`: for `κ ≤ 0`, `-κ r² ≤ L`:
  `V_κ(r) ≤ cosh(√L)^(n-1) · V_0(r)`; and `volModel_zero_le` : `V_0(r) ≤ V_κ(r)`;
* `volModel_le_const_mul_pow` : `κ r² ≥ -1 ⇒ V_κ(r) ≤ volModelConst n · rⁿ` (any sign of `κ`);
* `volModel_two_mul_div_le` : doubling, `V_κ(2r)/V_κ(r) ≤ cosh(2)^(n-1) 2ⁿ` when `-κ r² ≤ 1`;
* `volModel_div_le` : comparable radii, `V_κ(R)/V_κ(s) ≤ cosh(√L)^(n-1) (R/s)ⁿ` when `-κ R² ≤ L`;
* `tendsto_volModel_div` : `V_κ(a)/V_κ(b) → (a/b)ⁿ` as `κ → 0⁻`.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology

namespace IntermediateCurvature

/-- The model sine function `sn_κ`: the solution of `y'' + κ y = 0`, `y 0 = 0`, `y' 0 = 1`. -/
def sn (κ t : ℝ) : ℝ :=
  if 0 < κ then Real.sin (√κ * t) / √κ
  else if κ = 0 then t else Real.sinh (√(-κ) * t) / √(-κ)

/-- The model cosine function `cs_κ = sn_κ'`. -/
def cs (κ t : ℝ) : ℝ :=
  if 0 < κ then Real.cos (√κ * t) else if κ = 0 then 1 else Real.cosh (√(-κ) * t)

lemma sn_of_pos {κ : ℝ} (hκ : 0 < κ) : sn κ = fun t ↦ Real.sin (√κ * t) / √κ := by
  funext t; simp [sn, hκ]

lemma sn_zero_curv : sn 0 = fun t ↦ t := by
  funext t; simp [sn]

lemma sn_of_neg {κ : ℝ} (hκ : κ < 0) : sn κ = fun t ↦ Real.sinh (√(-κ) * t) / √(-κ) := by
  funext t; simp [sn, hκ.not_gt, hκ.ne]

lemma cs_of_pos {κ : ℝ} (hκ : 0 < κ) : cs κ = fun t ↦ Real.cos (√κ * t) := by
  funext t; simp [cs, hκ]

lemma cs_zero_curv : cs 0 = fun _ ↦ 1 := by
  funext t; simp [cs]

lemma cs_of_neg {κ : ℝ} (hκ : κ < 0) : cs κ = fun t ↦ Real.cosh (√(-κ) * t) := by
  funext t; simp [cs, hκ.not_gt, hκ.ne]

@[simp] lemma sn_zero (κ : ℝ) : sn κ 0 = 0 := by
  rcases lt_trichotomy κ 0 with h | rfl | h
  · simp [sn_of_neg h]
  · simp [sn_zero_curv]
  · simp [sn_of_pos h]

@[simp] lemma cs_zero (κ : ℝ) : cs κ 0 = 1 := by
  rcases lt_trichotomy κ 0 with h | rfl | h
  · simp [cs_of_neg h]
  · simp [cs_zero_curv]
  · simp [cs_of_pos h]

theorem hasDerivAt_sn (κ t : ℝ) : HasDerivAt (sn κ) (cs κ t) t := by
  rcases lt_trichotomy κ 0 with h | rfl | h
  · have hs : √(-κ) ≠ 0 := (Real.sqrt_pos.2 (neg_pos.2 h)).ne'
    rw [sn_of_neg h, cs_of_neg h]
    convert (((hasDerivAt_id' t).const_mul √(-κ)).sinh).div_const √(-κ) using 1
    field_simp
  · rw [sn_zero_curv, cs_zero_curv]; exact hasDerivAt_id' t
  · have hs : √κ ≠ 0 := (Real.sqrt_pos.2 h).ne'
    rw [sn_of_pos h, cs_of_pos h]
    convert (((hasDerivAt_id' t).const_mul √κ).sin).div_const √κ using 1
    field_simp

theorem hasDerivAt_cs (κ t : ℝ) : HasDerivAt (cs κ) (-κ * sn κ t) t := by
  rcases lt_trichotomy κ 0 with h | rfl | h
  · have hpos : 0 < √(-κ) := Real.sqrt_pos.2 (neg_pos.2 h)
    have hsq : √(-κ) * √(-κ) = -κ := Real.mul_self_sqrt (neg_nonneg.2 h.le)
    rw [sn_of_neg h, cs_of_neg h]
    convert ((hasDerivAt_id' t).const_mul √(-κ)).cosh using 1
    field_simp
    linear_combination (-Real.sinh (√(-κ) * t)) * hsq
  · rw [sn_zero_curv, cs_zero_curv]; simpa using hasDerivAt_const t (1 : ℝ)
  · have hpos : 0 < √κ := Real.sqrt_pos.2 h
    have hsq : √κ * √κ = κ := Real.mul_self_sqrt h.le
    rw [sn_of_pos h, cs_of_pos h]
    convert ((hasDerivAt_id' t).const_mul √κ).cos using 1
    field_simp
    linear_combination (Real.sin (√κ * t)) * hsq

lemma continuous_sn (κ : ℝ) : Continuous (sn κ) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_sn κ t).continuousAt

lemma continuous_cs (κ : ℝ) : Continuous (cs κ) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_cs κ t).continuousAt

/-- `sn κ t / t → 1` as `t → 0`, `t ≠ 0`. -/
lemma tendsto_sn_div_self (κ : ℝ) : Tendsto (fun t ↦ sn κ t / t) (𝓝[≠] 0) (𝓝 1) := by
  have := (hasDerivAt_sn κ 0).tendsto_slope
  rw [cs_zero] at this
  refine this.congr' (Eventually.of_forall fun t ↦ ?_)
  simp [slope_def_field, div_eq_inv_mul]

lemma sn_pos_of_nonpos {κ t : ℝ} (hκ : κ ≤ 0) (ht : 0 < t) : 0 < sn κ t := by
  rcases hκ.lt_or_eq with h | rfl
  · rw [sn_of_neg h]
    have hpos : 0 < √(-κ) := Real.sqrt_pos.2 (neg_pos.2 h)
    exact div_pos (Real.sinh_pos_iff.2 (mul_pos hpos ht)) hpos
  · simpa [sn_zero_curv] using ht

lemma sn_pos_of_lt {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t) (ht' : t < π / √κ) : 0 < sn κ t := by
  have hpos : 0 < √κ := Real.sqrt_pos.2 hκ
  rw [sn_of_pos hκ]
  refine div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hpos ht) ?_) hpos
  rw [lt_div_iff₀ hpos] at ht'; linarith

lemma sn_nonneg_of_le {κ t : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) (ht' : t ≤ π / √κ) : 0 ≤ sn κ t := by
  have hpos : 0 < √κ := Real.sqrt_pos.2 hκ
  rw [sn_of_pos hκ]
  refine div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hpos.le ht) ?_) hpos.le
  rw [le_div_iff₀ hpos] at ht'; linarith

lemma sn_pi_div_sqrt {κ : ℝ} (hκ : 0 < κ) : sn κ (π / √κ) = 0 := by
  have hpos : 0 < √κ := Real.sqrt_pos.2 hκ
  rw [sn_of_pos hκ]; simp [mul_div_cancel₀ π hpos.ne']

lemma cs_pi_div_sqrt {κ : ℝ} (hκ : 0 < κ) : cs κ (π / √κ) = -1 := by
  have hpos : 0 < √κ := Real.sqrt_pos.2 hκ
  rw [cs_of_pos hκ]; simp [mul_div_cancel₀ π hpos.ne']

lemma sn_nonneg_of_nonpos {κ t : ℝ} (hκ : κ ≤ 0) (ht : 0 ≤ t) : 0 ≤ sn κ t := by
  rcases ht.lt_or_eq with h | rfl
  · exact (sn_pos_of_nonpos hκ h).le
  · simp

/-- For `κ ≤ 0`, `t ≤ sn κ t` on `t ≥ 0`. -/
lemma self_le_sn {κ t : ℝ} (hκ : κ ≤ 0) (ht : 0 ≤ t) : t ≤ sn κ t := by
  rcases hκ.lt_or_eq with h | rfl
  · rw [sn_of_neg h]
    have hpos : 0 < √(-κ) := Real.sqrt_pos.2 (neg_pos.2 h)
    rw [le_div_iff₀ hpos, mul_comm]
    exact Real.self_le_sinh_iff.2 (mul_nonneg hpos.le ht)
  · simp [sn_zero_curv]

lemma one_le_cs {κ : ℝ} (hκ : κ ≤ 0) (t : ℝ) : 1 ≤ cs κ t := by
  rcases hκ.lt_or_eq with h | rfl
  · rw [cs_of_neg h]; exact Real.one_le_cosh _
  · simp [cs_zero_curv]

/-- For `κ ≤ 0`, `sn κ t ≤ t · cs κ t` on `t ≥ 0`. -/
lemma sn_le_mul_cs {κ t : ℝ} (hκ : κ ≤ 0) (ht : 0 ≤ t) : sn κ t ≤ t * cs κ t := by
  have hmono : MonotoneOn (fun s ↦ s * cs κ s - sn κ s) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s ↦ -κ * s * sn κ s) (convex_Ici 0)
      ?_ ?_ ?_
    · exact (((continuous_id.mul (continuous_cs κ)).sub (continuous_sn κ))).continuousOn
    · intro s _
      have := (((hasDerivAt_id' s).mul (hasDerivAt_cs κ s)).sub (hasDerivAt_sn κ s))
      refine (this.congr_deriv ?_).hasDerivWithinAt
      ring
    · intro s hs
      rw [interior_Ici] at hs
      have := sn_nonneg_of_nonpos hκ (le_of_lt hs)
      have : 0 ≤ -κ * s := mul_nonneg (neg_nonneg.2 hκ) (le_of_lt hs)
      positivity
  have := hmono (Set.mem_Ici.2 le_rfl) ht ht
  simp at this; linarith

/-- For `κ ≤ 0` and `-κ t² ≤ L`: `cs κ t ≤ cosh √L`. -/
lemma cs_le_cosh {κ t L : ℝ} (hκ : κ ≤ 0) (ht : 0 ≤ t) (hL : -κ * t ^ 2 ≤ L) :
    cs κ t ≤ Real.cosh √L := by
  rcases hκ.lt_or_eq with h | rfl
  · rw [cs_of_neg h, Real.cosh_le_cosh]
    have hpos : 0 ≤ √(-κ) := Real.sqrt_nonneg _
    rw [abs_of_nonneg (mul_nonneg hpos ht), abs_of_nonneg (Real.sqrt_nonneg _)]
    have : √(-κ) * t = √(-κ * t ^ 2) := by
      rw [Real.sqrt_mul (neg_nonneg.2 h.le), Real.sqrt_sq ht]
    rw [this]; exact Real.sqrt_le_sqrt hL
  · simp [cs_zero_curv]

/-- For `κ ≤ 0` and `-κ t² ≤ L`: `sn κ t ≤ cosh √L · t`. -/
lemma sn_le_cosh_mul {κ t L : ℝ} (hκ : κ ≤ 0) (ht : 0 ≤ t) (hL : -κ * t ^ 2 ≤ L) :
    sn κ t ≤ Real.cosh √L * t := by
  calc sn κ t ≤ t * cs κ t := sn_le_mul_cs hκ ht
    _ ≤ t * Real.cosh √L := mul_le_mul_of_nonneg_left (cs_le_cosh hκ ht hL) ht
    _ = _ := mul_comm _ _

/-- `|sn κ t| ≤ |t|` for `κ ≥ 0`. -/
lemma abs_sn_le {κ : ℝ} (hκ : 0 ≤ κ) (t : ℝ) : |sn κ t| ≤ |t| := by
  rcases hκ.lt_or_eq with h | rfl
  · have hpos : 0 < √κ := Real.sqrt_pos.2 h
    rw [sn_of_pos h]
    simp only
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    calc |Real.sin (√κ * t)| ≤ |√κ * t| := Real.abs_sin_le_abs
      _ = |t| * √κ := by rw [abs_mul, abs_of_pos hpos, mul_comm]
  · simp [sn_zero_curv]

/-! ### The model volume -/

/-- Area of the unit sphere of `ℝⁿ`: `n` times the Lebesgue measure of the unit ball. -/
def sphereArea (n : ℕ) : ℝ :=
  n * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal

/-- The volume of a ball of radius `r` in the `n`-dimensional model space of curvature `κ`:
`V_κ(r) = sphereArea n · ∫₀^r sn κ t ^ (n - 1) dt`. -/
def volModel (n : ℕ) (κ r : ℝ) : ℝ :=
  sphereArea n * ∫ t in (0 : ℝ)..r, sn κ t ^ (n - 1)

lemma sphereArea_pos {n : ℕ} (hn : 0 < n) : 0 < sphereArea n := by
  unfold sphereArea
  refine mul_pos (by exact_mod_cast hn) (ENNReal.toReal_pos ?_ ?_)
  · exact (Metric.measure_ball_pos volume _ one_pos).ne'
  · exact measure_ball_lt_top.ne

lemma integral_sn_zero_curv {n : ℕ} (hn : 0 < n) (r : ℝ) :
    ∫ t in (0 : ℝ)..r, sn 0 t ^ (n - 1) = r ^ n / n := by
  rw [sn_zero_curv]
  simp only
  rw [integral_pow, Nat.sub_add_cancel hn]
  simp [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hn.ne'), hn.ne']

lemma volModel_zero_curv {n : ℕ} (hn : 0 < n) (r : ℝ) :
    volModel n 0 r = sphereArea n * r ^ n / n := by
  rw [volModel, integral_sn_zero_curv hn, mul_div_assoc]

/-- Sanity check: the flat model volume is the Lebesgue volume of a Euclidean ball. -/
theorem volModel_zero_eq_volume_ball {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) :
    volModel n 0 r = (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)).toReal := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  rw [volModel_zero_curv hn, Measure.addHaar_ball _ _ hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr _), sphereArea]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- For `κ ≤ 0`: `V_0(r) ≤ V_κ(r)`. -/
theorem volModel_zero_le {n : ℕ} (hn : 0 < n) {κ r : ℝ} (hκ : κ ≤ 0) (hr : 0 ≤ r) :
    volModel n 0 r ≤ volModel n κ r := by
  unfold volModel
  refine mul_le_mul_of_nonneg_left ?_ (sphereArea_pos hn).le
  refine intervalIntegral.integral_mono_on hr
    (((continuous_sn 0).pow (n - 1)).intervalIntegrable 0 r) (((continuous_sn κ).pow (n - 1)).intervalIntegrable 0 r) ?_
  intro t ht
  rw [sn_zero_curv]
  exact pow_le_pow_left₀ ht.1 (self_le_sn hκ ht.1) _

/-- For `κ ≤ 0` and `-κ r² ≤ L`: `V_κ(r) ≤ cosh(√L)^(n-1) · V_0(r)`. -/
theorem volModel_le_mul_volModel_zero {n : ℕ} {κ r L : ℝ} (hκ : κ ≤ 0) (hr : 0 ≤ r)
    (hL : -κ * r ^ 2 ≤ L) :
    volModel n κ r ≤ Real.cosh √L ^ (n - 1) * volModel n 0 r := by
  unfold volModel
  have hA : 0 ≤ sphereArea n := by
    unfold sphereArea; positivity
  suffices h : ∫ t in (0 : ℝ)..r, sn κ t ^ (n - 1) ≤
      Real.cosh √L ^ (n - 1) * ∫ t in (0 : ℝ)..r, sn 0 t ^ (n - 1) by
    calc sphereArea n * ∫ t in (0 : ℝ)..r, sn κ t ^ (n - 1)
        ≤ sphereArea n * (Real.cosh √L ^ (n - 1) * ∫ t in (0 : ℝ)..r, sn 0 t ^ (n - 1)) :=
          mul_le_mul_of_nonneg_left h hA
      _ = _ := by ring
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hr (((continuous_sn κ).pow (n - 1)).intervalIntegrable 0 r)
    ((continuous_const.mul ((continuous_sn 0).pow (n - 1))).intervalIntegrable 0 r) ?_
  intro t ht
  rw [sn_zero_curv, ← mul_pow]
  have hLt : -κ * t ^ 2 ≤ L := by
    have : t ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
    nlinarith [neg_nonneg.2 hκ]
  exact pow_le_pow_left₀ (sn_nonneg_of_nonpos hκ ht.1) (sn_le_cosh_mul hκ ht.1 hLt) _

lemma volModel_pos {n : ℕ} (hn : 0 < n) {κ r : ℝ} (hκ : κ ≤ 0) (hr : 0 < r) :
    0 < volModel n κ r := by
  refine lt_of_lt_of_le ?_ (volModel_zero_le hn hκ hr.le)
  rw [volModel_zero_curv hn]
  have := sphereArea_pos hn
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

/-- The constant of the absolute Bishop bound: `C(n) = cosh(1)^(n-1) · sphereArea n / n`. -/
def volModelConst (n : ℕ) : ℝ := Real.cosh 1 ^ (n - 1) * sphereArea n / n

/-- Absolute bound (used by BG-f): if `κ r² ≥ -1` then `V_κ(r) ≤ C(n) rⁿ`. -/
theorem volModel_le_const_mul_pow {n : ℕ} (hn : 0 < n) {κ r : ℝ} (hr : 0 ≤ r)
    (hκr : -1 ≤ κ * r ^ 2) : volModel n κ r ≤ volModelConst n * r ^ n := by
  have hV0 : volModelConst n * r ^ n = Real.cosh √1 ^ (n - 1) * volModel n 0 r := by
    rw [volModel_zero_curv hn, volModelConst, Real.sqrt_one]; ring
  rw [hV0]
  rcases le_or_gt κ 0 with hκ | hκ
  · exact volModel_le_mul_volModel_zero hκ hr (by linarith)
  · calc volModel n κ r ≤ volModel n 0 r := by
          unfold volModel
          have hA : 0 ≤ sphereArea n := by unfold sphereArea; positivity
          refine mul_le_mul_of_nonneg_left ?_ hA
          refine intervalIntegral.integral_mono_on hr (((continuous_sn κ).pow (n - 1)).intervalIntegrable 0 r)
            (((continuous_sn 0).pow (n - 1)).intervalIntegrable 0 r) ?_
          intro t ht
          rw [sn_zero_curv]
          calc sn κ t ^ (n - 1) ≤ |sn κ t ^ (n - 1)| := le_abs_self _
            _ = |sn κ t| ^ (n - 1) := abs_pow _ _
            _ ≤ |t| ^ (n - 1) := pow_le_pow_left₀ (abs_nonneg _) (abs_sn_le hκ.le t) _
            _ = t ^ (n - 1) := by rw [abs_of_nonneg ht.1]
      _ ≤ Real.cosh √1 ^ (n - 1) * volModel n 0 r := by
          refine le_mul_of_one_le_left ?_ (one_le_pow₀ (Real.one_le_cosh _))
          rw [volModel_zero_curv hn]
          have := sphereArea_pos hn
          positivity

/-- Comparable radii (BG-a, b, d, e): for `κ ≤ 0`, `0 < s`, `0 ≤ R` and `-κ R² ≤ L`,
`V_κ(R) / V_κ(s) ≤ cosh(√L)^(n-1) · (R/s)ⁿ`. -/
theorem volModel_div_le {n : ℕ} (hn : 0 < n) {κ s R L : ℝ} (hκ : κ ≤ 0) (hs : 0 < s)
    (hR : 0 ≤ R) (hL : -κ * R ^ 2 ≤ L) :
    volModel n κ R / volModel n κ s ≤ Real.cosh √L ^ (n - 1) * (R / s) ^ n := by
  have hVs := volModel_pos hn hκ hs
  have hA := sphereArea_pos hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hVs]
  calc volModel n κ R ≤ Real.cosh √L ^ (n - 1) * volModel n 0 R :=
        volModel_le_mul_volModel_zero hκ hR hL
    _ = Real.cosh √L ^ (n - 1) * (R / s) ^ n * volModel n 0 s := by
        rw [volModel_zero_curv hn, volModel_zero_curv hn, div_pow]
        field_simp
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (volModel_zero_le hn hκ hs.le) ?_
        have := (Real.cosh_pos √L).le
        have : 0 ≤ R / s := div_nonneg hR hs.le
        positivity

/-- Doubling constant of the model (BG-a, BG-b): for `κ ≤ 0`, `0 < r` and `-κ r² ≤ 1`,
`V_κ(2r) / V_κ(r) ≤ cosh(2)^(n-1) · 2ⁿ`. -/
theorem volModel_two_mul_div_le {n : ℕ} (hn : 0 < n) {κ r : ℝ} (hκ : κ ≤ 0) (hr : 0 < r)
    (hκr : -κ * r ^ 2 ≤ 1) :
    volModel n κ (2 * r) / volModel n κ r ≤ Real.cosh 2 ^ (n - 1) * 2 ^ n := by
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have := volModel_div_le hn (R := 2 * r) (L := 4) hκ hr (by positivity) (by nlinarith)
  rwa [h4, mul_div_assoc, div_self hr.ne', mul_one] at this

/-- Lower bound at comparable radii: for `κ ≤ 0`, `0 < s ≤ R`... in the form
`(R/s)ⁿ / cosh(√L)^(n-1) ≤ V_κ(R)/V_κ(s)` when `-κ s² ≤ L`. -/
theorem le_volModel_div {n : ℕ} (hn : 0 < n) {κ s R L : ℝ} (hκ : κ ≤ 0) (hs : 0 < s)
    (hR : 0 ≤ R) (hL : -κ * s ^ 2 ≤ L) :
    (R / s) ^ n / Real.cosh √L ^ (n - 1) ≤ volModel n κ R / volModel n κ s := by
  have hVs := volModel_pos hn hκ hs
  have hA := sphereArea_pos hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : 0 < Real.cosh √L ^ (n - 1) := pow_pos (Real.cosh_pos _) _
  rw [div_le_div_iff₀ hc hVs]
  calc (R / s) ^ n * volModel n κ s
      ≤ (R / s) ^ n * (Real.cosh √L ^ (n - 1) * volModel n 0 s) :=
        mul_le_mul_of_nonneg_left (volModel_le_mul_volModel_zero hκ hs.le hL)
          (pow_nonneg (div_nonneg hR hs.le) _)
    _ = volModel n 0 R * Real.cosh √L ^ (n - 1) := by
        rw [volModel_zero_curv hn, volModel_zero_curv hn, div_pow]
        field_simp
    _ ≤ volModel n κ R * Real.cosh √L ^ (n - 1) :=
        mul_le_mul_of_nonneg_right (volModel_zero_le hn hκ hR) hc.le

/-- BG-c: `V_κ(a) / V_κ(b) → (a/b)ⁿ` as `κ → 0⁻`. -/
theorem tendsto_volModel_div {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Tendsto (fun κ ↦ volModel n κ a / volModel n κ b) (𝓝[≤] 0) (𝓝 ((a / b) ^ n)) := by
  have hc : Continuous fun κ : ℝ ↦ Real.cosh √(-κ * (a ^ 2 + b ^ 2)) ^ (n - 1) := by fun_prop
  have hup : Tendsto (fun κ : ℝ ↦ Real.cosh √(-κ * (a ^ 2 + b ^ 2)) ^ (n - 1) * (a / b) ^ n)
      (𝓝[≤] 0) (𝓝 ((a / b) ^ n)) := by
    have := ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iic (0 : ℝ)))).mul_const
      ((a / b) ^ n)
    simpa using this
  have hlo : Tendsto (fun κ : ℝ ↦ (a / b) ^ n / Real.cosh √(-κ * (a ^ 2 + b ^ 2)) ^ (n - 1))
      (𝓝[≤] 0) (𝓝 ((a / b) ^ n)) := by
    have := (tendsto_const_nhds (x := (a / b) ^ n)).div
      ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iic (0 : ℝ)))) (by simp)
    simpa [Pi.div_def] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with κ (hκ : κ ≤ 0)
    exact le_volModel_div hn hκ hb ha (by nlinarith [sq_nonneg a, neg_nonneg.2 hκ])
  · filter_upwards [self_mem_nhdsWithin] with κ (hκ : κ ≤ 0)
    exact volModel_div_le hn hκ hb ha (by nlinarith [sq_nonneg b, neg_nonneg.2 hκ])

end IntermediateCurvature
