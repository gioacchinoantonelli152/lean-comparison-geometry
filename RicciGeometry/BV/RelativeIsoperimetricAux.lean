module

public import RicciGeometry.Analysis.SobolevPoincareLocalConst
public import RicciGeometry.Analysis.Poincare

/-!
# Constants and elementary inequalities for the relative isoperimetric inequality

* `relIsoConst n a = 2 * sobPoincConst n a`, the constant of Theorem 15.1 (the factor `2` is the
  `θ`-inequality), positive and antitone in `a ≤ 0` (`n ≥ 2`);
* `sobPoincConst_pos`;
* `relIsoLowerConst n k D v`, the constant of Remark 15.2 (second paragraph), positive;
* `theta_inequality` (proof of Theorem 15.1, p. 86): for `θ ∈ [0,1]`, `q ≥ 1`,
  `(θ(1-θ)^q + (1-θ)θ^q)^{1/q} ≥ ½ min{θ, 1-θ}^{1/q}`;
* `rpow_le_rpow_add_mul_abs_sub`: `y^q ≤ x^q + q |y - x|` for `x, y ∈ [0,1]`, `q ≥ 1` (a Bernoulli
  consequence, used for the limit `j → ∞`).
-/

@[expose] public section

noncomputable section

namespace RicciGeometry

theorem sobPoincConst_pos (n : ℕ) (a : ℝ) : 0 < sobPoincConst n a := by
  have hP := poincareConst_pos n a
  have hm : 0 < massConst n a := by unfold massConst; positivity
  have hm' := massConst'_nonneg n a
  have hm0 := massConst_nonneg' n a
  have hst := stBound_nonneg
  have hW0 : 0 ≤ weakSobConst n a := by
    unfold weakSobConst
    positivity
  unfold sobPoincConst
  have h1 : 0 < 4 * (poincareConst n a / 8 * (massConst n a * 4 ^ n)) := by positivity
  have h2 : 0 < (4 * (poincareConst n a / 8 * (massConst n a * 4 ^ n))) ^ hedbergExp n :=
    Real.rpow_pos_of_pos h1 _
  have h3 : 0 ≤ 32 ^ hedbergExp n * weakSobConst n a * stBound ^ hedbergExp n := by positivity
  have h4 : 0 < 2 * ((4 * (poincareConst n a / 8 * (massConst n a * 4 ^ n))) ^ hedbergExp n +
      32 ^ hedbergExp n * weakSobConst n a * stBound ^ hedbergExp n) := by positivity
  have h5 := Real.rpow_pos_of_pos h4 (1 / hedbergExp n)
  positivity

/-- The constant of Theorem 15.1: `2 * sobPoincConst n a`, a function of `n` and `a = k R²`. -/
def relIsoConst (n : ℕ) (a : ℝ) : ℝ := 2 * sobPoincConst n a

theorem relIsoConst_pos (n : ℕ) (a : ℝ) : 0 < relIsoConst n a := by
  unfold relIsoConst
  have := sobPoincConst_pos n a
  positivity

theorem relIsoConst_antitoneOn {n : ℕ} (hn : 2 ≤ n) : AntitoneOn (relIsoConst n) (Set.Iic 0) := by
  intro b hb a ha hba
  unfold relIsoConst
  have := sobPoincConst_antitoneOn hn hb ha hba
  linarith

/-- The constant of Remark 15.2 (second paragraph): `v^{1/n} / (C(n, kD²) D)`. -/
def relIsoLowerConst (n : ℕ) (k D v : ℝ) : ℝ :=
  v ^ ((1 : ℝ) / n) / (relIsoConst n (k * D ^ 2) * D)

theorem relIsoLowerConst_pos (n : ℕ) (k : ℝ) {D v : ℝ} (hD : 0 < D) (hv : 0 < v) :
    0 < relIsoLowerConst n k D v := by
  unfold relIsoLowerConst
  have := relIsoConst_pos n (k * D ^ 2)
  have := Real.rpow_pos_of_pos hv ((1 : ℝ) / n)
  positivity

/-- The `θ`-inequality of the proof of Theorem 15.1. -/
theorem theta_inequality {θ q : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hq : 1 ≤ q) :
    (1 / 2) * (min θ (1 - θ)) ^ (1 / q) ≤ (θ * (1 - θ) ^ q + (1 - θ) * θ ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have hb0 : 0 ≤ 1 - θ := by linarith
  have key : min θ (1 - θ) * (1 / 2) ^ q ≤ θ * (1 - θ) ^ q + (1 - θ) * θ ^ q := by
    have h1 : 0 ≤ θ * (1 - θ) ^ q := mul_nonneg hθ0 (Real.rpow_nonneg hb0 _)
    have h2 : 0 ≤ (1 - θ) * θ ^ q := mul_nonneg hb0 (Real.rpow_nonneg hθ0 _)
    rcases le_total θ (1 - θ) with h | h
    · rw [min_eq_left h]
      have : (1 / 2 : ℝ) ^ q ≤ (1 - θ) ^ q := Real.rpow_le_rpow (by norm_num) (by linarith) hq0.le
      nlinarith
    · rw [min_eq_right h]
      have : (1 / 2 : ℝ) ^ q ≤ θ ^ q := Real.rpow_le_rpow (by norm_num) (by linarith) hq0.le
      nlinarith
  have hm0 : 0 ≤ min θ (1 - θ) := le_min hθ0 hb0
  have := Real.rpow_le_rpow (by positivity) key (by positivity : (0 : ℝ) ≤ 1 / q)
  rwa [Real.mul_rpow hm0 (by positivity), ← Real.rpow_mul (by norm_num), mul_one_div_cancel hq0.ne',
    Real.rpow_one, mul_comm] at this

/-- A Bernoulli consequence: `y^q ≤ x^q + q |y - x|` for `x, y ∈ [0,1]`, `q ≥ 1`. -/
theorem rpow_le_rpow_add_mul_abs_sub {x y q : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hq : 1 ≤ q) : y ^ q ≤ x ^ q + q * |y - x| := by
  have hq0 : 0 < q := by linarith
  have hxq : 0 ≤ x ^ q := Real.rpow_nonneg hx0 _
  rcases le_or_gt y x with h | h
  · have := Real.rpow_le_rpow hy0 h hq0.le
    have : 0 ≤ q * |y - x| := by positivity
    linarith
  · have hy : 0 < y := hx0.trans_lt h
    have hb := one_add_mul_self_le_rpow_one_add (show (-1 : ℝ) ≤ x / y - 1 by
      have : 0 ≤ x / y := by positivity
      linarith) hq
    rw [show (1 : ℝ) + (x / y - 1) = x / y by ring, Real.div_rpow hx0 hy.le] at hb
    have hyq : 0 < y ^ q := Real.rpow_pos_of_pos hy _
    have hb' : y ^ q * (1 + q * (x / y - 1)) ≤ x ^ q := by
      have := mul_le_mul_of_nonneg_left hb hyq.le
      rwa [mul_div_cancel₀ _ hyq.ne'] at this
    have hw : y ^ q ≤ y := by
      have := Real.rpow_le_rpow_of_exponent_ge hy hy1 hq
      simpa using this
    have e : y ^ q * (1 + q * (x / y - 1)) = y ^ q - q * (y ^ q / y) * (y - x) := by
      field_simp
      ring
    have hw' : y ^ q / y ≤ 1 := (div_le_one hy).2 hw
    rw [abs_of_pos (sub_pos.2 h)]
    have : q * (y ^ q / y) * (y - x) ≤ q * (y - x) := by
      have : 0 ≤ q * (y - x) := by have := sub_pos.2 h; positivity
      nlinarith
    nlinarith

end RicciGeometry
