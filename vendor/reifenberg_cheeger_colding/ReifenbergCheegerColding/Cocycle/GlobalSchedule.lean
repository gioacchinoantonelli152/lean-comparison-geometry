/-
Numerical schedule helper for the global Theorem 7.5 (ordinary helper module).
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
namespace ReifenbergCheegerColding

/-- Natural-number form of the cubic bound on the number of colour triples:
`3! * choose N 3 = N.descFactorial 3 ≤ N ^ 3`. -/
private theorem six_mul_choose_three_le_pow (N : ℕ) : 6 * N.choose 3 ≤ N ^ 3 := by
  have h3 : Nat.factorial 3 = 6 := by rfl
  calc 6 * N.choose 3 = Nat.factorial 3 * N.choose 3 := by rw [h3]
    _ = N.descFactorial 3 := (Nat.descFactorial_eq_factorial_mul_choose N 3).symm
    _ ≤ N ^ 3 := Nat.descFactorial_le_pow N 3

/-- The crude bound `choose N 3 ≤ N ^ 3` in the natural numbers. -/
private theorem choose_three_le_pow_nat (N : ℕ) : N.choose 3 ≤ N ^ 3 := by
  have h := six_mul_choose_three_le_pow N
  omega

/-- Cubic bound on the number of colour triples. -/
theorem choose_three_le_cube_div_six (N : ℕ) :
    ((N.choose 3 : ℕ) : ℝ) ≤ (N : ℝ) ^ 3 / 6 := by
  have h1 := six_mul_choose_three_le_pow N
  have h2 : (6 : ℝ) * ((N.choose 3 : ℕ) : ℝ) ≤ (N : ℝ) ^ 3 := by exact_mod_cast h1
  refine (le_div_iff₀ (by norm_num : (0 : ℝ) < 6)).mpr ?_
  linarith only [h2]

/-- Positivity of the corrected global constants (R-COCYCLE-SCHEDULE-1). -/
theorem global_schedule_constants_pos (M : ℕ) (hM : 3 ≤ M) (C₁ δ₁ : ℝ)
    (hC₁ : 0 < C₁) (hδ₁ : 0 < δ₁) :
    2 ≤ 10 * M ^ 3 ∧ 1 ≤ max C₁ 1 ∧ 1 ≤ (max C₁ 1 + 1) ^ (M ^ 3) ∧
    0 < min (δ₁ / 2) (1 / (100 * (M : ℝ) ^ 3)) ∧
    0 < min (δ₁ / 2) (1 / (100 * (M : ℝ) ^ 3)) / (max C₁ 1 + 1) ^ (M ^ 3) := by
  have hMpos : 0 < M := by omega
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hM3 : 0 < M ^ 3 := pow_pos hMpos 3
  have hmax : 1 ≤ max C₁ 1 := le_max_right C₁ 1
  have hmaxpos : 0 < max C₁ 1 := lt_of_lt_of_le hC₁ (le_max_left C₁ 1)
  have hL1 : 1 ≤ max C₁ 1 + 1 := by linarith only [hmax]
  have hLpos : 0 < max C₁ 1 + 1 := by linarith only [hmaxpos]
  have hpow : 0 < (max C₁ 1 + 1) ^ (M ^ 3) := pow_pos hLpos _
  have h100 : (0 : ℝ) < 100 * (M : ℝ) ^ 3 := mul_pos (by norm_num) (pow_pos hMR 3)
  have hmin : 0 < min (δ₁ / 2) (1 / (100 * (M : ℝ) ^ 3)) :=
    lt_min (half_pos hδ₁) (div_pos one_pos h100)
  refine ⟨?_, hmax, one_le_pow₀ hL1, hmin, div_pos hmin hpow⟩
  omega

/-- Monotone growth of `L ^ k * β` for `k ≤ m` and the first error bound, for an
abstract base `L ≥ 1`, cap `b` and (possibly zero) `β`; no division by `β`. -/
private theorem error_schedule_core (L b β : ℝ) (m k : ℕ) (hL : 1 ≤ L)
    (hβ₀ : 0 ≤ β) (hkm : k ≤ m) (hpow : 0 < L ^ m) (hβ : β < b / L ^ m) :
    0 ≤ L ^ k * β ∧ β ≤ L ^ k * β ∧ L ^ k * β ≤ L ^ m * β ∧ L ^ k * β < b := by
  have hL0 : 0 ≤ L := le_trans zero_le_one hL
  have h1 : 0 ≤ L ^ k * β := mul_nonneg (pow_nonneg hL0 k) hβ₀
  have h2 : β ≤ L ^ k * β := le_mul_of_one_le_left hβ₀ (one_le_pow₀ hL)
  have h3 : L ^ k * β ≤ L ^ m * β :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hkm) hβ₀
  have h4 : L ^ m * β < b := by
    have h := (lt_div_iff₀ hpow).mp hβ
    calc L ^ m * β = β * L ^ m := mul_comm _ _
      _ < b := h
  exact ⟨h1, h2, h3, lt_of_le_of_lt h3 h4⟩

/-- The three numerical consequences of `e < min (δ₁ / 2) (1 / (100 M ^ 3))`
with `3 ≤ N ≤ M` and `0 ≤ e`. -/
private theorem error_schedule_numeric (e δ₁ : ℝ) (M N : ℕ) (hN : 3 ≤ N)
    (hNM : N ≤ M) (hδ₁ : 0 < δ₁) (he0 : 0 ≤ e)
    (he : e < min (δ₁ / 2) (1 / (100 * (M : ℝ) ^ 3))) :
    e < δ₁ ∧ e < 1 / 4 ∧ 4 * e < 1 / (2 * (N : ℝ) ^ 3) := by
  have hmin1 : min (δ₁ / 2) (1 / (100 * (M : ℝ) ^ 3)) ≤ δ₁ / 2 := min_le_left _ _
  have hmin2 : min (δ₁ / 2) (1 / (100 * (M : ℝ) ^ 3)) ≤ 1 / (100 * (M : ℝ) ^ 3) :=
    min_le_right _ _
  have hM3 : 3 ≤ M := le_trans hN hNM
  have hMR : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM3
  have hNR : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNMR : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hNM
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith only [hNR]
  have hX : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos hNpos 3
  have hXY : (N : ℝ) ^ 3 ≤ (M : ℝ) ^ 3 := pow_le_pow_left₀ hNpos.le hNMR 3
  have hY27 : (27 : ℝ) ≤ (M : ℝ) ^ 3 :=
    calc (27 : ℝ) = 3 ^ 3 := by norm_num
      _ ≤ (M : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hMR 3
  have hY100 : (0 : ℝ) < 100 * (M : ℝ) ^ 3 := by linarith only [hY27]
  have he' : e < 1 / (100 * (M : ℝ) ^ 3) := lt_of_lt_of_le he hmin2
  refine ⟨?_, ?_, ?_⟩
  · have hhalf : δ₁ / 2 < δ₁ := half_lt_self hδ₁
    linarith only [he, hmin1, hhalf]
  · have hsmall : 1 / (100 * (M : ℝ) ^ 3) ≤ 1 / 2700 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [hY27])
    linarith only [he', hsmall]
  · have he'' : e * (100 * (M : ℝ) ^ 3) < 1 := (lt_div_iff₀ hY100).mp he'
    have hprod : 0 ≤ e * ((M : ℝ) ^ 3 - (N : ℝ) ^ 3) :=
      mul_nonneg he0 (sub_nonneg.mpr hXY)
    have h2X : (0 : ℝ) < 2 * (N : ℝ) ^ 3 := mul_pos (by norm_num) hX
    rw [lt_div_iff₀ h2X]
    linarith only [he'', hprod]

/-- The error schedule `e_k = (L+1)^k β` (R-COCYCLE-SCHEDULE-1), including `β = 0`. -/
theorem global_error_schedule (M N : ℕ) (hN : 3 ≤ N) (hNM : N ≤ M)
    (C₁ δ₁ β : ℝ) (hC₁ : 0 < C₁) (hδ₁ : 0 < δ₁) (hβ₀ : 0 ≤ β)
    (hβ : β < min (δ₁ / 2) (1 / (100 * (M : ℝ) ^ 3)) / (max C₁ 1 + 1) ^ (M ^ 3))
    (k : ℕ) (hk : k ≤ N.choose 3) :
    0 ≤ (max C₁ 1 + 1) ^ k * β ∧
    β ≤ (max C₁ 1 + 1) ^ k * β ∧
    (max C₁ 1 + 1) ^ k * β ≤ (max C₁ 1 + 1) ^ (M ^ 3) * β ∧
    (max C₁ 1 + 1) ^ k * β < δ₁ ∧
    (max C₁ 1 + 1) ^ k * β < 1 / 4 ∧
    4 * ((max C₁ 1 + 1) ^ k * β) < 1 / (2 * (N : ℝ) ^ 3) := by
  have hmax : 1 ≤ max C₁ 1 := le_max_right C₁ 1
  have hmaxpos : 0 < max C₁ 1 := lt_of_lt_of_le hC₁ (le_max_left C₁ 1)
  have hL1 : 1 ≤ max C₁ 1 + 1 := by linarith only [hmax]
  have hLpos : 0 < max C₁ 1 + 1 := by linarith only [hmaxpos]
  have hpow : 0 < (max C₁ 1 + 1) ^ (M ^ 3) := pow_pos hLpos _
  have hkM : k ≤ M ^ 3 :=
    hk.trans ((choose_three_le_pow_nat N).trans (Nat.pow_le_pow_left hNM 3))
  obtain ⟨h0, h1, h2, h3⟩ := error_schedule_core (max C₁ 1 + 1)
    (min (δ₁ / 2) (1 / (100 * (M : ℝ) ^ 3))) β (M ^ 3) k hL1 hβ₀ hkM hpow hβ
  obtain ⟨h4, h5, h6⟩ :=
    error_schedule_numeric ((max C₁ 1 + 1) ^ k * β) δ₁ M N hN hNM hδ₁ h0 h3
  exact ⟨h0, h1, h2, h4, h5, h6⟩

/-- The radius schedule `r_k = 33/4 - k/N^3` stays in `[97/12, 33/4]`. -/
theorem global_radius_schedule (N : ℕ) (hN : 3 ≤ N) (k : ℕ) (hk : k ≤ N.choose 3) :
    (97 / 12 : ℝ) ≤ 33 / 4 - (k : ℝ) / (N : ℝ) ^ 3 ∧
    33 / 4 - (k : ℝ) / (N : ℝ) ^ 3 ≤ 33 / 4 ∧
    8 < 33 / 4 - (k : ℝ) / (N : ℝ) ^ 3 := by
  have hNR : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith only [hNR]
  have hX : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos hNpos 3
  have hk1 : (k : ℝ) ≤ ((N.choose 3 : ℕ) : ℝ) := by exact_mod_cast hk
  have hk2 : (k : ℝ) ≤ (N : ℝ) ^ 3 / 6 := hk1.trans (choose_three_le_cube_div_six N)
  have hq0 : 0 ≤ (k : ℝ) / (N : ℝ) ^ 3 := div_nonneg (Nat.cast_nonneg k) hX.le
  have hq : (k : ℝ) / (N : ℝ) ^ 3 ≤ 1 / 6 := by
    rw [div_le_iff₀ hX]
    linarith only [hk2]
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hq]
  · linarith only [hq0]
  · linarith only [hq]

/-- Core of the radius step for an abstract radius `r ≤ 33/4` and `0 < X ≤ Y`:
`r - 1/X ≤ (1 - 1/(10 Y)) r`, i.e. `r/(10 Y) ≤ 1/X`. -/
private theorem radius_step_core (r X Y : ℝ) (hr : r ≤ 33 / 4) (hX : 0 < X)
    (hXY : X ≤ Y) : r - 1 / X ≤ (1 - 1 / (10 * Y)) * r := by
  have hY : 0 < Y := lt_of_lt_of_le hX hXY
  have h10Y : 0 < 10 * Y := by linarith only [hY]
  have h1 : r * X ≤ 33 / 4 * X := mul_le_mul_of_nonneg_right hr hX.le
  have key : r / (10 * Y) ≤ 1 / X := by
    rw [div_le_div_iff₀ h10Y hX]
    linarith only [h1, hXY, hY]
  have hrhs : (1 - 1 / (10 * Y)) * r = r - r / (10 * Y) := by ring
  rw [hrhs]
  linarith only [key]

/-- One application of the local theorem with `P = 10 M^3` shrinks `r_k` to at least `r_(k+1)`. -/
theorem global_radius_step (M N : ℕ) (hN : 3 ≤ N) (hNM : N ≤ M) (k : ℕ) :
    33 / 4 - ((k + 1 : ℕ) : ℝ) / (N : ℝ) ^ 3 ≤
      (1 - 1 / ((10 * M ^ 3 : ℕ) : ℝ)) * (33 / 4 - (k : ℝ) / (N : ℝ) ^ 3) := by
  have hNR : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNMR : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hNM
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith only [hNR]
  have hX : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos hNpos 3
  have hXY : (N : ℝ) ^ 3 ≤ (M : ℝ) ^ 3 := pow_le_pow_left₀ hNpos.le hNMR 3
  have hq0 : 0 ≤ (k : ℝ) / (N : ℝ) ^ 3 := div_nonneg (Nat.cast_nonneg k) hX.le
  have hr : 33 / 4 - (k : ℝ) / (N : ℝ) ^ 3 ≤ 33 / 4 := by linarith only [hq0]
  have hcore := radius_step_core (33 / 4 - (k : ℝ) / (N : ℝ) ^ 3) ((N : ℝ) ^ 3)
    ((M : ℝ) ^ 3) hr hX hXY
  have hc1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
    push_cast; ring
  have hc2 : ((10 * M ^ 3 : ℕ) : ℝ) = 10 * (M : ℝ) ^ 3 := by
    push_cast; ring
  have hstep : 33 / 4 - ((k + 1 : ℕ) : ℝ) / (N : ℝ) ^ 3 =
      (33 / 4 - (k : ℝ) / (N : ℝ) ^ 3) - 1 / (N : ℝ) ^ 3 := by
    rw [hc1]
    ring
  have hfin : (1 - 1 / (10 * (M : ℝ) ^ 3)) * (33 / 4 - (k : ℝ) / (N : ℝ) ^ 3) =
      (1 - 1 / ((10 * M ^ 3 : ℕ) : ℝ)) * (33 / 4 - (k : ℝ) / (N : ℝ) ^ 3) := by
    rw [hc2]
  exact hstep.trans_le (hcore.trans_eq hfin)

end ReifenbergCheegerColding
