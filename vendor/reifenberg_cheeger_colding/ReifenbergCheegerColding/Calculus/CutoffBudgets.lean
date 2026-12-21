module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
namespace ReifenbergCheegerColding

/-- A single explicit threshold and amplification control the first- and
second-order cutoff inverse budgets, including the zero error endpoint. -/
theorem cutoff_inverse_budgets_le
    (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hsmall : ε < 1 / (2 * (C + 1))) :
    0 < 1 / (2 * (C + 1)) ∧ 1 / (2 * (C + 1)) < 1 ∧
      0 < 8 * (3 * C + 1) ∧ (C + 1) * ε < 1 ∧
      ε ≤ (8 * (3 * C + 1)) * ε ∧
      (C + 1) * ε ≤ (8 * (3 * C + 1)) * ε ∧
      (3 * C + 1) * ε ≤ (8 * (3 * C + 1)) * ε ∧
      ((C + 1) * ε) / (1 - (C + 1) * ε) ≤ (8 * (3 * C + 1)) * ε ∧
      ((3 * C + 1) * ε) / (1 - (C + 1) * ε) ^ 3 ≤
        (8 * (3 * C + 1)) * ε := by
  have hden : 0 < 2 * (C + 1) := by positivity
  have hm := (lt_div_iff₀ hden).mp hsmall
  have hc0 : 0 ≤ (C + 1) * ε := mul_nonneg (by linarith only [hC]) hε
  have hhalf : (C + 1) * ε < 1 / 2 := by nlinarith only [hm]
  have hd : 0 < 1 - (C + 1) * ε := by linarith only [hhalf]
  have hi : (1 - (C + 1) * ε)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hd).mpr
    linarith only [hhalf]
  have hi3 : ((1 - (C + 1) * ε)⁻¹) ^ 3 ≤ 8 := by
    have hh := pow_le_pow_left₀ (inv_nonneg.mpr hd.le) hi 3
    norm_num at hh ⊢
    exact hh
  have hM : 0 ≤ (3 * C + 1) * ε := mul_nonneg (by linarith only [hC]) hε
  refine ⟨by positivity, ?_, by positivity, by linarith only [hhalf], ?_, ?_, ?_, ?_, ?_⟩
  · apply (div_lt_iff₀ hden).mpr
    linarith only [hC]
  · calc
      ε = 1 * ε := (one_mul ε).symm
      _ ≤ (8 * (3 * C + 1)) * ε :=
        mul_le_mul_of_nonneg_right (by linarith only [hC]) hε
  · exact mul_le_mul_of_nonneg_right (by linarith only [hC]) hε
  · exact mul_le_mul_of_nonneg_right (by linarith only [hC]) hε
  · calc
      ((C + 1) * ε) / (1 - (C + 1) * ε) =
          ((C + 1) * ε) * (1 - (C + 1) * ε)⁻¹ := div_eq_mul_inv _ _
      _ ≤ ((C + 1) * ε) * 2 := mul_le_mul_of_nonneg_left hi hc0
      _ = (2 * (C + 1)) * ε := by ring
      _ ≤ (8 * (3 * C + 1)) * ε :=
        mul_le_mul_of_nonneg_right (by linarith only [hC]) hε
  · calc
      ((3 * C + 1) * ε) / (1 - (C + 1) * ε) ^ 3 =
          ((3 * C + 1) * ε) * ((1 - (C + 1) * ε)⁻¹) ^ 3 := by
            rw [div_eq_mul_inv, ← inv_pow]
      _ ≤ ((3 * C + 1) * ε) * 8 := mul_le_mul_of_nonneg_left hi3 hM
      _ = (8 * (3 * C + 1)) * ε := by ring

end ReifenbergCheegerColding
