module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
namespace ReifenbergCheegerColding

/-- Explicit radius and error margins for the corrected local cocycle argument.
This numerical lemma constructs no maps and assumes no cocycle law. -/
theorem cocycle_radius_margins
    (P r t D ε : ℝ) (hP : 2 ≤ P) (hr : 2 ≤ r) (ht : 0 < t)
    (hD : 1 ≤ D) (hε : 0 ≤ ε) (hsmall : ε < 1 / (2 * P * (4 + 3 * D))) :
    0 < (1 - 1 / P) * r * t ∧
      (1 - 1 / P) * r * t < (1 - 3 / (4 * P)) * r * t ∧
      (1 - 3 / (4 * P)) * r * t < (1 - 1 / (2 * P)) * r * t ∧
      (1 - 1 / (2 * P)) * r * t < r * t ∧
      0 < r * t / (4 * P) ∧
      (1 - 3 / (4 * P)) * r * t - r * t / (4 * P) =
        (1 - 1 / P) * r * t ∧
      (1 - 1 / (2 * P)) * r * t - (1 - 3 / (4 * P)) * r * t =
        r * t / (4 * P) ∧
      D * ε * t < r * t / (4 * P) ∧
      (4 + 3 * D) * ε * t < r * t / (4 * P) := by
  have hPpos : 0 < P := by linarith only [hP]
  have hrpos : 0 < r := by linarith only [hr]
  have h4P : 0 < 4 * P := by positivity
  have h2P : 0 < 2 * P := by positivity
  have hK : 0 < 4 + 3 * D := by linarith only [hD]
  have hq : 0 < r * t / (4 * P) := div_pos (mul_pos hrpos ht) h4P
  have hT : 0 < (1 - 1 / P) * r * t := by
    apply mul_pos (mul_pos _ hrpos) ht
    apply sub_pos.mpr
    apply (div_lt_iff₀ hPpos).mpr
    linarith only [hP]
  have hRT : (1 - 3 / (4 * P)) * r * t - r * t / (4 * P) =
      (1 - 1 / P) * r * t := by field_simp; ring
  have hSR : (1 - 1 / (2 * P)) * r * t - (1 - 3 / (4 * P)) * r * t =
      r * t / (4 * P) := by field_simp; ring
  have hBS : r * t - (1 - 1 / (2 * P)) * r * t =
      2 * (r * t / (4 * P)) := by field_simp; ring
  have hden : 0 < 2 * P * (4 + 3 * D) := mul_pos h2P hK
  have hm := (lt_div_iff₀ hden).mp hsmall
  have hbase : (4 + 3 * D) * ε < 1 / (2 * P) := by
    apply (lt_div_iff₀ h2P).mpr
    nlinarith only [hm]
  have hupper : (1 / (2 * P)) * t ≤ r * t / (4 * P) := by
    apply (le_div_iff₀ h4P).mpr
    have heq : (1 / (2 * P) * t) * (4 * P) = 2 * t := by
      field_simp
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hr ht.le
  have hbudget : (4 + 3 * D) * ε * t < r * t / (4 * P) :=
    (mul_lt_mul_of_pos_right hbase ht).trans_le hupper
  refine ⟨hT, ?_, ?_, ?_, hq, hRT, hSR, ?_, hbudget⟩
  · linarith only [hRT, hq]
  · linarith only [hSR, hq]
  · linarith only [hBS, hq]
  · apply lt_of_le_of_lt _ hbudget
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hD] : D ≤ 4 + 3 * D) hε) ht.le

end ReifenbergCheegerColding
