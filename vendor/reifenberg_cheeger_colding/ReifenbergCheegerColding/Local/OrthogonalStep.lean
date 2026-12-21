/-
Copyright (c) 2026 Gioacchino Antonelli.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One quantitative orthogonal-extension step for a finite frame. -/

public section

namespace ReifenbergCheegerColding

private theorem dist_inv_norm_smul_self
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E} (hw : w ≠ 0) :
    dist (‖w‖⁻¹ • w) w = |‖w‖ - 1| := by
  let u : E := ‖w‖⁻¹ • w
  have hu : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hw
  have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hwu : ‖w‖ • u = w := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hnorm, one_smul]
  have hdiff : u - w = (1 - ‖w‖) • u := by
    rw [sub_smul, one_smul, hwu]
  change dist u w = |‖w‖ - 1|
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, hu, mul_one, abs_sub_comm]

/-- Subtracting the projections onto a finite orthonormal family and normalizing
produces an orthogonal unit vector with a controlled displacement. This is an
induction step, with no assumption of independence for the enlarged family. -/
theorem exists_unit_orthogonal_close_of_small_projections
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q : ι → E) (hq : Orthonormal ℝ q) (v : E) {δ η : ℝ}
    (_hδ : 0 ≤ δ) (_hη : 0 ≤ η)
    (hnorm : |‖v‖ - 1| ≤ δ) (hinner : ∀ i, |inner ℝ (q i) v| ≤ η)
    (hsmall : (Fintype.card ι : ℝ) * η + δ < 1) :
    ∃ u : E, ‖u‖ = 1 ∧ (∀ i, inner ℝ (q i) u = 0) ∧
      dist u v ≤ 2 * (Fintype.card ι : ℝ) * η + δ := by
  classical
  let p : E := ∑ i : ι, inner ℝ (q i) v • q i
  let w : E := v - p
  have hp : ‖p‖ ≤ (Fintype.card ι : ℝ) * η := by
    calc
      ‖p‖ ≤ ∑ i : ι, ‖inner ℝ (q i) v • q i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, η := Finset.sum_le_sum (fun i _ => by
        simpa only [norm_smul, Real.norm_eq_abs, hq.norm_eq_one i, mul_one] using hinner i)
      _ = (Fintype.card ι : ℝ) * η := by simp only [Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
  have hwv : ‖w - v‖ ≤ (Fintype.card ι : ℝ) * η := by
    have hh : w - v = -p := by dsimp only [w]; abel
    rw [hh, norm_neg]
    exact hp
  have hunitError : |‖w‖ - 1| ≤ (Fintype.card ι : ℝ) * η + δ := by
    calc
      |‖w‖ - 1| = |(‖w‖ - ‖v‖) + (‖v‖ - 1)| := by congr 1; ring
      _ ≤ |‖w‖ - ‖v‖| + |‖v‖ - 1| := abs_add_le _ _
      _ ≤ ‖w - v‖ + δ := add_le_add (abs_norm_sub_norm_le w v) hnorm
      _ ≤ (Fintype.card ι : ℝ) * η + δ := add_le_add hwv le_rfl
  have hwpos : 0 < ‖w‖ := by
    linarith only [(abs_le.mp hunitError).1, hsmall]
  have hw : w ≠ 0 := norm_pos_iff.mp hwpos
  have horth (i : ι) : inner ℝ (q i) w = 0 := by
    dsimp only [w, p]
    rw [inner_sub_right, hq.inner_right_fintype (fun j => inner ℝ (q j) v) i, sub_self]
  refine ⟨‖w‖⁻¹ • w, norm_smul_inv_norm (𝕜 := ℝ) hw, ?_, ?_⟩
  · intro i
    rw [inner_smul_right, horth i, mul_zero]
  · have ht := dist_triangle (‖w‖⁻¹ • w) w v
    rw [dist_inv_norm_smul_self hw, dist_eq_norm w v] at ht
    linarith only [ht, hunitError, hwv]

end ReifenbergCheegerColding
