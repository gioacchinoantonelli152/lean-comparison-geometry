/-
Copyright (c) 2026 Gioacchino Antonelli.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-! Full-ball inner-product distortion for the normalized radius-two map.
The norm errors are derived from the actual map's zero value and distortion. -/

public section
open Set Metric

namespace ReifenbergCheegerColding

private theorem abs_sq_sub_sq_le_of_sum_bound {a b δ M : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (hsum : a + b ≤ M) (hclose : |a - b| ≤ δ) :
    |a ^ 2 - b ^ 2| ≤ M * δ := by
  calc
    |a ^ 2 - b ^ 2| = (a + b) * |a - b| := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
    _ ≤ (a + b) * δ := mul_le_mul_of_nonneg_left hclose (add_nonneg ha hb)
    _ ≤ M * δ := mul_le_mul_of_nonneg_right hsum hδ

private theorem inner_distortion_of_bounded_norms
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : E} {u v : F} {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2)
    (hux : |‖u‖ - ‖x‖| ≤ δ) (hvy : |‖v‖ - ‖y‖| ≤ δ)
    (huv : |dist u v - dist x y| ≤ δ) :
    |inner ℝ u v - inner ℝ x y| ≤ 10 * δ := by
  have hu : ‖u‖ ≤ 3 := by linarith only [(abs_le.mp hux).2, hx, hδ₁]
  have hv : ‖v‖ ≤ 3 := by linarith only [(abs_le.mp hvy).2, hy, hδ₁]
  have hxy : dist x y ≤ 4 := by
    have ht := dist_triangle x 0 y
    rw [dist_zero_right, dist_zero_left] at ht
    linarith only [ht, hx, hy]
  have huv₅ : dist u v ≤ 5 := by
    linarith only [(abs_le.mp huv).2, hxy, hδ₁]
  have hu_sq := abs_le.mp (abs_sq_sub_sq_le_of_sum_bound
    (norm_nonneg u) (norm_nonneg x) hδ
    (show ‖u‖ + ‖x‖ ≤ 5 by linarith only [hu, hx]) hux)
  have hv_sq := abs_le.mp (abs_sq_sub_sq_le_of_sum_bound
    (norm_nonneg v) (norm_nonneg y) hδ
    (show ‖v‖ + ‖y‖ ≤ 5 by linarith only [hv, hy]) hvy)
  have hd_sq := abs_le.mp (abs_sq_sub_sq_le_of_sum_bound
    (dist_nonneg : 0 ≤ dist u v) (dist_nonneg : 0 ≤ dist x y) hδ
    (show dist u v + dist x y ≤ 9 by linarith only [huv₅, hxy]) huv)
  simp only [dist_eq_norm, norm_sub_sq_real] at hd_sq
  rw [abs_le]
  constructor <;> linarith only [hu_sq.1, hu_sq.2, hv_sq.1, hv_sq.2,
    hd_sq.1, hd_sq.2, hδ]

/-- An actual map on the full radius-two Euclidean ball fixing zero and having
absolute distance distortion at most δ has inner-product distortion at most
10δ on every pair of ball points. No nearby frame or independence is assumed. -/
theorem inner_distortion_of_ball_two_distortion
    (n : ℕ) (f : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2 →
      EuclideanSpace ℝ (Fin n)) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hzero : f ⟨0, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 2)⟩ = 0)
    (hdist : ∀ x y, |dist (f x) (f y) - dist x y| ≤ δ) :
    ∀ x y, |inner ℝ (f x) (f y) -
      inner ℝ (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n))| ≤
        10 * δ := by
  have hnorm (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2) :
      |‖f x‖ - ‖(x : EuclideanSpace ℝ (Fin n))‖| ≤ δ := by
    have hh := hdist x ⟨0, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 2)⟩
    rw [hzero, dist_zero_right] at hh
    change |‖f x‖ - dist (x : EuclideanSpace ℝ (Fin n)) 0| ≤ δ at hh
    simpa only [dist_zero_right] using hh
  have hball (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2) :
      ‖(x : EuclideanSpace ℝ (Fin n))‖ ≤ 2 := by
    exact (show ‖(x : EuclideanSpace ℝ (Fin n))‖ < 2 by
      simpa only [Metric.mem_ball, dist_zero_right] using x.property).le
  intro x y
  exact inner_distortion_of_bounded_norms hδ hδ₁
    (hball x) (hball y) (hnorm x) (hnorm y) (hdist x y)

end ReifenbergCheegerColding
