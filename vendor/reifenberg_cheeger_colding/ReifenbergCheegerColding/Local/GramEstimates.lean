/-
Copyright (c) 2026 Gioacchino Antonelli.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-! Elementary Gram-entry bounds for the normalized radius-two rigidity argument.
Only distance distortion and the value at zero are assumed. -/

public section
open Set Metric

namespace ReifenbergCheegerColding

private theorem abs_sq_sub_sq_le_of_nonneg {a b δ M : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (hsum : a + b ≤ M) (hclose : |a - b| ≤ δ) :
    |a ^ 2 - b ^ 2| ≤ M * δ := by
  calc
    |a ^ 2 - b ^ 2| = (a + b) * |a - b| := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
    _ ≤ (a + b) * δ := mul_le_mul_of_nonneg_left hclose (add_nonneg ha hb)
    _ ≤ M * δ := mul_le_mul_of_nonneg_right hsum hδ

/-- Three distance errors control the inner-product error for two unit-bounded
source vectors. This is polarization with all squared-distance bounds derived. -/
theorem inner_distortion_of_norm_distortion
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : E} {u v : F} {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hux : |‖u‖ - ‖x‖| ≤ δ) (hvy : |‖v‖ - ‖y‖| ≤ δ)
    (huv : |dist u v - dist x y| ≤ δ) :
    |inner ℝ u v - inner ℝ x y| ≤ 6 * δ := by
  have hu : ‖u‖ ≤ 2 := by linarith only [(abs_le.mp hux).2, hx, hδ₁]
  have hv : ‖v‖ ≤ 2 := by linarith only [(abs_le.mp hvy).2, hy, hδ₁]
  have hxy : dist x y ≤ 2 := by
    have ht := dist_triangle x 0 y
    rw [dist_zero_right, dist_zero_left] at ht
    linarith only [ht, hx, hy]
  have huv₃ : dist u v ≤ 3 := by
    linarith only [(abs_le.mp huv).2, hxy, hδ₁]
  have hu_sq := abs_le.mp (abs_sq_sub_sq_le_of_nonneg
    (norm_nonneg u) (norm_nonneg x) hδ
    (show ‖u‖ + ‖x‖ ≤ 3 by linarith only [hu, hx]) hux)
  have hv_sq := abs_le.mp (abs_sq_sub_sq_le_of_nonneg
    (norm_nonneg v) (norm_nonneg y) hδ
    (show ‖v‖ + ‖y‖ ≤ 3 by linarith only [hv, hy]) hvy)
  have hd_sq := abs_le.mp (abs_sq_sub_sq_le_of_nonneg
    (dist_nonneg : 0 ≤ dist u v) (dist_nonneg : 0 ≤ dist x y) hδ
    (show dist u v + dist x y ≤ 5 by linarith only [huv₃, hxy]) huv)
  simp only [dist_eq_norm, norm_sub_sq_real] at hd_sq
  rw [abs_le]
  constructor <;> linarith only [hu_sq.1, hu_sq.2, hv_sq.1, hv_sq.2,
    hd_sq.1, hd_sq.2, hδ]

/-- The standard basis vectors lie strictly inside the radius-two open ball. -/
theorem basisFun_mem_ball_two (n : ℕ) (i : Fin n) :
    EuclideanSpace.basisFun (Fin n) ℝ i ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2 := by
  rw [Metric.mem_ball, dist_zero_right, (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one]
  norm_num

/-- The images of the canonical basis under a normalized almost-isometry have
norm at most two and Gram entries within `6 * δ` of the identity. The map is
arbitrary on the full open radius-two ball; no independence or regularity is
assumed, and dimension zero is included. -/
theorem gram_entries_of_ball_two_distortion
    (n : ℕ) (f : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2 →
      EuclideanSpace ℝ (Fin n)) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hzero : f ⟨0, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 2)⟩ = 0)
    (hdist : ∀ x y, |dist (f x) (f y) - dist x y| ≤ δ) :
    let e : Fin n → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2 :=
      fun i => ⟨EuclideanSpace.basisFun (Fin n) ℝ i, basisFun_mem_ball_two n i⟩
    (∀ i, ‖f (e i)‖ ≤ 2) ∧
      ∀ i j, |inner ℝ (f (e i)) (f (e j)) - (if i = j then 1 else 0)| ≤ 6 * δ := by
  let e : Fin n → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2 :=
    fun i => ⟨EuclideanSpace.basisFun (Fin n) ℝ i, basisFun_mem_ball_two n i⟩
  change (∀ i, ‖f (e i)‖ ≤ 2) ∧
    ∀ i j, |inner ℝ (f (e i)) (f (e j)) - (if i = j then 1 else 0)| ≤ 6 * δ
  have hnorm (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2) :
      |‖f x‖ - ‖(x : EuclideanSpace ℝ (Fin n))‖| ≤ δ := by
    have hh := hdist x ⟨0, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 2)⟩
    rw [hzero, dist_zero_right] at hh
    change |‖f x‖ - dist (x : EuclideanSpace ℝ (Fin n)) 0| ≤ δ at hh
    simpa only [dist_zero_right] using hh
  have he (i : Fin n) : ‖(e i : EuclideanSpace ℝ (Fin n))‖ = 1 :=
    (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one i
  constructor
  · intro i
    have hh := (abs_le.mp (hnorm (e i))).2
    rw [he i] at hh
    linarith only [hh, hδ₁]
  · intro i j
    have hh := inner_distortion_of_norm_distortion hδ hδ₁
      (le_of_eq (he i)) (le_of_eq (he j)) (hnorm (e i)) (hnorm (e j)) (hdist (e i) (e j))
    have hij : inner ℝ (e i : EuclideanSpace ℝ (Fin n))
        (e j : EuclideanSpace ℝ (Fin n)) = if i = j then 1 else 0 :=
      orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal i j
    simpa only [hij] using hh

end ReifenbergCheegerColding
