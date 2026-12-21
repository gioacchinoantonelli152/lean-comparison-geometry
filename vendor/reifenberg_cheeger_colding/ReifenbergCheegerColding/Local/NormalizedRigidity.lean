/-
Copyright (c) 2026 Gioacchino Antonelli.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ReifenbergCheegerColding.Local.NearFrame
public import ReifenbergCheegerColding.Local.BallInner
public import ReifenbergCheegerColding.Local.GramEstimates
public import ReifenbergCheegerColding.Local.OperatorEntries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quantitative Euclidean rigidity on the normalized open radius-two ball.
The orthonormal basis is constructed from the actual map's distance distortion.
This is the small-error normalized step, before scaling and translation. -/

public section
open Set Metric

namespace ReifenbergCheegerColding

/-- Every sufficiently accurate normalized almost-isometry on the entire open
radius-two Euclidean ball is uniformly close to a global linear isometry
equivalence. Both positive constants depend only on dimension. -/
theorem exists_linear_isometry_close_of_ball_two_distortion (n : ℕ) :
    ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧
      ∀ (f : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2 →
        EuclideanSpace ℝ (Fin n)) (δ : ℝ),
        0 ≤ δ → δ ≤ δ₀ →
        f ⟨0, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 2)⟩ = 0 →
        (∀ x y, |dist (f x) (f y) - dist x y| ≤ δ) →
        ∃ Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
          ∀ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2,
            dist (Q (x : EuclideanSpace ℝ (Fin n))) (f x) ≤ C * δ := by
  obtain ⟨Cf, τ₀, hCf, hτ₀, hframe⟩ := exists_near_orthonormal_basis_of_gram_defect n
  let D : ℝ := 18 * Cf + 10
  have hD : 0 < D := by dsimp only [D]; linarith only [hCf]
  refine ⟨1 + Real.sqrt n * D, min 1 (τ₀ / 6), ?_, ?_, ?_⟩
  · exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Real.sqrt_nonneg _) hD.le)
  · exact lt_min_iff.mpr ⟨by norm_num, div_pos hτ₀ (by norm_num)⟩
  · intro f δ hδ hδsmall hzero hdist
    have hδ₁ : δ ≤ 1 := (le_min_iff.mp hδsmall).1
    have hτ : 0 ≤ 6 * δ := mul_nonneg (by norm_num) hδ
    have hτsmall : 6 * δ ≤ τ₀ := by
      have hh := (le_div_iff₀ (by norm_num : (0 : ℝ) < 6)).mp (le_min_iff.mp hδsmall).2
      simpa only [mul_comm] using hh
    let e : Fin n → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2 :=
      fun i => ⟨EuclideanSpace.basisFun (Fin n) ℝ i, basisFun_mem_ball_two n i⟩
    have hgram : ∀ i j,
        |inner ℝ (f (e i)) (f (e j)) - (if i = j then 1 else 0)| ≤ 6 * δ :=
      (gram_entries_of_ball_two_distortion n f hδ hδ₁ hzero hdist).2
    obtain ⟨b, hb⟩ := hframe (fun i => f (e i)) (6 * δ) hτ hτsmall hgram
    let Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
      (EuclideanSpace.basisFun (Fin n) ℝ).equiv b (Equiv.refl (Fin n))
    have hQbasis (i : Fin n) : Q (EuclideanSpace.basisFun (Fin n) ℝ i) = b i :=
      (EuclideanSpace.basisFun (Fin n) ℝ).equiv_apply_basis b (Equiv.refl (Fin n)) i
    have hQinner (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
        inner ℝ (b i) (Q x) = inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i) x := by
      rw [← hQbasis i]
      exact Q.inner_map_map _ _
    have hbe (i : Fin n) : ‖b i - f (e i)‖ ≤ 6 * Cf * δ := by
      calc
        ‖b i - f (e i)‖ ≤ Cf * (6 * δ) := by simpa only [dist_eq_norm] using hb i
        _ = 6 * Cf * δ := by ring
    have hfull := inner_distortion_of_ball_two_distortion n f hδ hδ₁ hzero hdist
    refine ⟨Q, ?_⟩
    intro x
    have hx : ‖(x : EuclideanSpace ℝ (Fin n))‖ ≤ 2 := by
      exact (show ‖(x : EuclideanSpace ℝ (Fin n))‖ < 2 by
        simpa only [Metric.mem_ball, dist_zero_right] using x.property).le
    have hfx : ‖f x‖ ≤ 3 := by
      have hh := hdist x ⟨0, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 2)⟩
      rw [hzero, dist_zero_right] at hh
      change |‖f x‖ - dist (x : EuclideanSpace ℝ (Fin n)) 0| ≤ δ at hh
      rw [dist_zero_right] at hh
      linarith only [(abs_le.mp hh).2, hx, hδ₁]
    have hcoord (i : Fin n) :
        |b.repr (f x - Q (x : EuclideanSpace ℝ (Fin n))) i| ≤ D * δ := by
      rw [b.repr_apply_apply, inner_sub_right, hQinner]
      have herror : |inner ℝ (b i - f (e i)) (f x)| ≤ 18 * Cf * δ := by
        calc
          |inner ℝ (b i - f (e i)) (f x)| ≤ ‖b i - f (e i)‖ * ‖f x‖ :=
            abs_real_inner_le_norm _ _
          _ ≤ (6 * Cf * δ) * 3 :=
            mul_le_mul (hbe i) hfx (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hCf.le) hδ)
          _ = 18 * Cf * δ := by ring
      have hfinner : |inner ℝ (f (e i)) (f x) -
          inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i) (x : EuclideanSpace ℝ (Fin n))| ≤
          10 * δ := hfull (e i) x
      have hsplit : inner ℝ (b i) (f x) -
          inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i) (x : EuclideanSpace ℝ (Fin n)) =
          inner ℝ (b i - f (e i)) (f x) +
            (inner ℝ (f (e i)) (f x) -
              inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i) (x : EuclideanSpace ℝ (Fin n))) := by
        rw [inner_sub_left]
        ring
      rw [hsplit]
      have hscale : 18 * Cf * δ + 10 * δ = D * δ := by dsimp only [D]; ring
      exact (abs_add_le _ _).trans (by
        simpa only [hscale] using add_le_add herror hfinner)
    have hnorm := norm_le_sqrt_dim_mul_of_coordinate_bound n
      (b.repr (f x - Q (x : EuclideanSpace ℝ (Fin n)))) (mul_nonneg hD.le hδ) hcoord
    calc
      dist (Q (x : EuclideanSpace ℝ (Fin n))) (f x) =
          ‖f x - Q (x : EuclideanSpace ℝ (Fin n))‖ := by rw [dist_comm, dist_eq_norm]
      _ ≤ Real.sqrt n * (D * δ) := by simpa only [b.repr.norm_map] using hnorm
      _ = (Real.sqrt n * D) * δ := (mul_assoc _ _ _).symm
      _ ≤ (1 + Real.sqrt n * D) * δ :=
        mul_le_mul_of_nonneg_right (by linarith) hδ

end ReifenbergCheegerColding
