module

public import ReifenbergCheegerColding.Local.NormalizedRigidity
public import ReifenbergCheegerColding.Metric.MapNormalization
public import Mathlib.Analysis.Normed.Group.AddTorsor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
open Metric
namespace ReifenbergCheegerColding

/-- Quantitative rigidity on every positive-radius open Euclidean ball, with
one global isometry matching the center and controlling the whole ball. -/
theorem euclidean_ball_rigidity_proof :
    ∀ (n : ℕ), ∃ C : ℝ, 0 < C ∧
    ∀ (t δ : ℝ) (ht : 0 < t), 0 < δ → δ < 1 →
      ∀ f : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) t → EuclideanSpace ℝ (Fin n),
        (∀ x y, |dist (f x) (f y) - dist x y| < δ * t) →
        ∃ I : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n),
          I 0 = f ⟨0, Metric.mem_ball_self ht⟩ ∧
          ∀ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) t,
            dist (I (x : EuclideanSpace ℝ (Fin n))) (f x) ≤ C * δ * t := by
  intro n
  obtain ⟨Cs, δ₀, hCs, hδ₀, hrigid⟩ :=
    exists_linear_isometry_close_of_ball_two_distortion n
  have hfrac : 0 < 6 / δ₀ := div_pos (by norm_num) hδ₀
  refine ⟨Cs + 6 / δ₀, add_pos hCs hfrac, ?_⟩
  intro t δ ht hδ hδone f hdist
  let x₀ : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) t :=
    ⟨0, Metric.mem_ball_self ht⟩
  let b := f x₀
  by_cases hsmall : 2 * δ ≤ δ₀
  · obtain ⟨a, ha, g, hgzero, hgdist, hreconstruct⟩ :=
      exists_centered_ball_two_map t ht δ f (fun x y => (hdist x y).le)
    obtain ⟨Q, hQ⟩ := hrigid g (2 * δ) (mul_nonneg (by norm_num) hδ.le)
      hsmall hgzero hgdist
    let I : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n) :=
      Q.toIsometryEquiv.trans (IsometryEquiv.vaddConst b)
    refine ⟨I, ?_, ?_⟩
    · change Q 0 + b = b
      rw [map_zero, zero_add]
    · intro x
      obtain ⟨y, rfl⟩ := a.surjective x
      have hscale : 0 < t / 2 := div_pos ht (by norm_num)
      change dist (Q (a y : EuclideanSpace ℝ (Fin n)) + b) (f (a y)) ≤ _
      rw [ha y, map_smul, hreconstruct y]
      change dist ((t / 2) • Q (y : EuclideanSpace ℝ (Fin n)) + b)
        ((t / 2) • g y + b) ≤ _
      calc
        dist ((t / 2) • Q (y : EuclideanSpace ℝ (Fin n)) + b)
            ((t / 2) • g y + b) =
            dist ((t / 2) • Q (y : EuclideanSpace ℝ (Fin n))) ((t / 2) • g y) :=
          dist_vadd_cancel_right _ _ _
        _ = (t / 2) * dist (Q (y : EuclideanSpace ℝ (Fin n))) (g y) := by
          rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hscale]
        _ ≤ (t / 2) * (Cs * (2 * δ)) := mul_le_mul_of_nonneg_left (hQ y) hscale.le
        _ = Cs * δ * t := by ring
        _ ≤ (Cs + 6 / δ₀) * δ * t :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith only [hfrac]) hδ.le) ht.le
  · have hlarge : δ₀ < 2 * δ := lt_of_not_ge hsmall
    let I : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n) :=
      IsometryEquiv.vaddConst b
    refine ⟨I, ?_, ?_⟩
    · change 0 + b = b
      exact zero_add b
    · intro x
      have hx : ‖(x : EuclideanSpace ℝ (Fin n))‖ < t := by
        simpa only [Metric.mem_ball, dist_zero_right] using x.property
      have herr : dist (f x) b - ‖(x : EuclideanSpace ℝ (Fin n))‖ < δ * t := by
        have h := (abs_lt.mp (hdist x x₀)).2
        simpa only [b, x₀, Subtype.dist_eq, dist_zero_right] using h
      have hδt : δ * t < t := by simpa only [one_mul] using mul_lt_mul_of_pos_right hδone ht
      have hratio : 3 ≤ (6 / δ₀) * δ := by
        have hh : 3 ≤ 6 * δ / δ₀ := (le_div_iff₀ hδ₀).mpr (by linarith only [hlarge])
        convert hh using 1; ring
      change dist ((x : EuclideanSpace ℝ (Fin n)) + b) (f x) ≤ _
      calc
        dist ((x : EuclideanSpace ℝ (Fin n)) + b) (f x) ≤
            dist ((x : EuclideanSpace ℝ (Fin n)) + b) b + dist b (f x) :=
          dist_triangle _ _ _
        _ = ‖(x : EuclideanSpace ℝ (Fin n))‖ + dist (f x) b := by
          rw [dist_comm b (f x)]
          congr 1
          exact dist_vadd_left _ _
        _ ≤ 3 * t := by linarith only [hx, herr, hδt]
        _ ≤ ((6 / δ₀) * δ) * t := mul_le_mul_of_nonneg_right hratio ht.le
        _ ≤ (Cs + 6 / δ₀) * δ * t :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith only [hCs]) hδ.le) ht.le

end ReifenbergCheegerColding
