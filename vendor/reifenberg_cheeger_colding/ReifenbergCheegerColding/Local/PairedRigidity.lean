module

public import ReifenbergCheegerColding.Frozen.EuclideanRigidity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
open Metric
namespace ReifenbergCheegerColding

/-- A single rigidity witness approximates a rough map and its actual typed
approximate inverse. The composition premise is explicit ordinary helper data;
chart constructions must prove it for their same witnesses. -/
theorem exists_isometry_pair_of_ball_approximate_inverse :
    ∀ (n : ℕ), ∃ C : ℝ, 0 < C ∧
    ∀ (h ε : ℝ) (_hh : 0 < h), 0 < ε → ε ≤ 1 / 800000 →
      ∀ F : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (80 * h) →
          EuclideanSpace ℝ (Fin n),
      ∀ G : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (45 * h) →
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (80 * h),
        (∀ x y, |dist (F x) (F y) - dist x y| ≤ 3200 * ε * h) →
        (∀ x, dist (F (G x)) (x : EuclideanSpace ℝ (Fin n)) ≤ 3200 * ε * h) →
        ∃ I : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n),
          (∀ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (80 * h),
            dist (I (x : EuclideanSpace ℝ (Fin n))) (F x) ≤ C * ε * h) ∧
          ∀ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (45 * h),
            dist (I.symm (x : EuclideanSpace ℝ (Fin n)))
              (G x : EuclideanSpace ℝ (Fin n)) ≤ C * ε * h := by
  intro n
  obtain ⟨Cr, hCr, hrigid⟩ := exists_isometry_close_of_ball_distortion n
  refine ⟨6400 * Cr + 3200, by positivity, ?_⟩
  intro h ε hh hε hsmall F G hF hcomp
  have ht : 0 < 80 * h := mul_pos (by norm_num) hh
  have hδ : 0 < 80 * ε := mul_pos (by norm_num) hε
  have hδone : 80 * ε < 1 := by linarith only [hsmall]
  have hep : 0 < ε * h := mul_pos hε hh
  have hdist : ∀ x y, |dist (F x) (F y) - dist x y| < (80 * ε) * (80 * h) := by
    intro x y
    have hd := hF x y
    nlinarith only [hd, hep]
  obtain ⟨I, _, hI⟩ := hrigid (80 * h) (80 * ε) ht hδ hδone F hdist
  refine ⟨I, ?_, ?_⟩
  · intro x
    have hi := hI x
    nlinarith only [hi, hep]
  · intro x
    have hi := hI (G x)
    have hc := hcomp x
    have ht' := dist_triangle (x : EuclideanSpace ℝ (Fin n)) (F (G x))
      (I (G x : EuclideanSpace ℝ (Fin n)))
    rw [dist_comm (x : EuclideanSpace ℝ (Fin n)) (F (G x)),
      dist_comm (F (G x)) (I (G x : EuclideanSpace ℝ (Fin n)))] at ht'
    have heq : dist (I.symm (x : EuclideanSpace ℝ (Fin n)))
        (G x : EuclideanSpace ℝ (Fin n)) =
        dist (x : EuclideanSpace ℝ (Fin n)) (I (G x : EuclideanSpace ℝ (Fin n))) := by
      rw [← I.dist_eq, I.apply_symm_apply]
    rw [heq]
    nlinarith only [hi, hc, ht']

end ReifenbergCheegerColding
