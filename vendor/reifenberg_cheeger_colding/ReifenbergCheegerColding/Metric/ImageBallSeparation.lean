module

public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith

public section
open Set Metric
namespace ReifenbergCheegerColding

/-- A homeomorphism uniformly close to an actual isometry separates the
closure of its inner ball-intersection domain from the outer complement.
The proof uses only the uniform displacement, including empty inner sets. -/
theorem image_ball_inter_separation_of_dist_le
    {E : Type*} [MetricSpace E] (F : E ≃ₜ E) (S : E ≃ᵢ E)
    (o : E) (a b e : ℝ) (he : 0 ≤ e)
    (hclose : ∀ z, dist (F z) (S z) ≤ e) :
    ∀ x ∈ closure (F '' ball o a ∩ ball o a),
      ∀ y ∉ (F '' ball o b ∩ ball o b), b - a - 2 * e ≤ dist x y := by
  intro x hx y hy
  have hxparts := closure_inter_subset_inter_closure (F '' ball o a) (ball o a) hx
  have hxa : dist x o ≤ a := mem_closedBall.mp (closure_ball_subset_closedBall hxparts.2)
  have hxpre : dist (F.symm x) o ≤ a := by
    have hximage := hxparts.1
    rw [← F.image_closure] at hximage
    obtain ⟨z, hz, hzx⟩ := hximage
    have hza := mem_closedBall.mp (closure_ball_subset_closedBall hz)
    simpa only [← hzx, F.symm_apply_apply] using hza
  by_cases hyball : y ∈ ball o b
  · have hyimage : y ∉ F '' ball o b := fun h => hy ⟨h, hyball⟩
    have hypre : b ≤ dist (F.symm y) o := by
      apply le_of_not_gt
      intro h
      exact hyimage ⟨F.symm y, h, F.apply_symm_apply y⟩
    have hxy : dist (F.symm x) (F.symm y) ≤ dist x y + 2 * e := by
      have htri := dist_triangle4 (S (F.symm x)) x y (S (F.symm y))
      have hxclose := hclose (F.symm x)
      have hyclose := hclose (F.symm y)
      simp only [F.apply_symm_apply] at hxclose hyclose
      rw [S.dist_eq] at htri
      rw [dist_comm (S (F.symm x)) x] at htri
      linarith only [htri, hxclose, hyclose]
    have htri := dist_triangle (F.symm y) (F.symm x) o
    rw [dist_comm (F.symm y) (F.symm x)] at htri
    linarith only [hypre, hxpre, hxy, htri]
  · have hyb : b ≤ dist y o := le_of_not_gt hyball
    have htri := dist_triangle y x o
    rw [dist_comm y x] at htri
    linarith only [hxa, hyb, htri, he]

end ReifenbergCheegerColding
