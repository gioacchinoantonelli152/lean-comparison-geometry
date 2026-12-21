module

public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

public section
open Set Metric
namespace ReifenbergCheegerColding

/-- A point within R+c of every point of the radius-R norm ball lies within c
of its center. No finite-dimensionality or nontriviality assumption is needed. -/
theorem norm_le_of_dist_le_on_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) {R c : ℝ} (hR : 0 < R) (hc : 0 ≤ c)
    (h : ∀ y ∈ Metric.ball (0 : E) R, dist a y ≤ R + c) :
    ‖a‖ ≤ c := by
  by_cases ha : a = 0
  · simpa only [ha, norm_zero] using hc
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hsub : Metric.ball (0 : E) R ⊆ Metric.closedBall a (R + c) := by
    intro y hy
    exact Metric.mem_closedBall.mpr (by rw [dist_comm]; exact h y hy)
  have hclosed : Metric.closedBall (0 : E) R ⊆ Metric.closedBall a (R + c) := by
    rw [← closure_ball (0 : E) hR.ne']
    exact closure_minimal hsub Metric.isClosed_closedBall
  let y : E := -(R / ‖a‖) • a
  have hy : ‖y‖ = R := by
    dsimp [y]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hR hna)]
    exact div_mul_cancel₀ R hna.ne'
  have hyball : y ∈ Metric.closedBall (0 : E) R := by
    rw [Metric.mem_closedBall, dist_zero_right, hy]
  have hdist := Metric.mem_closedBall.mp (hclosed hyball)
  have hform : a - y = (1 + R / ‖a‖) • a := by
    simp only [y, neg_smul, sub_neg_eq_add, add_smul, one_smul]
  rw [dist_comm, dist_eq_norm, hform,
    norm_smul_of_nonneg (show 0 ≤ 1 + R / ‖a‖ by positivity), add_mul, one_mul,
    div_mul_cancel₀ R hna.ne'] at hdist
  linarith only [hdist]

/-- Distortion and density control the image of the center of an unpointed
ball approximation. The approximating map need not preserve centers. -/
theorem norm_center_le_of_ball_approximation
    {Z E : Type*} [MetricSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : Z) {R δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ)
    (f : Metric.ball z R → Metric.ball (0 : E) R)
    (hdist : ∀ x y, |dist (f x) (f y) - dist x y| ≤ δ)
    (hdense : ∀ y, ∃ x, dist (f x) y ≤ δ) :
    ‖(f ⟨z, Metric.mem_ball_self hR⟩ : E)‖ ≤ 2 * δ := by
  let x₀ : Metric.ball z R := ⟨z, Metric.mem_ball_self hR⟩
  apply norm_le_of_dist_le_on_ball _ hR (by linarith only [hδ])
  intro y hy
  obtain ⟨x, hx⟩ := hdense ⟨y, hy⟩
  have ht := dist_triangle (f x₀) (f x) ⟨y, hy⟩
  have hd := (abs_le.mp (hdist x₀ x)).2
  have hxr : dist x₀ x < R := by
    change dist z (x : Z) < R
    rw [dist_comm]
    exact Metric.mem_ball.mp x.property
  change dist (f x₀) ⟨y, hy⟩ ≤ R + 2 * δ
  linarith only [ht, hd, hx, hxr]

end ReifenbergCheegerColding
