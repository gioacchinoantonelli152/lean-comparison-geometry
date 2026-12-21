module

public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

public section
open Metric
namespace ReifenbergCheegerColding

/-- Positive dilation between centered norm balls, with exact pointwise and
metric formulas. Both directions are supplied on the full open balls. -/
theorem exists_ball_dilation_equiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    ∃ a : Metric.ball (0 : E) r ≃ Metric.ball (0 : E) s,
      (∀ x, (a x : E) = (s / r) • (x : E)) ∧
      (∀ y, (a.symm y : E) = (r / s) • (y : E)) ∧
      (∀ x y, dist (a x) (a y) = (s / r) * dist x y) := by
  let A := Metric.ball (0 : E) r
  let B := Metric.ball (0 : E) s
  have hsr : 0 < s / r := div_pos hs hr
  have hrs : 0 < r / s := div_pos hr hs
  let a : A ≃ B := {
    toFun := fun x => ⟨(s / r) • (x : E), by
      rw [Metric.mem_ball, dist_zero_right, norm_smul_of_nonneg hsr.le]
      have hx : ‖(x : E)‖ < r := by simpa only [A, Metric.mem_ball, dist_zero_right] using x.property
      calc
        (s / r) * ‖(x : E)‖ < (s / r) * r := mul_lt_mul_of_pos_left hx hsr
        _ = s := div_mul_cancel₀ s hr.ne'⟩
    invFun := fun y => ⟨(r / s) • (y : E), by
      rw [Metric.mem_ball, dist_zero_right, norm_smul_of_nonneg hrs.le]
      have hy : ‖(y : E)‖ < s := by simpa only [B, Metric.mem_ball, dist_zero_right] using y.property
      calc
        (r / s) * ‖(y : E)‖ < (r / s) * s := mul_lt_mul_of_pos_left hy hrs
        _ = r := div_mul_cancel₀ r hs.ne'⟩
    left_inv := fun x => by
      apply Subtype.ext
      change (r / s) • ((s / r) • (x : E)) = (x : E)
      rw [smul_smul]
      have heq : r / s * (s / r) = 1 := by field_simp
      rw [heq, one_smul]
    right_inv := fun y => by
      apply Subtype.ext
      change (s / r) • ((r / s) • (y : E)) = (y : E)
      rw [smul_smul]
      have heq : s / r * (r / s) = 1 := by field_simp
      rw [heq, one_smul] }
  refine ⟨a, fun _ => rfl, fun _ => rfl, ?_⟩
  intro x y
  change dist ((s / r) • (x : E)) ((s / r) • (y : E)) = (s / r) * dist (x : E) (y : E)
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hsr]

/-- Normalize a rough map on a positive-radius norm ball to radius two and
zero center. The equivalence and normalized map are constructed jointly. -/
theorem exists_centered_ball_two_map
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (ht : 0 < t) (δ : ℝ)
    (f : Metric.ball (0 : E) t → E)
    (hdist : ∀ x y, |dist (f x) (f y) - dist x y| ≤ δ * t) :
    ∃ a : Metric.ball (0 : E) 2 ≃ Metric.ball (0 : E) t,
      (∀ x, (a x : E) = (t / 2) • (x : E)) ∧
      ∃ g : Metric.ball (0 : E) 2 → E,
        g ⟨0, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 2)⟩ = 0 ∧
        (∀ x y, |dist (g x) (g y) - dist x y| ≤ 2 * δ) ∧
        ∀ x, f (a x) = (t / 2) • g x + f ⟨0, Metric.mem_ball_self ht⟩ := by
  obtain ⟨a, ha, _, hadist⟩ := exists_ball_dilation_equiv (E := E) 2 t (by norm_num) ht
  let x₀ : Metric.ball (0 : E) 2 := ⟨0, Metric.mem_ball_self (by norm_num)⟩
  let y₀ : Metric.ball (0 : E) t := ⟨0, Metric.mem_ball_self ht⟩
  let g : Metric.ball (0 : E) 2 → E := fun x => (2 / t) • (f (a x) - f y₀)
  have ha₀ : a x₀ = y₀ := by
    apply Subtype.ext
    rw [ha]
    exact smul_zero _
  have hpos : 0 < 2 / t := div_pos (by norm_num) ht
  have hc : (2 / t) * (t / 2) = 1 := by field_simp
  have hc' : (t / 2) * (2 / t) = 1 := by field_simp
  refine ⟨a, ha, g, ?_, ?_, ?_⟩
  · change (2 / t) • (f (a x₀) - f y₀) = 0
    rw [ha₀, sub_self, smul_zero]
  · intro x y
    have hg : dist (g x) (g y) = (2 / t) * dist (f (a x)) (f (a y)) := by
      dsimp only [g]
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hpos, dist_sub_right]
    have he : (2 / t) * (dist (f (a x)) (f (a y)) - dist (a x) (a y)) =
        dist (g x) (g y) - dist x y := by
      rw [hg, hadist, mul_sub, ← mul_assoc, hc, one_mul]
    calc
      |dist (g x) (g y) - dist x y| =
          (2 / t) * |dist (f (a x)) (f (a y)) - dist (a x) (a y)| := by
        rw [← he, abs_mul, abs_of_pos hpos]
      _ ≤ (2 / t) * (δ * t) := mul_le_mul_of_nonneg_left (hdist (a x) (a y)) hpos.le
      _ = 2 * δ := by field_simp
  · intro x
    dsimp only [g]
    rw [smul_smul, hc', one_smul, sub_add_cancel]

end ReifenbergCheegerColding
