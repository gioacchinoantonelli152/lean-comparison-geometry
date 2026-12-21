module

public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section
namespace ReifenbergCheegerColding

/-- A pointwise bound for an affine map on an open ball controls its linear
part. The half-radius test keeps every evaluation strictly inside the ball. -/
theorem norm_linear_le_of_affine_ball_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (v : F) {r b : ℝ} (hr : 0 < r)
    (hbound : ∀ x : E, ‖x‖ < r → ‖A x + v‖ ≤ b) :
    ‖A‖ ≤ 4 * b / r := by
  have hv : ‖v‖ ≤ b := by
    simpa only [map_zero, zero_add] using hbound 0 (by simpa only [norm_zero] using hr)
  have hb : 0 ≤ b := (norm_nonneg v).trans hv
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro x hx
  have hr2 : 0 ≤ r / 2 := by linarith only [hr]
  have hz : ‖(r / 2) • x‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg hr2, hx, mul_one]
    linarith only [hr]
  have hp := hbound ((r / 2) • x) hz
  have ht := norm_sub_le (A ((r / 2) • x) + v) v
  simp only [add_sub_cancel_right] at ht
  have hnorm : ‖A ((r / 2) • x)‖ = (r / 2) * ‖A x‖ := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg hr2]
  rw [hnorm] at ht
  apply (le_div_iff₀ hr).mpr
  nlinarith only [ht, hp, hv]

end ReifenbergCheegerColding
