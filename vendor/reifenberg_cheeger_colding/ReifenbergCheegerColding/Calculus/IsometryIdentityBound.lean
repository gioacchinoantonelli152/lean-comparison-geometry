module

public import ReifenbergCheegerColding.Calculus.IsometryDefect
import Mathlib.Tactic.Linarith

public section
open scoped ContDiff
namespace ReifenbergCheegerColding

/-- An isometry close to identity on a ball of radius at least twice the
scale has its derivative uniformly close to identity. -/
theorem isometryEquiv_fderiv_sub_id_le_of_scaled_ball_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : E ≃ᵢ E) (r t ε : ℝ) (hr : 2 ≤ r) (ht : 0 < t) (hε : 0 ≤ ε)
    (hbound : ∀ x : E, ‖x‖ < r * t → ‖I x - x‖ ≤ ε * t) :
    ∀ x, ‖fderiv ℝ (I : E → E) x - ContinuousLinearMap.id ℝ E‖ ≤ 2 * ε := by
  have hrt : 0 < r * t := mul_pos (by linarith only [hr]) ht
  obtain ⟨_, hD, _⟩ := isometryEquiv_difference_derivative_bounds
    I (IsometryEquiv.refl E) hrt hbound
  obtain ⟨hI, _, _⟩ := isometryEquiv_contDiff_fderiv I 2
  have hId := hI.differentiable (by norm_num : (2 : ℕ∞ω) ≠ 0)
  intro x
  have h := hD x
  change ‖fderiv ℝ (fun y => I y - id y) x‖ ≤ 4 * (ε * t) / (r * t) at h
  rw [fderiv_fun_sub (hId x) differentiableAt_id, fderiv_id] at h
  apply h.trans
  apply (div_le_iff₀ hrt).mpr
  have hmul := mul_le_mul_of_nonneg_right hr (mul_nonneg hε ht.le)
  nlinarith only [hmul]

end ReifenbergCheegerColding
