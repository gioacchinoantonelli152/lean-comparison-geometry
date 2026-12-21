module

public import ReifenbergCheegerColding.Calculus.IsometryCalculus
public import ReifenbergCheegerColding.Calculus.AffineBallBound
import Mathlib.Tactic.NormNum

public section
open scoped ContDiff
namespace ReifenbergCheegerColding

/-- A bound on the actual difference of two affine isometries on an open ball
controls its derivative everywhere; its second derivative is identically zero. -/
theorem isometryEquiv_difference_derivative_bounds
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (I J : E ≃ᵢ F) {r b : ℝ} (hr : 0 < r)
    (hbound : ∀ x : E, ‖x‖ < r → ‖I x - J x‖ ≤ b) :
    ContDiff ℝ ∞ (fun x => I x - J x) ∧
      (∀ x, ‖fderiv ℝ (fun y => I y - J y) x‖ ≤ 4 * b / r) ∧
      ∀ x, fderiv ℝ (fderiv ℝ (fun y => I y - J y)) x = 0 := by
  let A : E →L[ℝ] F :=
    I.toRealLinearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  let B : E →L[ℝ] F :=
    J.toRealLinearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  have hI (x : E) : I x = A x + I 0 := by
    change I x = I.toRealLinearIsometryEquiv x + I 0
    rw [I.toRealLinearIsometryEquiv_apply, sub_add_cancel]
  have hJ (x : E) : J x = B x + J 0 := by
    change J x = J.toRealLinearIsometryEquiv x + J 0
    rw [J.toRealLinearIsometryEquiv_apply, sub_add_cancel]
  have heq : (fun x => I x - J x) = fun x => (A - B) x + (I 0 - J 0) := by
    funext x
    rw [hI x, hJ x]
    simp only [sub_apply]
    abel
  have hA : ‖A - B‖ ≤ 4 * b / r :=
    norm_linear_le_of_affine_ball_bound (A - B) (I 0 - J 0) hr (by
      intro x hx
      simpa only [← congrFun heq x] using hbound x hx)
  have hD : fderiv ℝ (fun x => I x - J x) = fun _ => A - B := by
    funext x
    rw [heq]
    exact ((A - B).hasFDerivAt.add_const (I 0 - J 0)).fderiv
  refine ⟨?_, ?_, ?_⟩
  · rw [heq]
    exact (A - B).contDiff.add contDiff_const
  · intro x
    rw [hD]
    exact hA
  · intro x
    rw [hD]
    exact fderiv_const_apply (A - B)

end ReifenbergCheegerColding
