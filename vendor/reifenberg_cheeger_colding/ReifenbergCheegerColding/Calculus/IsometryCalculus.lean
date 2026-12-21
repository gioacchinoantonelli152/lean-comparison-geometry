module

public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.Analysis.Calculus.ContDiff.Operations

public section
open scoped ContDiff
namespace ReifenbergCheegerColding

/-- A real normed-space isometry equivalence is smooth, with its actual
linear part as constant derivative and zero second derivative. -/
theorem isometryEquiv_contDiff_fderiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (I : E ≃ᵢ F) (k : ℕ∞ω) :
    ContDiff ℝ k (I : E → F) ∧
      (∀ x, fderiv ℝ (I : E → F) x =
        I.toRealLinearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap) ∧
      ∀ x, fderiv ℝ (fderiv ℝ (I : E → F)) x = 0 := by
  let A : E →L[ℝ] F :=
    I.toRealLinearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  have heq : (I : E → F) = fun x => A x + I 0 := by
    funext x
    change I x = I.toRealLinearIsometryEquiv x + I 0
    rw [I.toRealLinearIsometryEquiv_apply, sub_add_cancel]
  have hder (x : E) : HasFDerivAt (I : E → F) A x := by
    rw [heq]
    simpa only using A.hasFDerivAt.add_const (I 0)
  have hD : fderiv ℝ (I : E → F) = fun _ => A := funext (fun x => (hder x).fderiv)
  refine ⟨?_, fun x => (hder x).fderiv, ?_⟩
  · rw [heq]
    exact A.contDiff.add contDiff_const
  · intro x
    rw [hD]
    exact fderiv_const_apply A

end ReifenbergCheegerColding
