module

public import ReifenbergCheegerColding.Calculus.SmoothPerturbation
public import ReifenbergCheegerColding.Calculus.InverseLinearEstimate
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

public section
open scoped ContDiff
namespace ReifenbergCheegerColding

/-- The produced global near-identity inverse has the same regularity and
quantitative first derivative bounds. No inverse map or derivative inverse
is supplied as a hypothesis. -/
theorem exists_contDiff_homeomorph_with_inverse_derivative_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (k : ℕ∞ω) (hk : k ≠ 0) (f : E → E) (c : NNReal) (hc : c < 1)
    (hf : ContDiff ℝ k f)
    (hbound : ∀ x, ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ ≤ (c : ℝ)) :
    ∃ h : E ≃ₜ E, (∀ x, h x = f x) ∧ ContDiff ℝ k (h : E → E) ∧
      ContDiff ℝ k (h.symm : E → E) ∧
      ∀ x, ‖fderiv ℝ (h.symm : E → E) x‖ ≤ (1 - (c : ℝ))⁻¹ ∧
        ‖fderiv ℝ (h.symm : E → E) x - ContinuousLinearMap.id ℝ E‖ ≤
          (c : ℝ) / (1 - (c : ℝ)) := by
  obtain ⟨h, he, hsmooth, hinvsmooth, _, _, _⟩ :=
    exists_contDiff_homeomorph_of_derivative_sub_id_bound k hk f c hc hf hbound
  refine ⟨h, he, hsmooth, hinvsmooth, ?_⟩
  intro x
  have hc' : (c : ℝ) < 1 := by exact_mod_cast hc
  obtain ⟨A, hA, hnorm, hdefect⟩ :=
    exists_continuousLinearEquiv_with_inverse_sub_id_bound
      (fderiv ℝ f (h.symm x)) (c : ℝ) hc' (hbound (h.symm x))
  have hder : HasFDerivAt (h : E → E) (A : E →L[ℝ] E) (h.symm x) := by
    have heq : (h : E → E) = f := funext he
    rw [heq, hA]
    exact (hf.differentiable hk (h.symm x)).hasFDerivAt
  have hi : HasFDerivAt (h.symm : E → E) (A.symm : E →L[ℝ] E) x :=
    hder.of_local_left_inverse h.symm.continuous.continuousAt
      (Filter.Eventually.of_forall h.apply_symm_apply)
  rw [hi.fderiv]
  exact ⟨hnorm, hdefect⟩

end ReifenbergCheegerColding
