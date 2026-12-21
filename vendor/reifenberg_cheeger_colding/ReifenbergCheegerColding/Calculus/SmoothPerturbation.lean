module

public import ReifenbergCheegerColding.Calculus.DerivativePerturbation
public import ReifenbergCheegerColding.Calculus.LinearPerturbation
public import Mathlib.Analysis.Calculus.ContDiff.Operations

public section
open scoped ContDiff
namespace ReifenbergCheegerColding

/-- Actual global inverse regularity for a near-identity map. Pointwise linear
invertibility and the global inverse are produced from the derivative bound. -/
theorem exists_contDiff_homeomorph_of_derivative_sub_id_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (k : ℕ∞ω) (hk : k ≠ 0) (f : E → E) (c : NNReal) (hc : c < 1)
    (hf : ContDiff ℝ k f)
    (hbound : ∀ x, ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ ≤ (c : ℝ)) :
    ∃ h : E ≃ₜ E, (∀ x, h x = f x) ∧ ContDiff ℝ k (h : E → E) ∧
      ContDiff ℝ k (h.symm : E → E) ∧
      (∀ x y, (1 - (c : ℝ)) * dist x y ≤ dist (h x) (h y)) ∧
      (∀ x y, dist (h x) (h y) ≤ (1 + (c : ℝ)) * dist x y) ∧
      ∀ x y, dist (h.symm x) (h.symm y) ≤ (1 - (c : ℝ))⁻¹ * dist x y := by
  obtain ⟨h, he, hlo, hup, hinv⟩ := exists_homeomorph_of_derivative_sub_id_bound
    f c hc (hf.differentiable hk) hbound
  have heq : (h : E → E) = f := funext he
  have hc' : (c : ℝ) < 1 := by exact_mod_cast hc
  choose A hA hnorm using fun x =>
    exists_continuousLinearEquiv_of_norm_sub_id_bound (fderiv ℝ f x) (c : ℝ) hc' (hbound x)
  have hder : ∀ x, HasFDerivAt h (A x : E →L[ℝ] E) x := by
    intro x
    rw [heq, hA x]
    exact (hf.differentiable hk x).hasFDerivAt
  have hsmooth : ContDiff ℝ k (h : E → E) := by rw [heq]; exact hf
  exact ⟨h, he, hsmooth, h.contDiff_symm hder hsmooth, hlo, hup, hinv⟩

end ReifenbergCheegerColding
