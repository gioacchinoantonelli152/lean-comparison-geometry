module

public import ReifenbergCheegerColding.Calculus.InverseSecondDerivative

public section
open scoped ContDiff
namespace ReifenbergCheegerColding

/-- A single actual inverse retains the input regularity and all three
near-identity bounds. The witnesses from the derivative results are identified
by equality to the original map, rather than treated as interchangeable. -/
theorem exists_contDiff_homeomorph_with_inverse_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (k : ℕ∞ω) (hk : 2 ≤ k) (f : E → E) (c : NNReal) (hc : c < 1)
    (ε M : ℝ) (hf : ContDiff ℝ k f)
    (hzero : ∀ x, ‖f x - x‖ ≤ ε)
    (hfirst : ∀ x, ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ ≤ (c : ℝ))
    (hsecond : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) :
    ∃ h : E ≃ₜ E, (∀ x, h x = f x) ∧
      ContDiff ℝ k (h : E → E) ∧ ContDiff ℝ k (h.symm : E → E) ∧
      ∀ x, ‖h.symm x - x‖ ≤ ε ∧
        ‖fderiv ℝ (h.symm : E → E) x‖ ≤ (1 - (c : ℝ))⁻¹ ∧
        ‖fderiv ℝ (h.symm : E → E) x - ContinuousLinearMap.id ℝ E‖ ≤
          (c : ℝ) / (1 - (c : ℝ)) ∧
        ‖fderiv ℝ (fderiv ℝ (h.symm : E → E)) x‖ ≤
          M / (1 - (c : ℝ)) ^ 3 := by
  have hk0 : k ≠ 0 := by
    intro he
    simp only [he] at hk
    norm_num at hk
  obtain ⟨h, he, hs, his, hi1⟩ :=
    exists_contDiff_homeomorph_with_inverse_derivative_bounds k hk0 f c hc hf hfirst
  obtain ⟨g, ge, _, _, hi2⟩ :=
    exists_contDiff_two_homeomorph_with_inverse_second_derivative_bound
      f c hc M (hf.of_le hk) hfirst hsecond
  have hgh : g = h := by
    ext x
    exact (ge x).trans (he x).symm
  subst g
  refine ⟨h, he, hs, his, ?_⟩
  intro x
  refine ⟨?_, (hi1 x).1, (hi1 x).2, hi2 x⟩
  have hz := hzero (h.symm x)
  rw [← he (h.symm x), h.apply_symm_apply] at hz
  rwa [norm_sub_rev] at hz

end ReifenbergCheegerColding
