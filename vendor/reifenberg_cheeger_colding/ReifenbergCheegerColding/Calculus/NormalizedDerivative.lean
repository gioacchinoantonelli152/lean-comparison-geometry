module

public import ReifenbergCheegerColding.Calculus.DilationDerivative

public section
open scoped ContDiff
namespace ReifenbergCheegerColding

/-- Positive dilation preserves first derivative defects and rescales the
actual displacement and second operator derivative by reciprocal factors.
Only local C² regularity at the sampled point is required. -/
theorem norm_normalized_map_derivatives
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (t : ℝ) (ht : 0 < t) (x : E)
    (hf : ContDiffAt ℝ 2 f (t • x)) :
    ‖t⁻¹ • f (t • x) - x‖ = t⁻¹ * ‖f (t • x) - t • x‖ ∧
      ‖fderiv ℝ (fun y => t⁻¹ • f (t • y)) x - ContinuousLinearMap.id ℝ E‖ =
        ‖fderiv ℝ f (t • x) - ContinuousLinearMap.id ℝ E‖ ∧
      ‖fderiv ℝ (fderiv ℝ (fun y => t⁻¹ • f (t • y))) x‖ =
        t * ‖fderiv ℝ (fderiv ℝ f) (t • x)‖ := by
  obtain ⟨hfirst, hsecond⟩ := fderiv_and_second_fderiv_scalar_dilation f t⁻¹ t x hf
  have hinv : t⁻¹ * t = 1 := inv_mul_cancel₀ ht.ne'
  have hdisp : t⁻¹ • f (t • x) - x = t⁻¹ • (f (t • x) - t • x) := by
    rw [smul_sub, smul_smul, hinv, one_smul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hdisp, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  · rw [hfirst, hinv, one_smul]
  · rw [hsecond, hinv, one_mul, norm_smul, Real.norm_of_nonneg ht.le]

end ReifenbergCheegerColding
