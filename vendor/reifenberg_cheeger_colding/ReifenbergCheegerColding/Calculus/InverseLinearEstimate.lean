module

public import ReifenbergCheegerColding.Calculus.LinearPerturbation

public section
namespace ReifenbergCheegerColding

/-- Quantitative closeness of the actual inverse operator to identity, obtained
from the same constructed inverse as the inverse-norm bound. -/
theorem exists_continuousLinearEquiv_with_inverse_sub_id_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (c : ℝ) (hc : c < 1)
    (hA : ‖A - ContinuousLinearMap.id ℝ E‖ ≤ c) :
    ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = A ∧
      ‖(e.symm : E →L[ℝ] E)‖ ≤ (1 - c)⁻¹ ∧
      ‖(e.symm : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ ≤ c / (1 - c) := by
  obtain ⟨e, he, hi⟩ := exists_continuousLinearEquiv_of_norm_sub_id_bound A c hc hA
  refine ⟨e, he, hi, ?_⟩
  have hfactor : (e.symm : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E =
      (e.symm : E →L[ℝ] E).comp (ContinuousLinearMap.id ℝ E - A) := by
    rw [← he]
    ext x
    simp
  have hA' : ‖ContinuousLinearMap.id ℝ E - A‖ ≤ c := by
    rw [norm_sub_rev]
    exact hA
  rw [hfactor]
  calc
    ‖(e.symm : E →L[ℝ] E).comp (ContinuousLinearMap.id ℝ E - A)‖ ≤
        ‖(e.symm : E →L[ℝ] E)‖ * ‖ContinuousLinearMap.id ℝ E - A‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1 - c)⁻¹ * c :=
      mul_le_mul hi hA' (norm_nonneg _) (inv_nonneg.mpr (sub_nonneg.mpr hc.le))
    _ = c / (1 - c) := by rw [div_eq_mul_inv, mul_comm]

end ReifenbergCheegerColding
