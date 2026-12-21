module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

public section
namespace ReifenbergCheegerColding

/-- A continuous linear operator strictly close to identity has an actual
continuous linear inverse, with the quantitative inverse norm estimate. -/
theorem exists_continuousLinearEquiv_of_norm_sub_id_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (c : ℝ) (hc₁ : c < 1)
    (hA : ‖A - ContinuousLinearMap.id ℝ E‖ ≤ c) :
    ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = A ∧
      ‖(e.symm : E →L[ℝ] E)‖ ≤ (1 - c)⁻¹ := by
  have hsmall : ‖(1 : E →L[ℝ] E) - A‖ < 1 := by
    rw [norm_sub_rev]
    exact hA.trans_lt hc₁
  let u : (E →L[ℝ] E)ˣ := Units.oneSub (1 - A) hsmall
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.ofUnit u
  have he : (e : E →L[ℝ] E) = A := by
    change 1 - (1 - A) = A
    abel
  refine ⟨e, he, ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (sub_nonneg.mpr hc₁.le))
  intro y
  have hAx : A (e.symm y) = y := by rw [← he]; exact e.apply_symm_apply y
  have herror : ‖(A - ContinuousLinearMap.id ℝ E) (e.symm y)‖ ≤ c * ‖e.symm y‖ :=
    ((A - ContinuousLinearMap.id ℝ E).le_opNorm (e.symm y)).trans
      (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  simp only [sub_apply, ContinuousLinearMap.id_apply, hAx] at herror
  have hh := norm_sub_norm_le (e.symm y) y
  rw [norm_sub_rev] at hh
  have hlo : (1 - c) * ‖e.symm y‖ ≤ ‖y‖ := by nlinarith only [hh, herror]
  calc
    ‖e.symm y‖ ≤ ‖y‖ / (1 - c) :=
      (le_div_iff₀ (sub_pos.mpr hc₁)).mpr (by simpa only [mul_comm] using hlo)
    _ = (1 - c)⁻¹ * ‖y‖ := by rw [div_eq_mul_inv, mul_comm]

end ReifenbergCheegerColding
