module

public import ReifenbergCheegerColding.Calculus.NormalizedDerivative
public import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum

public section
open scoped ContDiff
namespace ReifenbergCheegerColding

/-- Conjugating one actual smooth homeomorphism by positive dilation scales
its displacement and second operator derivative reciprocally, for both the
map and its actual inverse. -/
theorem exists_dilated_smooth_homeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E ≃ₜ E) (t : ℝ) (ht : 0 < t)
    (hh : ContDiff ℝ ∞ (h : E → E)) (hi : ContDiff ℝ ∞ (h.symm : E → E)) :
    ∃ g : E ≃ₜ E,
      (∀ x, g x = t • h (t⁻¹ • x)) ∧
      (∀ x, g.symm x = t • h.symm (t⁻¹ • x)) ∧
      ContDiff ℝ ∞ (g : E → E) ∧ ContDiff ℝ ∞ (g.symm : E → E) ∧
      (∀ x, ‖g x - x‖ = t * ‖h (t⁻¹ • x) - t⁻¹ • x‖ ∧
        ‖fderiv ℝ (g : E → E) x - ContinuousLinearMap.id ℝ E‖ =
          ‖fderiv ℝ (h : E → E) (t⁻¹ • x) - ContinuousLinearMap.id ℝ E‖ ∧
        ‖fderiv ℝ (fderiv ℝ (g : E → E)) x‖ =
          t⁻¹ * ‖fderiv ℝ (fderiv ℝ (h : E → E)) (t⁻¹ • x)‖) ∧
      (∀ x, ‖g.symm x - x‖ = t * ‖h.symm (t⁻¹ • x) - t⁻¹ • x‖ ∧
        ‖fderiv ℝ (g.symm : E → E) x - ContinuousLinearMap.id ℝ E‖ =
          ‖fderiv ℝ (h.symm : E → E) (t⁻¹ • x) - ContinuousLinearMap.id ℝ E‖ ∧
        ‖fderiv ℝ (fderiv ℝ (g.symm : E → E)) x‖ =
          t⁻¹ * ‖fderiv ℝ (fderiv ℝ (h.symm : E → E)) (t⁻¹ • x)‖) := by
  let d : E ≃ₜ E := Homeomorph.smulOfNeZero t ht.ne'
  let g := (d.symm.trans h).trans d
  have hg : (g : E → E) = fun x => t • h (t⁻¹ • x) := rfl
  have hgi : (g.symm : E → E) = fun x => t • h.symm (t⁻¹ • x) := rfl
  refine ⟨g, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · rw [hg]
    exact (hh.comp (contDiff_id.const_smul t⁻¹)).const_smul t
  · rw [hgi]
    exact (hi.comp (contDiff_id.const_smul t⁻¹)).const_smul t
  · intro x
    simpa only [hg, inv_inv] using
      norm_normalized_map_derivatives (h : E → E) t⁻¹ (inv_pos.mpr ht) x
        ((hh.of_le (by norm_num)).contDiffAt)
  · intro x
    simpa only [hgi, inv_inv] using
      norm_normalized_map_derivatives (h.symm : E → E) t⁻¹ (inv_pos.mpr ht) x
        ((hi.of_le (by norm_num)).contDiffAt)

end ReifenbergCheegerColding
