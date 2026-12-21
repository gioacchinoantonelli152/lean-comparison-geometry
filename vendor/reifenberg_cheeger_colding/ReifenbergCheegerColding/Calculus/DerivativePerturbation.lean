module

public import ReifenbergCheegerColding.Metric.LipschitzPerturbation
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Tactic.Abel

public section
namespace ReifenbergCheegerColding

/-- Global derivative control produces the actual Lipschitz perturbation bound. -/
theorem lipschitzWith_sub_id_of_derivative_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (c : NNReal) (hf : Differentiable ℝ f)
    (hbound : ∀ x, ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ ≤ (c : ℝ)) :
    LipschitzWith c (fun x => f x - x) := by
  apply lipschitzWith_of_nnnorm_fderiv_le (hf.sub differentiable_id)
  intro x
  rw [fderiv_sub (hf x) differentiableAt_id, fderiv_id]
  exact_mod_cast hbound x

/-- A differentiable map uniformly less than one from identity in derivative
is an actual global homeomorphism, with quantitative two-sided distances.
The inverse is produced rather than included among the hypotheses. -/
theorem exists_homeomorph_of_derivative_sub_id_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → E) (c : NNReal) (hc : c < 1) (hf : Differentiable ℝ f)
    (hbound : ∀ x, ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ ≤ (c : ℝ)) :
    ∃ h : E ≃ₜ E, (∀ x, h x = f x) ∧
      (∀ x y, (1 - (c : ℝ)) * dist x y ≤ dist (h x) (h y)) ∧
      (∀ x y, dist (h x) (h y) ≤ (1 + (c : ℝ)) * dist x y) ∧
      ∀ x y, dist (h.symm x) (h.symm y) ≤ (1 - (c : ℝ))⁻¹ * dist x y := by
  obtain ⟨e, he, hlo, hup, _⟩ := exists_equiv_of_lipschitz_perturbation
    (fun x => f x - x) c hc (lipschitzWith_sub_id_of_derivative_bound f c hf hbound)
  have hef (x : E) : e x = f x := by rw [he]; abel
  have hc' : (c : ℝ) < 1 := by exact_mod_cast hc
  have hinv (x y : E) : dist (e.symm x) (e.symm y) ≤ (1 - (c : ℝ))⁻¹ * dist x y := by
    have hh := hlo (e.symm x) (e.symm y)
    rw [e.apply_symm_apply, e.apply_symm_apply] at hh
    calc
      dist (e.symm x) (e.symm y) ≤ dist x y / (1 - (c : ℝ)) :=
        (le_div_iff₀ (sub_pos.mpr hc')).mpr (by simpa only [mul_comm] using hh)
      _ = (1 - (c : ℝ))⁻¹ * dist x y := by rw [div_eq_mul_inv, mul_comm]
  have hcont : Continuous e := by
    have heq : (e : E → E) = f := funext hef
    rw [heq]
    exact hf.continuous
  let h : E ≃ₜ E := {
    toEquiv := e
    continuous_toFun := hcont
    continuous_invFun := (LipschitzWith.of_dist_le' hinv).continuous }
  exact ⟨h, hef, hlo, hup, hinv⟩

end ReifenbergCheegerColding
