/-
Copyright (c) 2026 Gioacchino Antonelli.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ReifenbergCheegerColding.Calculus.ScalarProductDerivative
public import ReifenbergCheegerColding.Calculus.LocalCutoffSmooth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A smooth cutoff patch with only quantitative first-derivative data. -/

public section
open scoped ContDiff

namespace ReifenbergCheegerColding

/-- Construct a smooth cutoff perturbation with value and first-derivative
bounds, using regularity and estimates for H only on the cutoff support.
No quantitative second-derivative hypotheses are required. -/
theorem exists_smooth_cutoff_perturbation_with_first_derivative_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ : E → ℝ) (H : E → E) (C ε : ℝ) (hε : 0 ≤ ε)
    (hχ : ContDiff ℝ ∞ χ)
    (hH : ∀ x ∈ tsupport χ, ContDiffAt ℝ ∞ H x)
    (hχrange : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχderiv : ∀ x, ‖fderiv ℝ χ x‖ ≤ C)
    (hHbound : ∀ x ∈ tsupport χ,
      ‖H x - x‖ ≤ ε ∧
      ‖fderiv ℝ H x - ContinuousLinearMap.id ℝ E‖ ≤ ε) :
    ∃ F : E → E,
      (∀ x, F x = x + χ x • (H x - x)) ∧
      ContDiff ℝ ∞ F ∧
      (∀ x, x ∉ tsupport χ → F x = x) ∧
      (∀ x, χ x = 1 → F x = H x) ∧
      ∀ x, ‖F x - x‖ ≤ ε ∧
        ‖fderiv ℝ F x - ContinuousLinearMap.id ℝ E‖ ≤ (C + 1) * ε := by
  let u : E → E := fun x => H x - x
  let P : E → E := fun x => χ x • u x
  let F : E → E := fun x => x + P x
  have hu (x : E) (hx : x ∈ tsupport χ) : ContDiffAt ℝ ∞ u x :=
    (hH x hx).sub contDiffAt_id
  have hP : ContDiff ℝ ∞ P :=
    contDiff_smul_of_contDiffAt_on_tsupport χ u hχ hu
  have hF : ContDiff ℝ ∞ F := contDiff_id.add hP
  have hPd : Differentiable ℝ P := hP.differentiable (by simp)
  have hDu (x : E) (hx : x ∈ tsupport χ) : fderiv ℝ u x =
      fderiv ℝ H x - ContinuousLinearMap.id ℝ E := by
    simpa only [u, fderiv_id, id_eq] using
      fderiv_fun_sub ((hH x hx).differentiableAt (by simp))
        (differentiableAt_id (𝕜 := ℝ) (x := x))
  have hDF : fderiv ℝ F = fun x =>
      ContinuousLinearMap.id ℝ E + fderiv ℝ P x := by
    funext x
    simpa only [F, fderiv_id, id_eq] using
      fderiv_fun_add (differentiableAt_id (𝕜 := ℝ) (x := x)) (hPd x)
  have hDFsub (x : E) : fderiv ℝ F x - ContinuousLinearMap.id ℝ E =
      fderiv ℝ P x := by
    rw [hDF]
    exact add_sub_cancel_left _ _
  have hsupport : tsupport P ⊆ tsupport χ := tsupport_smul_subset_left χ u
  have hC : 0 ≤ C := (norm_nonneg _).trans (hχderiv 0)
  have hbounds (x : E) : ‖P x‖ ≤ ε ∧
      ‖fderiv ℝ P x‖ ≤ (C + 1) * ε := by
    by_cases hx : x ∈ tsupport χ
    · obtain ⟨hval, hfirst⟩ := hHbound x hx
      have hχnorm : ‖χ x‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (hχrange x).1]
        exact (hχrange x).2
      have hufirst : ‖fderiv ℝ u x‖ ≤ ε := by
        rw [hDu x hx]
        exact hfirst
      have hproduct := norm_fderiv_scalar_product_le χ u x 1 C ε ε
        (hχ.differentiable (by simp) x) ((hu x hx).differentiableAt (by simp))
        hχnorm (hχderiv x) hval hufirst
      refine ⟨?_, ?_⟩
      · calc
          ‖P x‖ = ‖χ x‖ * ‖u x‖ := norm_smul _ _
          _ ≤ 1 * ε := mul_le_mul hχnorm hval (norm_nonneg _) zero_le_one
          _ = ε := one_mul ε
      · calc
          ‖fderiv ℝ P x‖ ≤ C * ε + 1 * ε := hproduct
          _ = (C + 1) * ε := by ring
    · have hxP : x ∉ tsupport P := fun hxP => hx (hsupport hxP)
      have hPzero : P x = 0 := image_eq_zero_of_notMem_tsupport hxP
      have hDPzero : fderiv ℝ P x = 0 := fderiv_of_notMem_tsupport ℝ hxP
      simp only [hPzero, hDPzero, norm_zero]
      exact ⟨hε, mul_nonneg (by linarith only [hC]) hε⟩
  refine ⟨F, fun _ => rfl, hF, ?_, ?_, ?_⟩
  · intro x hx
    have hzero : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp only [F, P, hzero, zero_smul, add_zero]
  · intro x hx
    change x + χ x • (H x - x) = H x
    rw [hx, one_smul, ← add_sub_assoc, add_sub_cancel_left]
  · intro x
    have hvalue : F x - x = P x := add_sub_cancel_left _ _
    rw [hvalue, hDFsub]
    exact hbounds x

end ReifenbergCheegerColding
