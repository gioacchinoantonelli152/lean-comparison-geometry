/-
Copyright (c) 2026 Gioacchino Antonelli.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ReifenbergCheegerColding.Calculus.CutoffFirstDerivative
public import ReifenbergCheegerColding.Calculus.CutoffPerturbation
public import ReifenbergCheegerColding.Calculus.SmoothInverseBounds

/-! Global inverse assembly for a provided cutoff. No uniform choice of
cutoff or separated-set construction is asserted. -/

public section
open scoped ContDiff

namespace ReifenbergCheegerColding

/-- A provided cutoff and support-local smooth perturbation with a small
first derivative produce one actual smooth global homeomorphism and its
first-order inverse estimates. No second-derivative budgets are assumed. -/
theorem exists_smooth_cutoff_homeomorph_with_first_derivative_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (χ : E → ℝ) (H : E → E) (C ε : ℝ) (hε : 0 ≤ ε)
    (hsmall : (C + 1) * ε < 1)
    (hχ : ContDiff ℝ ∞ χ)
    (hH : ∀ x ∈ tsupport χ, ContDiffAt ℝ ∞ H x)
    (hχrange : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχderiv : ∀ x, ‖fderiv ℝ χ x‖ ≤ C)
    (hHbound : ∀ x ∈ tsupport χ,
      ‖H x - x‖ ≤ ε ∧
      ‖fderiv ℝ H x - ContinuousLinearMap.id ℝ E‖ ≤ ε) :
    ∃ h : E ≃ₜ E,
      (∀ x, h x = x + χ x • (H x - x)) ∧
      ContDiff ℝ ∞ (h : E → E) ∧ ContDiff ℝ ∞ (h.symm : E → E) ∧
      (∀ x, x ∉ tsupport χ → h x = x) ∧
      (∀ x, χ x = 1 → h x = H x) ∧
      (∀ x, H x = x → h x = x) ∧
      ∀ x, ‖h x - x‖ ≤ ε ∧
        ‖fderiv ℝ (h : E → E) x - ContinuousLinearMap.id ℝ E‖ ≤ (C + 1) * ε ∧
        ‖h.symm x - x‖ ≤ ε ∧
        ‖fderiv ℝ (h.symm : E → E) x - ContinuousLinearMap.id ℝ E‖ ≤
          ((C + 1) * ε) / (1 - (C + 1) * ε) := by
  obtain ⟨F, hformula, hFsmooth, hoff, hplateau, hbounds⟩ :=
    exists_smooth_cutoff_perturbation_with_first_derivative_bound
      χ H C ε hε hχ hH hχrange hχderiv hHbound
  have hC : 0 ≤ C := (norm_nonneg _).trans (hχderiv 0)
  let c : NNReal := ⟨(C + 1) * ε, mul_nonneg (add_nonneg hC zero_le_one) hε⟩
  have hc : c < 1 := hsmall
  obtain ⟨h, he, hs, his, hibounds⟩ :=
    exists_contDiff_homeomorph_with_inverse_derivative_bounds
      ∞ (by simp) F c hc hFsmooth (fun x => (hbounds x).2)
  have heq : (h : E → E) = F := funext he
  refine ⟨h, fun x => (he x).trans (hformula x), hs, his, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (he x).trans (hoff x hx)
  · intro x hx
    exact (he x).trans (hplateau x hx)
  · intro x hx
    rw [he x, hformula x, hx, sub_self, smul_zero, add_zero]
  · intro x
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [he x] using (hbounds x).1
    · simpa only [heq] using (hbounds x).2
    · have hz := (hbounds (h.symm x)).1
      rw [← he (h.symm x), h.apply_symm_apply] at hz
      rwa [norm_sub_rev] at hz
    · exact (hibounds x).2

/-- With second-derivative budgets, the same constructed homeomorphism
simultaneously satisfies the forward and inverse second-order bounds. -/
theorem exists_smooth_cutoff_homeomorph_with_second_derivative_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (χ : E → ℝ) (H : E → E) (C ε : ℝ) (hε : 0 ≤ ε)
    (hsmall : (C + 1) * ε < 1)
    (hχ : ContDiff ℝ ∞ χ)
    (hH : ∀ x ∈ tsupport χ, ContDiffAt ℝ ∞ H x)
    (hχrange : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχderiv : ∀ x, ‖fderiv ℝ χ x‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ χ) x‖ ≤ C)
    (hHbound : ∀ x ∈ tsupport χ,
      ‖H x - x‖ ≤ ε ∧
      ‖fderiv ℝ H x - ContinuousLinearMap.id ℝ E‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ H) x‖ ≤ ε) :
    ∃ h : E ≃ₜ E,
      (∀ x, h x = x + χ x • (H x - x)) ∧
      ContDiff ℝ ∞ (h : E → E) ∧ ContDiff ℝ ∞ (h.symm : E → E) ∧
      (∀ x, x ∉ tsupport χ → h x = x) ∧
      (∀ x, χ x = 1 → h x = H x) ∧
      (∀ x, H x = x → h x = x) ∧
      ∀ x, ‖h x - x‖ ≤ ε ∧
        ‖fderiv ℝ (h : E → E) x - ContinuousLinearMap.id ℝ E‖ ≤ (C + 1) * ε ∧
        ‖fderiv ℝ (fderiv ℝ (h : E → E)) x‖ ≤ (3 * C + 1) * ε ∧
        ‖h.symm x - x‖ ≤ ε ∧
        ‖fderiv ℝ (h.symm : E → E) x - ContinuousLinearMap.id ℝ E‖ ≤
          ((C + 1) * ε) / (1 - (C + 1) * ε) ∧
        ‖fderiv ℝ (fderiv ℝ (h.symm : E → E)) x‖ ≤
          ((3 * C + 1) * ε) / (1 - (C + 1) * ε) ^ 3 := by
  obtain ⟨F, hformula, hFsmooth, hoff, hplateau, hbounds⟩ :=
    exists_smooth_cutoff_perturbation_with_derivative_bounds_of_contDiffAt
      χ H C ε hε hχ hH hχrange hχderiv hHbound
  have hC : 0 ≤ C := (norm_nonneg _).trans (hχderiv 0).1
  let c : NNReal := ⟨(C + 1) * ε, mul_nonneg (add_nonneg hC zero_le_one) hε⟩
  have hc : c < 1 := hsmall
  obtain ⟨h, he, hs, his, hibounds⟩ :=
    exists_contDiff_homeomorph_with_inverse_bounds
      ∞ (by simp) F c hc ε ((3 * C + 1) * ε) hFsmooth
      (fun x => (hbounds x).1) (fun x => (hbounds x).2.1)
      (fun x => (hbounds x).2.2)
  have heq : (h : E → E) = F := funext he
  refine ⟨h, fun x => (he x).trans (hformula x), hs, his, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (he x).trans (hoff x hx)
  · intro x hx
    exact (he x).trans (hplateau x hx)
  · intro x hx
    rw [he x, hformula x, hx, sub_self, smul_zero, add_zero]
  · intro x
    refine ⟨?_, ?_, ?_, (hibounds x).1, (hibounds x).2.2.1, (hibounds x).2.2.2⟩
    · simpa only [he x] using (hbounds x).1
    · simpa only [heq] using (hbounds x).2.1
    · simpa only [heq] using (hbounds x).2.2

end ReifenbergCheegerColding
