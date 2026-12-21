/-
Copyright (c) 2026 Gioacchino Antonelli.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ReifenbergCheegerColding.Calculus.InverseDerivativeEstimate
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A dimension-free second derivative estimate for the actual global inverse
of a C² near-identity map. The proof differentiates operator inversion with
its negative derivative; it does not assume an inverse or inverse formula. -/

public section
open scoped ContDiff

namespace ReifenbergCheegerColding

/-- A global C² near-identity map has a constructed C² global inverse whose
second derivative is bounded by M/(1-c)^3. The norm is the operator norm on
the iterated continuous-linear-map derivative, not a coordinate C² norm. -/
theorem exists_contDiff_two_homeomorph_with_inverse_second_derivative_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → E) (c : NNReal) (hc : c < 1) (M : ℝ)
    (hf : ContDiff ℝ 2 f)
    (hfirst : ∀ x, ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ ≤ (c : ℝ))
    (hsecond : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) :
    ∃ h : E ≃ₜ E, (∀ x, h x = f x) ∧
      ContDiff ℝ 2 (h : E → E) ∧ ContDiff ℝ 2 (h.symm : E → E) ∧
      ∀ x, ‖fderiv ℝ (fderiv ℝ (h.symm : E → E)) x‖ ≤
        M / (1 - (c : ℝ)) ^ 3 := by
  obtain ⟨h, he, hsmooth, hinvsmooth, hinvbound⟩ :=
    exists_contDiff_homeomorph_with_inverse_derivative_bounds
      2 (by norm_num) f c hc hf hfirst
  refine ⟨h, he, hsmooth, hinvsmooth, ?_⟩
  let g : E → E := h.symm
  have heq : (h : E → E) = f := funext he
  have hc' : (c : ℝ) < 1 := by exact_mod_cast hc
  have hB : 0 ≤ (1 - (c : ℝ))⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hc'.le)
  have hM : 0 ≤ M := (norm_nonneg (fderiv ℝ (fderiv ℝ f) 0)).trans (hsecond 0)
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hginverse : fderiv ℝ g = fun y => Ring.inverse (fderiv ℝ f (g y)) := by
    funext y
    obtain ⟨e, heder, _, _⟩ :=
      exists_continuousLinearEquiv_with_inverse_sub_id_bound
        (fderiv ℝ f (g y)) (c : ℝ) hc' (hfirst (g y))
    have hd : HasFDerivAt (h : E → E) (e : E →L[ℝ] E) (g y) := by
      rw [heq, heder]
      exact (hf.differentiable (by norm_num) (g y)).hasFDerivAt
    have hi : HasFDerivAt g (e.symm : E →L[ℝ] E) y :=
      hd.of_local_left_inverse h.symm.continuous.continuousAt
        (Filter.Eventually.of_forall h.apply_symm_apply)
    calc
      fderiv ℝ g y = (e.symm : E →L[ℝ] E) := hi.fderiv
      _ = Ring.inverse (fderiv ℝ f (g y)) := by
        rw [← heder, ContinuousLinearMap.ringInverse_equiv, ContinuousLinearMap.inverse_equiv]
  intro x
  obtain ⟨e, heder, henorm, _⟩ :=
    exists_continuousLinearEquiv_with_inverse_sub_id_bound
      (fderiv ℝ f (g x)) (c : ℝ) hc' (hfirst (g x))
  have hinner : HasFDerivAt (fun y => fderiv ℝ f (g y))
      ((fderiv ℝ (fderiv ℝ f) (g x)).comp (fderiv ℝ g x)) x :=
    (hDf.differentiable (by norm_num) (g x)).hasFDerivAt.comp x
      (hinvsmooth.differentiable (by norm_num) x).hasFDerivAt
  have hopinverse : HasFDerivAt (Ring.inverse : (E →L[ℝ] E) → (E →L[ℝ] E))
      (-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E)
        (e.symm : E →L[ℝ] E) (e.symm : E →L[ℝ] E)) (fderiv ℝ f (g x)) := by
    rw [← heder]
    exact hasFDerivAt_ringInverse e.toUnit
  have hcomputed := hopinverse.comp x hinner
  have hformula : fderiv ℝ (fderiv ℝ g) x =
      (-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E)
        (e.symm : E →L[ℝ] E) (e.symm : E →L[ℝ] E)).comp
          ((fderiv ℝ (fderiv ℝ f) (g x)).comp (fderiv ℝ g x)) := by
    calc
      fderiv ℝ (fderiv ℝ g) x =
          fderiv ℝ (fun y => Ring.inverse (fderiv ℝ f (g y))) x :=
        congrArg (fun F : E → (E →L[ℝ] E) => fderiv ℝ F x) hginverse
      _ = _ := hcomputed.fderiv
  have houter : ‖-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E)
      (e.symm : E →L[ℝ] E) (e.symm : E →L[ℝ] E)‖ ≤
        (1 - (c : ℝ))⁻¹ * (1 - (c : ℝ))⁻¹ := by
    rw [norm_neg]
    exact (ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le ℝ (E →L[ℝ] E)
      (e.symm : E →L[ℝ] E) (e.symm : E →L[ℝ] E)).trans
        (mul_le_mul henorm henorm (norm_nonneg _) hB)
  have hinnernorm : ‖(fderiv ℝ (fderiv ℝ f) (g x)).comp (fderiv ℝ g x)‖ ≤
      M * (1 - (c : ℝ))⁻¹ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hsecond (g x)) (hinvbound x).1 (norm_nonneg _) hM)
  change ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ M / (1 - (c : ℝ)) ^ 3
  rw [hformula]
  calc
    ‖(-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E)
        (e.symm : E →L[ℝ] E) (e.symm : E →L[ℝ] E)).comp
          ((fderiv ℝ (fderiv ℝ f) (g x)).comp (fderiv ℝ g x))‖ ≤
        ‖-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E)
          (e.symm : E →L[ℝ] E) (e.symm : E →L[ℝ] E)‖ *
          ‖(fderiv ℝ (fderiv ℝ f) (g x)).comp (fderiv ℝ g x)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ((1 - (c : ℝ))⁻¹ * (1 - (c : ℝ))⁻¹) * (M * (1 - (c : ℝ))⁻¹) :=
      mul_le_mul houter hinnernorm (norm_nonneg _) (mul_nonneg hB hB)
    _ = M / (1 - (c : ℝ)) ^ 3 := by
      rw [div_eq_mul_inv, ← inv_pow]
      ring

end ReifenbergCheegerColding
