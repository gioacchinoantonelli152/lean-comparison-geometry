/-
Copyright (c) 2026 Gioacchino Antonelli.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ReifenbergCheegerColding.Calculus.NearIsometryComposition
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Forward and inverse modification differences

Composition with a small smooth global perturbation of identity gives bounds
for the differences from the actual original map and its actual inverse.
The second derivative difference uses two small second derivative norms,
without a third derivative estimate or an inverse-comparison hypothesis.
-/

public section

open scoped ContDiff

namespace ReifenbergCheegerColding

/-- Both directions of the actual modified equivalence `I.trans F` are smooth
and differ from the original equivalence by at most `7 * K * ε` in the scaled
value, first derivative, and second derivative operator bounds. -/
theorem contDiff_and_bounds_modification_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I F : E ≃ E) (A : E ≃ᵢ E) (t ε K : ℝ)
    (ht : 0 < t) (hε : 0 ≤ ε) (hK : 1 ≤ K) (hsmall : K * ε ≤ 1)
    (hIsmooth : ContDiff ℝ ∞ (I : E → E))
    (hIinvsmooth : ContDiff ℝ ∞ (I.symm : E → E))
    (hFsmooth : ContDiff ℝ ∞ (F : E → E))
    (hFinvsmooth : ContDiff ℝ ∞ (F.symm : E → E))
    (hI : ∀ x, ‖I x - A x‖ ≤ ε * t ∧
      ‖fderiv ℝ (I : E → E) x - fderiv ℝ (A : E → E) x‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ (I : E → E)) x‖ ≤ ε / t)
    (hIinv : ∀ x, ‖I.symm x - A.symm x‖ ≤ ε * t ∧
      ‖fderiv ℝ (I.symm : E → E) x - fderiv ℝ (A.symm : E → E) x‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ (I.symm : E → E)) x‖ ≤ ε / t)
    (hF : ∀ x, ‖F x - x‖ ≤ K * ε * t ∧
      ‖fderiv ℝ (F : E → E) x - ContinuousLinearMap.id ℝ E‖ ≤ K * ε ∧
      ‖fderiv ℝ (fderiv ℝ (F : E → E)) x‖ ≤ K * ε / t)
    (hFinv : ∀ x, ‖F.symm x - x‖ ≤ K * ε * t ∧
      ‖fderiv ℝ (F.symm : E → E) x - ContinuousLinearMap.id ℝ E‖ ≤ K * ε ∧
      ‖fderiv ℝ (fderiv ℝ (F.symm : E → E)) x‖ ≤ K * ε / t) :
    ContDiff ℝ ∞ (I.trans F : E → E) ∧
      ContDiff ℝ ∞ ((I.trans F).symm : E → E) ∧
      (∀ x,
        ‖(I.trans F) x - I x‖ ≤ 7 * K * ε * t ∧
        ‖fderiv ℝ (I.trans F : E → E) x - fderiv ℝ (I : E → E) x‖ ≤ 7 * K * ε ∧
        ‖fderiv ℝ (fderiv ℝ (I.trans F : E → E)) x -
          fderiv ℝ (fderiv ℝ (I : E → E)) x‖ ≤ 7 * K * ε / t ∧
        ‖(I.trans F).symm x - I.symm x‖ ≤ 7 * K * ε * t ∧
        ‖fderiv ℝ ((I.trans F).symm : E → E) x -
          fderiv ℝ (I.symm : E → E) x‖ ≤ 7 * K * ε ∧
        ‖fderiv ℝ (fderiv ℝ ((I.trans F).symm : E → E)) x -
          fderiv ℝ (fderiv ℝ (I.symm : E → E)) x‖ ≤ 7 * K * ε / t) := by
  let γ := K * ε
  have hγ : 0 ≤ γ := mul_nonneg (le_trans zero_le_one hK) hε
  have hεγ : ε ≤ γ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hK hε
  have hIγ (x : E) : ‖I x - A x‖ ≤ γ * t ∧
      ‖fderiv ℝ (I : E → E) x - fderiv ℝ (A : E → E) x‖ ≤ γ ∧
      ‖fderiv ℝ (fderiv ℝ (I : E → E)) x‖ ≤ γ / t :=
    ⟨(hI x).1.trans (mul_le_mul_of_nonneg_right hεγ ht.le),
      (hI x).2.1.trans hεγ,
      (hI x).2.2.trans (div_le_div_of_nonneg_right hεγ ht.le)⟩
  have hIinvγ (x : E) : ‖I.symm x - A.symm x‖ ≤ γ * t ∧
      ‖fderiv ℝ (I.symm : E → E) x - fderiv ℝ (A.symm : E → E) x‖ ≤ γ ∧
      ‖fderiv ℝ (fderiv ℝ (I.symm : E → E)) x‖ ≤ γ / t :=
    ⟨(hIinv x).1.trans (mul_le_mul_of_nonneg_right hεγ ht.le),
      (hIinv x).2.1.trans hεγ,
      (hIinv x).2.2.trans (div_le_div_of_nonneg_right hεγ ht.le)⟩
  have hFγ (x : E) : ‖F x - (IsometryEquiv.refl E) x‖ ≤ γ * t ∧
      ‖fderiv ℝ (F : E → E) x -
        fderiv ℝ (IsometryEquiv.refl E : E → E) x‖ ≤ γ ∧
      ‖fderiv ℝ (fderiv ℝ (F : E → E)) x‖ ≤ γ / t := by
    change ‖F x - x‖ ≤ γ * t ∧
      ‖fderiv ℝ (F : E → E) x - fderiv ℝ (id : E → E) x‖ ≤ γ ∧
      ‖fderiv ℝ (fderiv ℝ (F : E → E)) x‖ ≤ γ / t
    rw [fderiv_id]
    exact hF x
  have hFinvγ (x : E) : ‖F.symm x - (IsometryEquiv.refl E) x‖ ≤ γ * t ∧
      ‖fderiv ℝ (F.symm : E → E) x -
        fderiv ℝ (IsometryEquiv.refl E : E → E) x‖ ≤ γ ∧
      ‖fderiv ℝ (fderiv ℝ (F.symm : E → E)) x‖ ≤ γ / t := by
    change ‖F.symm x - x‖ ≤ γ * t ∧
      ‖fderiv ℝ (F.symm : E → E) x - fderiv ℝ (id : E → E) x‖ ≤ γ ∧
      ‖fderiv ℝ (fderiv ℝ (F.symm : E → E)) x‖ ≤ γ / t
    rw [fderiv_id]
    exact hFinv x
  obtain ⟨_, hforward⟩ := contDiff_and_bounds_comp_near_isometries
    (I : E → E) (F : E → E) A (IsometryEquiv.refl E) t γ ht hγ hsmall
    (hIsmooth.of_le (by norm_num)) (hFsmooth.of_le (by norm_num)) hIγ hFγ
  obtain ⟨_, hinverse⟩ := contDiff_and_bounds_comp_near_isometries
    (F.symm : E → E) (I.symm : E → E) (IsometryEquiv.refl E) A.symm t γ ht hγ hsmall
    (hFinvsmooth.of_le (by norm_num)) (hIinvsmooth.of_le (by norm_num)) hFinvγ hIinvγ
  have hJ : (I.trans F : E → E) = fun x => F (I x) := by
    funext x
    exact Equiv.trans_apply I F x
  have hJinv : ((I.trans F).symm : E → E) = fun x => I.symm (F.symm x) := by
    funext x
    exact Equiv.symm_trans_apply I F x
  simp only [hJ, hJinv]
  refine ⟨hFsmooth.comp hIsmooth, hIinvsmooth.comp hFinvsmooth, ?_⟩
  have htriangle (u v w : E) :
      ‖u - v‖ ≤ ‖u - w‖ + ‖v - w‖ := by
    simpa only [dist_eq_norm] using dist_triangle_right u v w
  have hDtriangle (u v w : E →L[ℝ] E) :
      ‖u - v‖ ≤ ‖u - w‖ + ‖v - w‖ := by
    simpa only [dist_eq_norm] using dist_triangle_right u v w
  have h3 : 3 * γ * t ≤ 7 * γ * t :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (3 : ℝ) ≤ 7) hγ) ht.le
  have h4 : 4 * γ ≤ 7 * γ :=
    mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 7) hγ
  have h7 : 7 * γ = 7 * K * ε := by dsimp only [γ]; ring
  intro x
  simp only [← h7]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      ‖F (I x) - I x‖ ≤ ‖F (I x) - A x‖ + ‖I x - A x‖ := htriangle _ _ _
      _ ≤ 2 * γ * t + γ * t := add_le_add (hforward x).1 (hIγ x).1
      _ = 3 * γ * t := by ring
      _ ≤ 7 * γ * t := h3
  · calc
      ‖fderiv ℝ (fun y => F (I y)) x - fderiv ℝ (I : E → E) x‖ ≤
          ‖fderiv ℝ (fun y => F (I y)) x - fderiv ℝ (A : E → E) x‖ +
          ‖fderiv ℝ (I : E → E) x - fderiv ℝ (A : E → E) x‖ := hDtriangle _ _ _
      _ ≤ 3 * γ + γ := add_le_add (hforward x).2.1 (hIγ x).2.1
      _ = 4 * γ := by ring
      _ ≤ 7 * γ := h4
  · calc
      ‖fderiv ℝ (fderiv ℝ (fun y => F (I y))) x -
          fderiv ℝ (fderiv ℝ (I : E → E)) x‖ ≤
          ‖fderiv ℝ (fderiv ℝ (fun y => F (I y))) x‖ +
          ‖fderiv ℝ (fderiv ℝ (I : E → E)) x‖ := norm_sub_le _ _
      _ ≤ 6 * γ / t + γ / t := add_le_add (hforward x).2.2 (hIγ x).2.2
      _ = 7 * γ / t := by ring
  · calc
      ‖I.symm (F.symm x) - I.symm x‖ ≤
          ‖I.symm (F.symm x) - A.symm x‖ + ‖I.symm x - A.symm x‖ := htriangle _ _ _
      _ ≤ 2 * γ * t + γ * t := add_le_add (hinverse x).1 (hIinvγ x).1
      _ = 3 * γ * t := by ring
      _ ≤ 7 * γ * t := h3
  · calc
      ‖fderiv ℝ (fun y => I.symm (F.symm y)) x - fderiv ℝ (I.symm : E → E) x‖ ≤
          ‖fderiv ℝ (fun y => I.symm (F.symm y)) x - fderiv ℝ (A.symm : E → E) x‖ +
          ‖fderiv ℝ (I.symm : E → E) x - fderiv ℝ (A.symm : E → E) x‖ := hDtriangle _ _ _
      _ ≤ 3 * γ + γ := add_le_add (hinverse x).2.1 (hIinvγ x).2.1
      _ = 4 * γ := by ring
      _ ≤ 7 * γ := h4
  · calc
      ‖fderiv ℝ (fderiv ℝ (fun y => I.symm (F.symm y))) x -
          fderiv ℝ (fderiv ℝ (I.symm : E → E)) x‖ ≤
          ‖fderiv ℝ (fderiv ℝ (fun y => I.symm (F.symm y))) x‖ +
          ‖fderiv ℝ (fderiv ℝ (I.symm : E → E)) x‖ := norm_sub_le _ _
      _ ≤ 6 * γ / t + γ / t := add_le_add (hinverse x).2.2 (hIinvγ x).2.2
      _ = 7 * γ / t := by ring

end ReifenbergCheegerColding
