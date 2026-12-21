/-
Copyright (c) 2026 Gioacchino Antonelli.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ReifenbergCheegerColding.Calculus.TripleComposition
public import ReifenbergCheegerColding.Calculus.IsometryIdentityBound
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local bounds for a smooth three-map cycle

A conditional analytic estimate for three smooth maps close to isometries whose
reference cycle is close to identity on a scaled ball. It supplies local value
bounds and global first and second derivative bounds. It does not construct a
local modification or establish a cocycle law.
-/

public section

open scoped ContDiff

namespace ReifenbergCheegerColding

/-- A smooth three-map cycle near an isometric reference loop has a local
scaled displacement bound and global derivative bounds. The ambient real normed
space may be trivial, the reference isometries may translate the origin, and
the common nonnegative error may vanish. -/
theorem contDiff_and_bounds_triple_comp_of_isometry_loop_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g h : E → E) (I J K : E ≃ᵢ E) (r t ε : ℝ)
    (hr : 2 ≤ r) (ht : 0 < t) (hε : 0 ≤ ε) (hsmall : ε ≤ 1 / 6)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hfb : ∀ x, ‖f x - I x‖ ≤ ε * t ∧
      ‖fderiv ℝ f x - fderiv ℝ (I : E → E) x‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ε / t)
    (hgb : ∀ x, ‖g x - J x‖ ≤ ε * t ∧
      ‖fderiv ℝ g x - fderiv ℝ (J : E → E) x‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ ε / t)
    (hhb : ∀ x, ‖h x - K x‖ ≤ ε * t ∧
      ‖fderiv ℝ h x - fderiv ℝ (K : E → E) x‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ ε / t)
    (hloop : ∀ x : E, ‖x‖ < r * t → ‖K (J (I x)) - x‖ ≤ ε * t) :
    ContDiff ℝ ∞ (fun x => h (g (f x))) ∧
      (∀ x : E, ‖x‖ < r * t → ‖h (g (f x)) - x‖ ≤ 13 * ε * t) ∧
      (∀ x : E,
        ‖fderiv ℝ (fun y => h (g (f y))) x - ContinuousLinearMap.id ℝ E‖ ≤
          20 * ε ∧
        ‖fderiv ℝ (fderiv ℝ (fun y => h (g (f y)))) x‖ ≤ 36 * ε / t) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have hh2 : ContDiff ℝ 2 h := hh.of_le (by norm_num)
  obtain ⟨_, htriple⟩ := contDiff_and_bounds_triple_comp_near_isometries
    f g h I J K t ε ht hε hsmall hf2 hg2 hh2 hfb hgb hhb
  have hreference : ((I.trans J).trans K : E → E) = fun x => K (J (I x)) := by
    funext x
    exact (IsometryEquiv.trans_apply (I.trans J) K x).trans
      (congrArg K (IsometryEquiv.trans_apply I J x))
  have hreference_bound : ∀ x : E, ‖x‖ < r * t →
      ‖((I.trans J).trans K) x - x‖ ≤ ε * t := by
    intro x hx
    simpa only [IsometryEquiv.trans_apply] using hloop x hx
  have hreference_deriv := isometryEquiv_fderiv_sub_id_le_of_scaled_ball_bound
    ((I.trans J).trans K) r t ε hr ht hε hreference_bound
  rw [hreference] at hreference_deriv
  refine ⟨hh.comp (hg.comp hf), ?_, ?_⟩
  · intro x hx
    calc
      ‖h (g (f x)) - x‖ ≤
          ‖h (g (f x)) - K (J (I x))‖ + ‖K (J (I x)) - x‖ :=
        by simpa only [dist_eq_norm] using dist_triangle (h (g (f x))) (K (J (I x))) x
      _ ≤ 12 * ε * t + ε * t := add_le_add (htriple x).1 (hloop x hx)
      _ = 13 * ε * t := by ring
  · intro x
    refine ⟨?_, (htriple x).2.2⟩
    calc
      ‖fderiv ℝ (fun y => h (g (f y))) x - ContinuousLinearMap.id ℝ E‖ ≤
          ‖fderiv ℝ (fun y => h (g (f y))) x -
            fderiv ℝ (fun y => K (J (I y))) x‖ +
          ‖fderiv ℝ (fun y => K (J (I y))) x - ContinuousLinearMap.id ℝ E‖ :=
        by
          simpa only [dist_eq_norm] using
            (dist_triangle (fderiv ℝ (fun y => h (g (f y))) x)
              (fderiv ℝ (fun y => K (J (I y))) x) (ContinuousLinearMap.id ℝ E))
      _ ≤ 18 * ε + 2 * ε := add_le_add (htriple x).2.1 (hreference_deriv x)
      _ = 20 * ε := by ring

end ReifenbergCheegerColding
