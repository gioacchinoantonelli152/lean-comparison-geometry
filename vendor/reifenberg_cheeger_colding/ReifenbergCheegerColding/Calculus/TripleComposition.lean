module

public import ReifenbergCheegerColding.Calculus.NearIsometryComposition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
open scoped ContDiff
namespace ReifenbergCheegerColding

/-- Global C² operator-norm bounds for three actual maps near isometries.
The references may translate the origin and the real normed space may be
trivial. This is a common-error support estimate, not a local source-norm
composition or cocycle construction theorem. -/
theorem contDiff_and_bounds_triple_comp_near_isometries
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g h : E → E) (I J K : E ≃ᵢ E) (t ε : ℝ)
    (ht : 0 < t) (hε : 0 ≤ ε) (hsmall : ε ≤ 1 / 6)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
    (hfb : ∀ x, ‖f x - I x‖ ≤ ε * t ∧
      ‖fderiv ℝ f x - fderiv ℝ (I : E → E) x‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ε / t)
    (hgb : ∀ x, ‖g x - J x‖ ≤ ε * t ∧
      ‖fderiv ℝ g x - fderiv ℝ (J : E → E) x‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ ε / t)
    (hhb : ∀ x, ‖h x - K x‖ ≤ ε * t ∧
      ‖fderiv ℝ h x - fderiv ℝ (K : E → E) x‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ ε / t) :
    ContDiff ℝ 2 (fun x => h (g (f x))) ∧
      ∀ x, ‖h (g (f x)) - K (J (I x))‖ ≤ 12 * ε * t ∧
        ‖fderiv ℝ (fun y => h (g (f y))) x -
          fderiv ℝ (fun y => K (J (I y))) x‖ ≤ 18 * ε ∧
        ‖fderiv ℝ (fderiv ℝ (fun y => h (g (f y)))) x‖ ≤ 36 * ε / t := by
  have hεone : ε ≤ 1 := by linarith only [hsmall]
  have hδ : 0 ≤ 6 * ε := by linarith only [hε]
  have hδone : 6 * ε ≤ 1 := by linarith only [hsmall]
  have he6 : ε ≤ 6 * ε := by linarith only [hε]
  have h2e6 : 2 * ε ≤ 6 * ε := by linarith only [hε]
  have h3e6 : 3 * ε ≤ 6 * ε := by linarith only [hε]
  obtain ⟨hfg, hfgb⟩ := contDiff_and_bounds_comp_near_isometries
    f g I J t ε ht hε hεone hf hg hfb hgb
  have hIJ : (I.trans J : E → E) = fun x => J (I x) := by
    funext x
    exact IsometryEquiv.trans_apply I J x
  have hfgb' (x : E) : ‖g (f x) - (I.trans J) x‖ ≤ (6 * ε) * t ∧
      ‖fderiv ℝ (fun y => g (f y)) x -
        fderiv ℝ (I.trans J : E → E) x‖ ≤ 6 * ε ∧
      ‖fderiv ℝ (fderiv ℝ (fun y => g (f y))) x‖ ≤ (6 * ε) / t := by
    rw [hIJ]
    exact ⟨(hfgb x).1.trans (mul_le_mul_of_nonneg_right h2e6 ht.le),
      (hfgb x).2.1.trans h3e6, (hfgb x).2.2⟩
  have hhb' (x : E) : ‖h x - K x‖ ≤ (6 * ε) * t ∧
      ‖fderiv ℝ h x - fderiv ℝ (K : E → E) x‖ ≤ 6 * ε ∧
      ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ (6 * ε) / t := by
    exact ⟨(hhb x).1.trans (mul_le_mul_of_nonneg_right he6 ht.le),
      (hhb x).2.1.trans he6,
      (hhb x).2.2.trans (div_le_div_of_nonneg_right he6 ht.le)⟩
  obtain ⟨hcomp, hcompb⟩ := contDiff_and_bounds_comp_near_isometries
    (fun x => g (f x)) h (I.trans J) K t (6 * ε)
    ht hδ hδone hfg hh hfgb' hhb'
  refine ⟨hcomp, ?_⟩
  intro x
  have hx := hcompb x
  simp only [IsometryEquiv.trans_apply] at hx
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ 2 * (6 * ε) * t := hx.1
      _ = 12 * ε * t := by ring
  · calc
      _ ≤ 3 * (6 * ε) := hx.2.1
      _ = 18 * ε := by ring
  · calc
      _ ≤ 6 * (6 * ε) / t := hx.2.2
      _ = 36 * ε / t := by ring

end ReifenbergCheegerColding
