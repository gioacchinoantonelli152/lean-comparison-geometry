module

public import ReifenbergCheegerColding.Calculus.IsometryCalculus
public import ReifenbergCheegerColding.Calculus.CompositionSecondDerivative
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open scoped ContDiff
namespace ReifenbergCheegerColding

/-- Global operator-norm composition estimates for two actual maps close to
actual isometry equivalences. The isometries may translate the origin and the
ambient space may be trivial. These are ordinary common-error estimates,
not the full local-domain coordinate-norm source composition lemma. -/
theorem contDiff_and_bounds_comp_near_isometries
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → E) (I J : E ≃ᵢ E) (t ε : ℝ)
    (ht : 0 < t) (hε : 0 ≤ ε) (hεone : ε ≤ 1)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfb : ∀ x, ‖f x - I x‖ ≤ ε * t ∧
      ‖fderiv ℝ f x - fderiv ℝ (I : E → E) x‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ε / t)
    (hgb : ∀ x, ‖g x - J x‖ ≤ ε * t ∧
      ‖fderiv ℝ g x - fderiv ℝ (J : E → E) x‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ ε / t) :
    ContDiff ℝ 2 (fun x => g (f x)) ∧
      ∀ x, ‖g (f x) - J (I x)‖ ≤ 2 * ε * t ∧
        ‖fderiv ℝ (fun y => g (f y)) x -
          fderiv ℝ (fun y => J (I y)) x‖ ≤ 3 * ε ∧
        ‖fderiv ℝ (fderiv ℝ (fun y => g (f y))) x‖ ≤ 6 * ε / t := by
  obtain ⟨hI, _, _⟩ := isometryEquiv_contDiff_fderiv I 2
  obtain ⟨hJ, hJD, _⟩ := isometryEquiv_contDiff_fderiv J 2
  have hfd := hf.differentiable (by norm_num : (2 : ℕ∞ω) ≠ 0)
  have hgd := hg.differentiable (by norm_num : (2 : ℕ∞ω) ≠ 0)
  have hId := hI.differentiable (by norm_num : (2 : ℕ∞ω) ≠ 0)
  have hJd := hJ.differentiable (by norm_num : (2 : ℕ∞ω) ≠ 0)
  have hInorm (x : E) : ‖fderiv ℝ (I : E → E) x‖ ≤ 1 :=
    norm_fderiv_le_of_lipschitz ℝ I.isometry.lipschitzWith
  have hJnorm (x : E) : ‖fderiv ℝ (J : E → E) x‖ ≤ 1 :=
    norm_fderiv_le_of_lipschitz ℝ J.isometry.lipschitzWith
  have hfnorm (x : E) : ‖fderiv ℝ f x‖ ≤ 2 := by
    calc
      _ ≤ ‖fderiv ℝ f x - fderiv ℝ (I : E → E) x‖ +
          ‖fderiv ℝ (I : E → E) x‖ := norm_le_norm_sub_add _ _
      _ ≤ ε + 1 := add_le_add (hfb x).2.1 (hInorm x)
      _ ≤ 1 + 1 := add_le_add hεone le_rfl
      _ = 2 := by norm_num
  have hgnorm (x : E) : ‖fderiv ℝ g x‖ ≤ 2 := by
    calc
      _ ≤ ‖fderiv ℝ g x - fderiv ℝ (J : E → E) x‖ +
          ‖fderiv ℝ (J : E → E) x‖ := norm_le_norm_sub_add _ _
      _ ≤ ε + 1 := add_le_add (hgb x).2.1 (hJnorm x)
      _ ≤ 1 + 1 := add_le_add hεone le_rfl
      _ = 2 := by norm_num
  refine ⟨hg.comp hf, ?_⟩
  intro x
  refine ⟨?_, ?_, ?_⟩
  · have hJdist : ‖J (f x) - J (I x)‖ = ‖f x - I x‖ := by
      simpa only [dist_eq_norm] using J.dist_eq (f x) (I x)
    calc
      ‖g (f x) - J (I x)‖ =
          ‖(g (f x) - J (f x)) + (J (f x) - J (I x))‖ := by
        rw [sub_add_sub_cancel]
      _ ≤ ‖g (f x) - J (f x)‖ + ‖J (f x) - J (I x)‖ := norm_add_le _ _
      _ = ‖g (f x) - J (f x)‖ + ‖f x - I x‖ := by rw [hJdist]
      _ ≤ ε * t + ε * t := add_le_add (hgb (f x)).1 (hfb x).1
      _ = 2 * ε * t := by ring
  · have hJconst : fderiv ℝ (J : E → E) (I x) =
        fderiv ℝ (J : E → E) (f x) := (hJD _).trans (hJD _).symm
    rw [fderiv_fun_comp x (hgd (f x)) (hfd x),
      fderiv_fun_comp x (hJd (I x)) (hId x), hJconst]
    have halg : (fderiv ℝ g (f x)).comp (fderiv ℝ f x) -
        (fderiv ℝ (J : E → E) (f x)).comp (fderiv ℝ (I : E → E) x) =
        (fderiv ℝ g (f x) - fderiv ℝ (J : E → E) (f x)).comp (fderiv ℝ f x) +
        (fderiv ℝ (J : E → E) (f x)).comp
          (fderiv ℝ f x - fderiv ℝ (I : E → E) x) := by
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, sub_add_sub_cancel]
    rw [halg]
    calc
      _ ≤ ‖(fderiv ℝ g (f x) - fderiv ℝ (J : E → E) (f x)).comp
            (fderiv ℝ f x)‖ +
          ‖(fderiv ℝ (J : E → E) (f x)).comp
            (fderiv ℝ f x - fderiv ℝ (I : E → E) x)‖ := norm_add_le
              ((fderiv ℝ g (f x) - fderiv ℝ (J : E → E) (f x)).comp
                (fderiv ℝ f x))
              ((fderiv ℝ (J : E → E) (f x)).comp
                (fderiv ℝ f x - fderiv ℝ (I : E → E) x))
      _ ≤ ε * 2 + 1 * ε := by
        apply add_le_add
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul (hgb (f x)).2.1 (hfnorm x) (norm_nonneg _) hε)
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul (hJnorm (f x)) (hfb x).2.1 (norm_nonneg _) zero_le_one)
      _ = 3 * ε := by ring
  · have hεdiv : 0 ≤ ε / t := div_nonneg hε ht.le
    have hsq : ‖fderiv ℝ f x‖ ^ 2 ≤ 4 := by
      calc
        _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hfnorm x) 2
        _ = 4 := by norm_num
    calc
      _ ≤ ‖fderiv ℝ g (f x)‖ * ‖fderiv ℝ (fderiv ℝ f) x‖ +
          ‖fderiv ℝ (fderiv ℝ g) (f x)‖ * ‖fderiv ℝ f x‖ ^ 2 :=
        norm_second_fderiv_comp_le f g x hf.contDiffAt hg.contDiffAt
      _ ≤ 2 * (ε / t) + (ε / t) * 4 := by
        apply add_le_add
        · exact mul_le_mul (hgnorm (f x)) (hfb x).2.2 (norm_nonneg _) (by norm_num)
        · exact mul_le_mul (hgb (f x)).2.2 hsq (sq_nonneg _) hεdiv
      _ = 6 * ε / t := by ring

end ReifenbergCheegerColding
