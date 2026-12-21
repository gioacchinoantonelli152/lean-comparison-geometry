module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open scoped Topology ContDiff
namespace ReifenbergCheegerColding

/-- The local second derivative chain rule in operator norm. Local C² data
suffice, because the first chain rule holds on a neighborhood before it is
differentiated. No global derivative bound or completeness is assumed. -/
theorem norm_second_fderiv_comp_le
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E → F) (g : F → G) (x : E)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g (f x)) :
    ‖fderiv ℝ (fderiv ℝ (fun y => g (f y))) x‖ ≤
      ‖fderiv ℝ g (f x)‖ * ‖fderiv ℝ (fderiv ℝ f) x‖ +
      ‖fderiv ℝ (fderiv ℝ g) (f x)‖ * ‖fderiv ℝ f x‖ ^ 2 := by
  have hfd := hf.differentiableAt (by norm_num : (2 : ℕ∞ω) ≠ 0)
  have hDfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt (by norm_num)
  have hDgd : DifferentiableAt ℝ (fderiv ℝ g) (f x) :=
    (hg.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt (by norm_num)
  have hfirst : fderiv ℝ (fun y => g (f y)) =ᶠ[𝓝 x]
      (fun y => (fderiv ℝ g (f y)).comp (fderiv ℝ f y)) := by
    exact ((hf.eventually (by simp)).and
      (hfd.continuousAt.eventually (hg.eventually (by simp)))).mono
      (fun y hy => fderiv_fun_comp y
        (hy.2.differentiableAt (by norm_num)) (hy.1.differentiableAt (by norm_num)))
  let L := ContinuousLinearMap.compL ℝ E F G
  have hA : ‖L (fderiv ℝ g (f x))‖ ≤ ‖fderiv ℝ g (f x)‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro A
    exact ContinuousLinearMap.opNorm_comp_le _ _
  have hB : ‖L.flip (fderiv ℝ f x)‖ ≤ ‖fderiv ℝ f x‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro A
    exact (ContinuousLinearMap.opNorm_comp_le A (fderiv ℝ f x)).trans_eq (mul_comm _ _)
  rw [hfirst.fderiv_eq]
  have hchain := ((hDgd.hasFDerivAt.comp x hfd.hasFDerivAt).clm_comp
    hDfd.hasFDerivAt).fderiv
  simp only [Function.comp_def] at hchain
  rw [hchain]
  calc
    _ ≤ ‖(L (fderiv ℝ g (f x))).comp (fderiv ℝ (fderiv ℝ f) x)‖ +
        ‖(L.flip (fderiv ℝ f x)).comp
          ((fderiv ℝ (fderiv ℝ g) (f x)).comp (fderiv ℝ f x))‖ := norm_add_le
          ((L (fderiv ℝ g (f x))).comp (fderiv ℝ (fderiv ℝ f) x))
          ((L.flip (fderiv ℝ f x)).comp
            ((fderiv ℝ (fderiv ℝ g) (f x)).comp (fderiv ℝ f x)))
    _ ≤ ‖fderiv ℝ g (f x)‖ * ‖fderiv ℝ (fderiv ℝ f) x‖ +
        ‖fderiv ℝ f x‖ * (‖fderiv ℝ (fderiv ℝ g) (f x)‖ * ‖fderiv ℝ f x‖) := by
      apply add_le_add
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hB (ContinuousLinearMap.opNorm_comp_le _ _)
            (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

end ReifenbergCheegerColding
