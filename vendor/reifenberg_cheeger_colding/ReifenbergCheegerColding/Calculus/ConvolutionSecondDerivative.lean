module

public import ReifenbergCheegerColding.Calculus.ConvolutionDerivative
import Mathlib.Tactic.NormNum

public section
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped Convolution

namespace ReifenbergCheegerColding

/-- Differentiating on a compact C2 kernel gives a uniform second-derivative
bound without a derivative hypothesis on the bounded measurable factor. -/
theorem norm_second_fderiv_convolution_le_integral
    {G E E' F : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure G) [IsLocallyFiniteMeasure μ] [SFinite μ]
    [IsNegInvariant μ] [IsAddLeftInvariant μ]
    (L : E →L[ℝ] E' →L[ℝ] F) (f : G → E) (g : G → E') (B : ℝ)
    (hf : AEStronglyMeasurable f μ) (hbound : ∀ t, ‖f t‖ ≤ B)
    (hg : ContDiff ℝ 2 g) (hcompact : HasCompactSupport g) :
    ∀ x, ‖fderiv ℝ (fderiv ℝ (f ⋆[L, μ] g)) x‖ ≤
      ‖L‖ * B * ∫ t, ‖fderiv ℝ (fderiv ℝ g) t‖ ∂μ := by
  let := ContinuousLinearMap.hasOpNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E)
    (F := (G →L[ℝ] E') →L[ℝ] G →L[ℝ] F) (σ₁₂ := RingHom.id ℝ)
  have hlocal : LocallyIntegrable f μ :=
    (memLp_top_of_bound hf B (Filter.Eventually.of_forall hbound)).locallyIntegrable le_top
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hg' : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have heq : fderiv ℝ (f ⋆[L, μ] g) = f ⋆[L.precompR G, μ] (fderiv ℝ g) := by
    funext x
    exact (hcompact.hasFDerivAt_convolution_right L hlocal hg1 x).fderiv
  intro x
  rw [heq]
  have h := norm_fderiv_convolution_le_integral μ (L.precompR G) f
    (fderiv ℝ g) B hf hbound hg' (hcompact.fderiv ℝ) x
  have hB : 0 ≤ B := (norm_nonneg (f 0)).trans (hbound 0)
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_precompR_le G L) hB)
    (integral_nonneg (fun t => norm_nonneg (fderiv ℝ (fderiv ℝ g) t))))

end ReifenbergCheegerColding
