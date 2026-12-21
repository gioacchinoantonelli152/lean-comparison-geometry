module

public import ReifenbergCheegerColding.Calculus.ConvolutionBound
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

public section
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped Convolution

namespace ReifenbergCheegerColding

/-- A compactly supported C1 kernel gives a uniform derivative bound for
convolution with a bounded measurable factor. Local integrability and the
integrability of the differentiated kernel are produced in the proof. -/
theorem norm_fderiv_convolution_le_integral
    {G E E' F : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure G) [IsLocallyFiniteMeasure μ] [SFinite μ]
    [IsNegInvariant μ] [IsAddLeftInvariant μ]
    (L : E →L[ℝ] E' →L[ℝ] F) (f : G → E) (g : G → E') (B : ℝ)
    (hf : AEStronglyMeasurable f μ) (hbound : ∀ t, ‖f t‖ ≤ B)
    (hg : ContDiff ℝ 1 g) (hcompact : HasCompactSupport g) :
    ∀ x, ‖fderiv ℝ (f ⋆[L, μ] g) x‖ ≤
      ‖L‖ * B * ∫ t, ‖fderiv ℝ g t‖ ∂μ := by
  let := ContinuousLinearMap.hasOpNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E)
    (F := (G →L[ℝ] E') →L[ℝ] G →L[ℝ] F) (σ₁₂ := RingHom.id ℝ)
  have hlocal : LocallyIntegrable f μ :=
    (memLp_top_of_bound hf B (Filter.Eventually.of_forall hbound)).locallyIntegrable le_top
  have hg' : Integrable (fderiv ℝ g) μ :=
    (hg.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hcompact.fderiv ℝ)
  intro x
  rw [(hcompact.hasFDerivAt_convolution_right L hlocal hg x).fderiv]
  have h := (convolution_exists_and_norm_le_integral μ (L.precompR G) f
    (fderiv ℝ g) B hf hg' hbound).2 x
  have hB : 0 ≤ B := (norm_nonneg (f 0)).trans (hbound 0)
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_precompR_le G L) hB)
    (integral_nonneg (fun t => norm_nonneg (fderiv ℝ g t))))

end ReifenbergCheegerColding
