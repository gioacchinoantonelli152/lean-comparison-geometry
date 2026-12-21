module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Group.Integral

public section
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped Convolution

namespace ReifenbergCheegerColding

/-- A bounded measurable factor and an integrable kernel give an actual
convolution, uniformly bounded by the kernel's integral norm. -/
theorem convolution_exists_and_norm_le_integral
    {G E E' F : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd G] [MeasurableNeg G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure G) [IsNegInvariant μ] [IsAddLeftInvariant μ]
    (L : E →L[ℝ] E' →L[ℝ] F) (f : G → E) (g : G → E') (B : ℝ)
    (hf : AEStronglyMeasurable f μ) (hg : Integrable g μ)
    (hbound : ∀ t, ‖f t‖ ≤ B) :
    ConvolutionExists f g L μ ∧
      ∀ x, ‖(f ⋆[L, μ] g) x‖ ≤ ‖L‖ * B * ∫ t, ‖g t‖ ∂μ := by
  have hdom (x : G) : Integrable (fun t => (‖L‖ * B) * ‖g (x - t)‖) μ :=
    (hg.norm.comp_sub_left x).const_mul _
  have hle (x t : G) : ‖L (f t) (g (x - t))‖ ≤ (‖L‖ * B) * ‖g (x - t)‖ :=
    L.le_of_opNorm₂_le_of_le le_rfl (hbound t) le_rfl
  refine ⟨?_, ?_⟩
  · intro x
    exact (hdom x).mono'
      (L.aestronglyMeasurable_comp₂ hf (hg.comp_sub_left x).aestronglyMeasurable)
      (Filter.Eventually.of_forall (hle x))
  · intro x
    rw [convolution_def]
    have h := norm_integral_le_of_norm_le (hdom x) (Filter.Eventually.of_forall (hle x))
    have hi : (∫ t, ‖g (x - t)‖ ∂μ) = ∫ t, ‖g t‖ ∂μ :=
      integral_sub_left_eq_self (fun t => ‖g t‖) μ x
    simpa only [integral_const_mul, hi] using h

end ReifenbergCheegerColding
