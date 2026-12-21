module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Algebra.Support
import ReifenbergCheegerColding.Calculus.UniformCutoff
import ReifenbergCheegerColding.Calculus.ConvolutionSecondDerivative
import Mathlib.Tactic.Linarith

public section
open Set Metric MeasureTheory ContinuousLinearMap
open scoped ContDiff Convolution Topology

namespace ReifenbergCheegerColding

/-- A fixed positive gap gives smooth cutoffs with both derivative bounds
chosen before the bounded set. This is the unit-scale neighborhood version. -/
theorem exists_cutoff_with_uniform_derivative_bounds (n : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ U : Set (EuclideanSpace ℝ (Fin n)), Bornology.IsBounded U →
        ∃ χ : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
          (∀ x ∈ closure U, χ x = 1) ∧
          tsupport χ ⊆ Metric.cthickening (η / 2) (closure U) ∧
          HasCompactSupport χ ∧
          ∀ x, ‖fderiv ℝ χ x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ χ) x‖ ≤ C := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let μ : Measure E := Measure.addHaar
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  obtain ⟨κ, hκsmooth, hκcompact, _, _, _, _, hcutoff⟩ :=
    exists_uniform_convolution_cutoff_kernel n η hη
  let A : ℝ := ‖L‖ * ∫ t, ‖fderiv ℝ κ t‖ ∂μ
  let B : ℝ := ‖L‖ * ∫ t, ‖fderiv ℝ (fderiv ℝ κ) t‖ ∂μ
  have hA : 0 ≤ A := mul_nonneg (norm_nonneg L)
    (integral_nonneg (fun t => norm_nonneg (fderiv ℝ κ t)))
  have hB : 0 ≤ B := mul_nonneg (norm_nonneg L)
    (integral_nonneg (fun t => norm_nonneg (fderiv ℝ (fderiv ℝ κ) t)))
  refine ⟨A + B + 1, by linarith only [hA, hB], ?_⟩
  intro U hU
  let T : Set E := Metric.thickening (η / 4) (closure U)
  let g : E → ℝ := T.indicator (fun _ => (1 : ℝ))
  let χ : E → ℝ := κ ⋆[L, μ] g
  obtain ⟨hsmooth, hrange, hplateau, hsupport, hcompact⟩ := hcutoff U hU
  refine ⟨χ, hsmooth, hrange, hplateau, hsupport, hcompact, ?_⟩
  have hlocal : LocallyIntegrable g μ :=
    (locallyIntegrable_const (1 : ℝ)).indicator Metric.isOpen_thickening.measurableSet
  have hg : AEStronglyMeasurable g μ := hlocal.aestronglyMeasurable
  have hgbound : ∀ t, ‖g t‖ ≤ 1 := by
    intro t
    by_cases ht : t ∈ T <;> simp [g, ht]
  have hL : L.flip = L := by
    ext
    simp only [L, flip_apply, lsmul_apply, smul_eq_mul]
  have hχ : χ = g ⋆[L, μ] κ := convolution_symm L hL
  have hκ1 : ContDiff ℝ 1 κ := hκsmooth.of_le (by simp)
  have hκ2 : ContDiff ℝ 2 κ := hκsmooth.of_le (by simp)
  have hd1 (x : E) : ‖fderiv ℝ χ x‖ ≤ A := by
    rw [hχ]
    simpa only [mul_one] using
      norm_fderiv_convolution_le_integral μ L g κ 1 hg hgbound hκ1 hκcompact x
  have hd2 (x : E) : ‖fderiv ℝ (fderiv ℝ χ) x‖ ≤ B := by
    rw [hχ]
    simpa only [mul_one] using
      norm_second_fderiv_convolution_le_integral μ L g κ 1 hg hgbound hκ2 hκcompact x
  intro x
  exact ⟨(hd1 x).trans (by linarith only [hB]),
    (hd2 x).trans (by linarith only [hA])⟩

end ReifenbergCheegerColding
