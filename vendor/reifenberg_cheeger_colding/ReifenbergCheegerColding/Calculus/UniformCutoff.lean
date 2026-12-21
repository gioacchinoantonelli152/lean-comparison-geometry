/-
Copyright (c) 2026 Gioacchino Antonelli.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Normed.Group.AddTorsor
import Mathlib.Tactic.Linarith

/-! A fixed normalized smooth kernel, chosen before the bounded set, gives an
actual convolution cutoff. All neighborhoods are genuine metric thickenings,
including for the empty set and zero-dimensional Euclidean space. -/

public section
open Set Metric MeasureTheory ContinuousLinearMap
open scoped ContDiff Convolution Topology Pointwise

namespace ReifenbergCheegerColding

/-- Choose a normalized smooth kernel before the set. Its literal convolution
with the indicator of the quarter-gap thickening of the set's closure is a
smooth compactly supported cutoff, with plateau on that closure and support
in its closed half-gap neighborhood. -/
theorem exists_uniform_convolution_cutoff_kernel (n : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ κ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ κ ∧ HasCompactSupport κ ∧
      (∀ x, 0 ≤ κ x) ∧
      Integrable κ (Measure.addHaar : Measure (EuclideanSpace ℝ (Fin n))) ∧
      (∫ x, κ x ∂(Measure.addHaar : Measure (EuclideanSpace ℝ (Fin n)))) = 1 ∧
      Function.support κ = Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (η / 4) ∧
      ∀ U : Set (EuclideanSpace ℝ (Fin n)), Bornology.IsBounded U →
        let χ : EuclideanSpace ℝ (Fin n) → ℝ :=
          κ ⋆[lsmul ℝ ℝ, (Measure.addHaar : Measure (EuclideanSpace ℝ (Fin n)))]
            (Metric.thickening (η / 4) (closure U)).indicator (fun _ => (1 : ℝ))
        ContDiff ℝ ∞ χ ∧
        (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
        (∀ x ∈ closure U, χ x = 1) ∧
        tsupport χ ⊆ Metric.cthickening (η / 2) (closure U) ∧
        HasCompactSupport χ := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let μ : Measure E := Measure.addHaar
  let φ : ContDiffBump (0 : E) :=
    ⟨η / 8, η / 4, by linarith only [hη], by linarith only [hη]⟩
  let κ : E → ℝ := φ.normed μ
  have hκsmooth : ContDiff ℝ ∞ κ := φ.contDiff_normed
  have hκcompact : HasCompactSupport κ := φ.hasCompactSupport_normed
  have hκnonneg : ∀ x, 0 ≤ κ x := φ.nonneg_normed
  have hκintegrable : Integrable κ μ := φ.integrable_normed
  have hκintegral : ∫ x, κ x ∂μ = 1 := φ.integral_normed
  have hκsupport : Function.support κ = Metric.ball (0 : E) (η / 4) :=
    φ.support_normed_eq
  refine ⟨κ, hκsmooth, hκcompact, hκnonneg, hκintegrable, hκintegral, hκsupport, ?_⟩
  intro U hU
  let T : Set E := Metric.thickening (η / 4) (closure U)
  let g : E → ℝ := T.indicator (fun _ => (1 : ℝ))
  let χ : E → ℝ := κ ⋆[lsmul ℝ ℝ, μ] g
  have hρ : 0 < η / 4 := by linarith only [hη]
  have hTmeas : MeasurableSet T := Metric.isOpen_thickening.measurableSet
  have hg : LocallyIntegrable g μ := (locallyIntegrable_const (1 : ℝ)).indicator hTmeas
  have hgnonneg : ∀ x, 0 ≤ g x := by
    intro x
    by_cases hx : x ∈ T
    · simp only [g, Set.indicator_of_mem hx, zero_le_one]
    · simp only [g, Set.indicator_of_notMem hx, le_refl]
  have hgle : ∀ x, g x ≤ 1 := by
    intro x
    by_cases hx : x ∈ T
    · simp only [g, Set.indicator_of_mem hx, le_refl]
    · simp only [g, Set.indicator_of_notMem hx, zero_le_one]
  have hχsmooth : ContDiff ℝ ∞ χ :=
    hκcompact.contDiff_convolution_left (lsmul ℝ ℝ) hκsmooth hg
  have hconv : ConvolutionExists κ g (lsmul ℝ ℝ) μ :=
    hκcompact.convolutionExists_left (lsmul ℝ ℝ) hκsmooth.continuous hg
  have hconst : ConvolutionExists κ (fun _ : E => (1 : ℝ)) (lsmul ℝ ℝ) μ :=
    hκcompact.convolutionExists_left (lsmul ℝ ℝ) hκsmooth.continuous
      (locallyIntegrable_const (1 : ℝ))
  have hχrange : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := by
    intro x
    constructor
    · change 0 ≤ (κ ⋆[lsmul ℝ ℝ, μ] g) x
      rw [convolution_lsmul]
      simp only [smul_eq_mul]
      exact integral_nonneg (fun t => mul_nonneg (hκnonneg t) (hgnonneg (x - t)))
    · have hm := convolution_mono_right (hconv x) (hconst x) hκnonneg hgle
      have hc : (κ ⋆[lsmul ℝ ℝ, μ] (fun _ : E => (1 : ℝ))) x = 1 :=
        φ.normed_convolution_eq_right (fun _ _ => rfl)
      exact hm.trans_eq hc
  have hplateau : ∀ x ∈ closure U, χ x = 1 := by
    intro x hx
    have hxT : x ∈ T := Metric.self_subset_thickening hρ (closure U) hx
    have hgx : g x = 1 := Set.indicator_of_mem hxT _
    have hlocal : ∀ y ∈ Metric.ball x φ.rOut, g y = g x := by
      intro y hy
      have hyT : y ∈ T := Metric.ball_subset_thickening hx (η / 4) hy
      rw [show g y = 1 from Set.indicator_of_mem hyT _, hgx]
    exact (φ.normed_convolution_eq_right hlocal).trans hgx
  have hsupport : Function.support χ ⊆ Metric.thickening (η / 2) (closure U) := by
    intro x hx
    have hxsum := support_convolution_subset_swap (lsmul ℝ ℝ) hx
    rcases hxsum with ⟨u, hu, v, hv, rfl⟩
    have huT : u ∈ T := by
      by_contra huT
      exact hu (by simp only [g, Set.indicator_of_notMem huT])
    have hvball : v ∈ Metric.ball (0 : E) (η / 4) := by
      rw [← hκsupport]
      exact hv
    have hvnorm : ‖v‖ < η / 4 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hvball
    obtain ⟨w, hw, huw⟩ := Metric.mem_thickening_iff.mp huT
    have hdist : dist (u + v) u = ‖v‖ := by
      simp only [dist_eq_norm, add_sub_cancel_left]
    have ht := dist_triangle (u + v) u w
    rw [hdist] at ht
    apply Metric.mem_thickening_iff.mpr
    refine ⟨w, hw, ?_⟩
    linarith only [ht, huw, hvnorm]
  have htsupport : tsupport χ ⊆ Metric.cthickening (η / 2) (closure U) :=
    (closure_mono hsupport).trans (Metric.closure_thickening_subset_cthickening _ _)
  have hχcompact : HasCompactSupport χ :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport χ)
      (hU.closure.cthickening.subset htsupport)
  exact ⟨hχsmooth, hχrange, hplateau, htsupport, hχcompact⟩

end ReifenbergCheegerColding
