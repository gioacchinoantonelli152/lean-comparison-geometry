module

public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# A function with vanishing `mfderiv` on a connected manifold is constant

Auxiliary lemma for `RicciGeometry.Hodge.ParallelForms`.
-/

@[expose] public section

noncomputable section

open Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace RicciGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- A `C¹` real function with `mfderiv f x = 0` at every point is locally constant. -/
theorem isLocallyConstant_of_mfderiv_eq_zero {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 f)
    (h : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x v) = 0) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  set φ := extChartAt 𝓘(ℝ, E) x with hφ
  have hT : IsOpen φ.target := isOpen_extChartAt_target x
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 hT (φ x) (mem_extChartAt_target x)
  have hg : ∀ z ∈ φ.target, DifferentiableAt ℝ (f ∘ φ.symm) z ∧ fderiv ℝ (f ∘ φ.symm) z = 0 := by
    intro z hz
    have hs : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm z :=
      by
        have := mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, E)) (x := x) hz
        rwa [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] at this
    have hfd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f (φ.symm z) :=
      (hf.mdifferentiableAt one_ne_zero)
    have hc := mfderiv_comp z hfd hs
    refine ⟨?_, ?_⟩
    · exact (mdifferentiableAt_iff_differentiableAt).1 (hfd.comp z hs)
    · ext v
      have e : fderiv ℝ (f ∘ φ.symm) z v =
          (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (f ∘ φ.symm) z v) := by
        rw [mfderiv_eq_fderiv]; rfl
      rw [e, hc]
      exact h _ _
  have hconst : ∀ z ∈ Metric.ball (φ x) r, (f ∘ φ.symm) z = (f ∘ φ.symm) (φ x) := fun z hz ↦
    (Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
      (fun w hw ↦ (hg w (hB hw)).1.differentiableWithinAt) (fun w hw ↦ (hg w (hB hw)).2) hz
      (Metric.mem_ball_self hr))
  have hn : φ ⁻¹' Metric.ball (φ x) r ∈ 𝓝 x :=
    (continuousAt_extChartAt x).preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  filter_upwards [hn, extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x] with y hy hys
  have := hconst (φ y) hy
  have e1 : φ.symm (φ y) = y := φ.left_inv hys
  have e2 : φ.symm (φ x) = x := φ.left_inv (mem_extChartAt_source x)
  have e3 : f (φ.symm (φ y)) = f (φ.symm (φ x)) := this
  rwa [e1, e2] at e3

end RicciGeometry
