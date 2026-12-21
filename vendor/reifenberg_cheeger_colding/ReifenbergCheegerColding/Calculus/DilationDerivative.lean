/-
Copyright (c) 2026 Gioacchino Antonelli.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.NormNum

/-! Actual first and second derivatives of a two-sided scalar dilation.
All regularity hypotheses are local, and the scalar factors may vanish. -/

public section
open scoped ContDiff Topology

namespace ReifenbergCheegerColding

/-- The first derivative of output scaling after input dilation. No sign or
nonzero hypotheses on either scalar are needed. -/
theorem fderiv_scalar_dilation
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (a b : ℝ) (x : E)
    (hf : DifferentiableAt ℝ f (b • x)) :
    fderiv ℝ (fun y => a • f (b • y)) x =
      (a * b) • fderiv ℝ f (b • x) := by
  have hscale : HasFDerivAt (fun y : E => b • y)
      (b • ContinuousLinearMap.id ℝ E) x := by
    simpa only [Pi.smul_def, id_eq] using (hasFDerivAt_id x).const_smul b
  have hder : HasFDerivAt (fun y => a • f (b • y))
      (a • (fderiv ℝ f (b • x)).comp (b • ContinuousLinearMap.id ℝ E)) x :=
    (hf.hasFDerivAt.comp x hscale).const_smul a
  rw [hder.fderiv]
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_smul]

/-- Local C² gives both actual dilation formulas, including the iterated
continuous-linear-map second derivative. The first identity holds near x
before it is differentiated, even though f is not globally regular. -/
theorem fderiv_and_second_fderiv_scalar_dilation
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (a b : ℝ) (x : E)
    (hf : ContDiffAt ℝ 2 f (b • x)) :
    fderiv ℝ (fun y => a • f (b • y)) x =
      (a * b) • fderiv ℝ f (b • x) ∧
    fderiv ℝ (fderiv ℝ (fun y => a • f (b • y))) x =
      (a * b * b) • fderiv ℝ (fderiv ℝ f) (b • x) := by
  refine ⟨fderiv_scalar_dilation f a b x (hf.differentiableAt (by norm_num)), ?_⟩
  have hDf : ContDiffAt ℝ 1 (fderiv ℝ f) (b • x) :=
    hf.fderiv_right (by norm_num)
  have hscale : HasFDerivAt (fun y : E => b • y)
      (b • ContinuousLinearMap.id ℝ E) x := by
    simpa only [Pi.smul_def, id_eq] using (hasFDerivAt_id x).const_smul b
  have hnear : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f (b • y) :=
    hscale.continuousAt.eventually (hf.eventually (by simp))
  have hfirst : fderiv ℝ (fun y => a • f (b • y)) =ᶠ[𝓝 x]
      (fun y => (a * b) • fderiv ℝ f (b • y)) :=
    hnear.mono (fun y hy => fderiv_scalar_dilation f a b y
      (hy.differentiableAt (by norm_num)))
  rw [hfirst.fderiv_eq]
  exact fderiv_scalar_dilation (fderiv ℝ f) (a * b) b x
    (hDf.differentiableAt (by norm_num))

end ReifenbergCheegerColding
