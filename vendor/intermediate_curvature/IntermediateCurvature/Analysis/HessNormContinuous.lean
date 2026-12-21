module

public import IntermediateCurvature.Analysis.HessGeodesic
public import IntermediateCurvature.Analysis.BochnerPointwise
public import IntermediateCurvature.Foundations.LeviCivitaSmooth
public import IntermediateCurvature.Foundations.FrameSmooth
public import IntermediateCurvature.Analysis.CurvatureIdentity

/-!
# Continuity of the Hessian norm

For `w` of class `C²`, `z ↦ |Hess w|²_HS(z)` is continuous (`continuous_hsNormSq_rhess`), hence so
is `hessNormE E w = ofReal √|Hess w|²_HS` (`continuous_hessNormE`). This is what makes the segment
inequality applicable to `hessNormE`.

Proof: near `x`, take the local frame `Eᵢ` of the tangent bundle's trivialization at `x`, with
Gram matrix `G`. Since `Hess w` is symmetric, `|Hess w|²_HS = tr(Hess w ∘ Hess w) =
Σᵢⱼ (G⁻¹)ᵢⱼ ⟪∇_{Eᵢ} ∇w, ∇_{Eⱼ} ∇w⟫` (`trace_eq_sum_gram_inv`). The fields `∇_{Eᵢ} ∇w` are continuous
(`contMDiffAt_leviCivitaConnection` with `k = 0`, since `∇w` is `C¹`), and so is `G⁻¹` near `x`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Matrix
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

namespace IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- **Continuity of the Hilbert–Schmidt norm of the Hessian** of a `C²` function. -/
theorem continuous_hsNormSq_rhess {w : M → ℝ} (hw : CMDiff 2 w) :
    Continuous fun z ↦ hsNormSq (rhess E w z) := by
  classical
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  set b := Module.finBasis ℝ E with hb
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x with he
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  set Ef := e.localFrame b with hEf
  have hE : ∀ l, CMDiffAt 1 (T% (Ef l)) x := fun l ↦
    (contMDiffAt_localFrame_of_mem (I := 𝓘(ℝ, E)) ∞ e b l hx).of_le (by simp)
  have hgrad : CMDiffAt 1 (T% (rgrad (E := E) w)) x := contMDiff_rgrad hw x
  have hA : ∀ i, CMDiffAt 0 (T% (fun y ↦ rhess E w y (Ef i y))) x := fun i ↦
    contMDiffAt_cov_zero (hE i) hgrad
  have hinner : ∀ i j,
      ContinuousAt (fun y ↦ ⟪rhess E w y (Ef i y), rhess E w y (Ef j y)⟫) x := fun i j ↦
    (contMDiffAt_inner_two (hA i) (hA j)).continuousAt
  set G : M → Matrix _ _ ℝ := fun y ↦ gram ℝ (fun l ↦ Ef l y) with hG
  have hGc : ContinuousAt G x := by
    refine continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦ ?_
    exact (contMDiffAt_inner_two (hE i) (hE j)).continuousAt
  have hdet : ∀ y ∈ e.baseSet, (G y).det ≠ 0 := by
    intro y hy
    rw [hG, ne_eq, ← ne_eq, det_gram_ne_zero_iff_linearIndependent]
    simpa [hEf, Bundle.Trivialization.localFrame_apply_of_mem_baseSet _ _ hy] using
      (e.basisAt b hy).linearIndependent
  have hGinv : ContinuousAt (fun y ↦ (G y)⁻¹) x := by
    refine (continuousAt_matrix_inv (G x) ?_).comp hGc
    have : ContinuousAt (fun r : ℝ ↦ r⁻¹) (G x).det := continuousAt_inv₀ (hdet x hx)
    simpa [Ring.inverse_eq_inv'] using this
  have hev : (fun z ↦ hsNormSq (rhess E w z)) =ᶠ[𝓝 x] fun y ↦
      ∑ i, ∑ j, (G y)⁻¹ i j * ⟪rhess E w y (Ef i y), rhess E w y (Ef j y)⟫ := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    have hsymm := rhess_symm (E := E) hw y
    rw [← trace_comp_self_eq_hsNormSq _ hsymm, trace_eq_sum_gram_inv (e.basisAt b hy)]
    have hB : ⇑(e.basisAt b hy) = fun l ↦ Ef l y := by
      funext l; simp [hEf, Bundle.Trivialization.localFrame_apply_of_mem_baseSet _ _ hy]
    rw [hB]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ContinuousLinearMap.comp_apply, hsymm]
  refine ContinuousAt.congr ?_ hev.symm
  refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
  exact ((continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hGinv)).mul
    (hinner i j)

/-- `hessNormE E w` is continuous for `w` of class `C²`. -/
theorem continuous_hessNormE {w : M → ℝ} (hw : CMDiff 2 w) : Continuous (hessNormE E w) :=
  ENNReal.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_hsNormSq_rhess hw))

end IntermediateCurvature
