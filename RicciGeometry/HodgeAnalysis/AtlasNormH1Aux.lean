module

public import RicciGeometry.HodgeAnalysis.AtlasRecon
public import IntermediateCurvature.PDE.ChartTransfer2

/-!
# Uniform bounds on the chart balls

On the compact closed ball `K_i` in the chart target of the
atlas chart `i`, the following quantities are bounded uniformly (compactness and continuity):

* the chart metric, `chartMetric x y v v ≤ C_g ‖v‖²`;
* the connection coefficients of the orthonormal coordinate frame,
  `‖Γ(y)‖ ‖a_k y‖ + ‖D a_k(y)‖ ≤ C_w`, with `Γ` the Christoffel CLM `christoffelCLM`;
* the derivative of the cut-off in the chart, `‖D(χ_i ∘ Ψ_i)(y)‖ ≤ C_χ`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

open IntermediateCurvature (chartMetric)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

local instance instNACGBilinH1 : NormedAddCommGroup ((𝔼 n) →L[ℝ] (𝔼 n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNACGChrH1 : NormedAddCommGroup ((𝔼 n) →L[ℝ] (𝔼 n) →L[ℝ] (𝔼 n)) :=
  ContinuousLinearMap.toNormedAddCommGroup

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem exists_bound_of_continuousOn_closedBall (P : ChartPOU n M) (i : Fin P.N) {F : Type*}
    [NormedAddCommGroup F] {f : (𝔼 n) → F}
    (hf : ContinuousOn f (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ closedBall (P.ctr i) (P.rad i), ‖f y‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (P.ctr i) (P.rad i)).exists_bound_of_continuousOn
    (hf.mono (P.closedBall_subset i))
  exact ⟨max C 0, le_max_right _ _, fun y hy ↦ (hC y hy).trans (le_max_left _ _)⟩

variable (P : ChartPOU n M) (i : Fin P.N)

/-- **Uniform bounds on the chart ball** `K_i`: the chart metric, the connection coefficients of the
coordinate frame and the derivative of the cut-off. -/
theorem exists_atlas_bounds :
    ∃ Cg Cw Cχ : ℝ, 0 ≤ Cg ∧ 0 ≤ Cw ∧ 0 ≤ Cχ ∧ ∀ y ∈ closedBall (P.ctr i) (P.rad i),
      (∀ v : 𝔼 n, chartMetric (P.pt i) y v v ≤ Cg * ‖v‖ ^ 2) ∧
      (∀ k : Fin n, ‖christoffelCLM (P.pt i) y‖ * ‖coordFrame (P.pt i) k y‖ +
          ‖fderiv ℝ (coordFrame (P.pt i) k) y‖ ≤ Cw) ∧
      ‖fderiv ℝ (fun y' ↦ P.chi i ((extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).symm y')) y‖ ≤ Cχ := by
  set x := P.pt i with hx
  set T := (extChartAt 𝓘(ℝ, 𝔼 n) x).target with hT
  have hTo : IsOpen T := isOpen_extChartAt_target x
  obtain ⟨Cg, hCg0, hCg⟩ := exists_bound_of_continuousOn_closedBall P i
    (IntermediateCurvature.contDiffOn_chartMetric (M := M) x).continuousOn
  have hk : ∀ k : Fin n, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ closedBall (P.ctr i) (P.rad i),
      ‖christoffelCLM x y‖ * ‖coordFrame x k y‖ + ‖fderiv ℝ (coordFrame x k) y‖ ≤ C := by
    intro k
    have hΓ : ContinuousOn (fun y ↦ ‖christoffelCLM (E := 𝔼 n) x y‖ * ‖coordFrame x k y‖ +
        ‖fderiv ℝ (coordFrame x k) y‖) T :=
      (((contDiffOn_christoffelCLM (E := 𝔼 n) x).continuousOn.norm).mul
        (contDiffOn_coordFrame x k).continuousOn.norm).add
        ((contDiffOn_coordFrame x k).continuousOn_fderiv_of_isOpen hTo (by simp)).norm
    obtain ⟨C, hC0, hC⟩ := exists_bound_of_continuousOn_closedBall P i hΓ
    exact ⟨C, hC0, fun y hy ↦ (le_abs_self _).trans (by simpa using hC y hy)⟩
  choose Ck hCk0 hCk using hk
  have hchi : ContDiffOn ℝ ∞ (P.chi i ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x).symm) T :=
    IntermediateCurvature.PDE.contDiffOn_comp_extChartAt_symm (P.contMDiff_chi i) x
  obtain ⟨Cχ, hCχ0, hCχ⟩ := exists_bound_of_continuousOn_closedBall P i
    (hchi.continuousOn_fderiv_of_isOpen hTo (by simp))
  refine ⟨Cg, ∑ k, Ck k, Cχ, hCg0, Finset.sum_nonneg fun k _ ↦ hCk0 k, hCχ0, fun y hy ↦
    ⟨fun v ↦ ?_, fun k ↦ ?_, hCχ y hy⟩⟩
  · calc chartMetric x y v v ≤ ‖chartMetric x y v v‖ := le_abs_self _
      _ ≤ ‖chartMetric x y‖ * ‖v‖ * ‖v‖ := by
        refine ((chartMetric x y v).le_opNorm v).trans ?_
        exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ Cg * ‖v‖ ^ 2 := by
        rw [sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCg y hy) (norm_nonneg _))
          (norm_nonneg _)
  · exact (hCk k y hy).trans (Finset.single_le_sum (f := Ck) (fun k _ ↦ hCk0 k) (Finset.mem_univ k))

end RicciGeometry
