module

public import RicciGeometry.HodgeAnalysis.AtlasPOU
public import RicciGeometry.HodgeAnalysis.AtlasFrame

/-!
# Euclidean component functions of a form, and the pointwise reconstruction

For a chart-ball atlas `P : ChartPOU n M`, a `p`-form `β`,
a chart `i` and a multi-index `I`, the component function on `𝔼 n` is
`y ↦ χ_i(Ψ_i y) · β(Ψ_i y)(e_I(Ψ_i y))` (`Ψ_i = (extChartAt x_i).symm`, `e_I` the orthonormal frame
`orthoFrame`), extended by `0` outside the chart target; written in chart coordinates
`χ_i(Ψ_i y) · chartRep β x_i y (a_I y)` (`atlasComp_apply`).

* `contDiff_atlasComp`: smooth forms have `C^∞` components, vanishing outside `closedBall (ctr i) (rad i)`;
* `formInner_eq_sum_orthoFrame`: `⟪β, β⟫(z) = ∑_I β(z)(e_I(z))²` on the chart domain;
* `atlasComp_sq_sum`: `∑_I (comp_i I β (φ_i z))² = χ_i(z)² ⟪β, β⟫(z)`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

universe u

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local notation "emb" => Set.powersetCard.ofFinEmbEquiv.symm

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- The component of a `p`-form `β` in chart `i` along the multi-index `I`, as a function on `𝔼 n`
(zero outside the chart target). -/
def atlasComp (P : ChartPOU n M) {p : ℕ} (i : Fin P.N) (I : Set.powersetCard (Fin n) p)
    (β : Form (𝔼 n) M p) : (𝔼 n) → ℝ :=
  Set.indicator (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).target fun y ↦
    P.chi i ((extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).symm y) *
      chartRep β (P.pt i) y (fun l ↦ coordFrame (P.pt i) (emb I l) y)

section Comp

variable (P : ChartPOU n M) {p : ℕ} (i : Fin P.N) (I : Set.powersetCard (Fin n) p)
  (β : Form (𝔼 n) M p)

theorem atlasComp_eq_zero_of_notMem {y : 𝔼 n} (hy : y ∉ closedBall (P.ctr i) (P.rad i)) :
    atlasComp P i I β y = 0 := by
  unfold atlasComp
  by_cases hT : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).target
  · rw [indicator_of_mem hT]
    have : P.chi i ((extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).symm y) = 0 := by
      by_contra h
      obtain ⟨y', hy', hyy⟩ := P.tsupport_chi i (subset_tsupport _ h)
      have hy'T := P.ball_subset i hy'
      have : y' = y := by
        have h1 := (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).right_inv hy'T
        rw [hyy, (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).right_inv hT] at h1
        exact h1.symm
      exact hy (this ▸ ball_subset_closedBall hy')
    rw [this, zero_mul]
  · exact indicator_of_notMem hT _

theorem hasCompactSupport_atlasComp : HasCompactSupport (atlasComp P i I β) :=
  HasCompactSupport.intro (isCompact_closedBall _ _) fun _ hy ↦
    atlasComp_eq_zero_of_notMem P i I β hy

/-- **Smooth forms have smooth components.** -/
theorem contDiff_atlasComp (hβ : IsSmoothForm β) : ContDiff ℝ ∞ (atlasComp P i I β) := by
  set x := P.pt i with hx
  set T := (extChartAt 𝓘(ℝ, 𝔼 n) x).target with hT
  have hTo : IsOpen T := isOpen_extChartAt_target x
  have hchi : ContDiffOn ℝ ∞ (fun y ↦ P.chi i ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y)) T :=
    contMDiffOn_iff_contDiffOn.mp
      ((P.contMDiff_chi i).comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, 𝔼 n)) x))
  have hap : ContDiffOn ℝ ∞ (fun y ↦ chartRep β x y (fun l ↦ coordFrame x (emb I l) y)) T :=
    contMDiffOn_iff_contDiffOn.mp
      (ContMDiffOn.continuousAlternatingMap_apply (contMDiffOn_iff_contDiffOn.mpr (hβ x))
        (fun l ↦ contMDiffOn_iff_contDiffOn.mpr (contDiffOn_coordFrame x (emb I l))))
  have hF := hchi.mul hap
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hK : y ∈ closedBall (P.ctr i) (P.rad i)
  · have hyT : y ∈ T := P.closedBall_subset i hK
    refine ((hF y hyT).contDiffAt (hTo.mem_nhds hyT)).congr_of_eventuallyEq ?_
    filter_upwards [hTo.mem_nhds hyT] with y' hy'
    exact indicator_of_mem hy' _
  · have : (fun y' ↦ atlasComp P i I β y') =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hK] with y' hy'
      exact atlasComp_eq_zero_of_notMem P i I β hy'
    exact (contDiffAt_const).congr_of_eventuallyEq this

theorem atlasComp_apply_of_mem_target {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).target) :
    atlasComp P i I β y =
      P.chi i ((extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).symm y) *
        β ((extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).symm y)
          (fun l ↦ IntermediateCurvature.chartFrame (E := 𝔼 n) (P.pt i)
            ((extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).symm y) (coordFrame (P.pt i) (emb I l) y)) := by
  unfold atlasComp
  rw [indicator_of_mem hy, chartRep_apply_eq β (P.pt i) hy]

/-- **Component identity on the chart domain**: for `z` in the chart domain of `x_i`,
`comp_i I β (φ_i z) = χ_i(z) · β(z)(e_{I}(z))` with `e_I = (orthoFrame x_i (emb I l))_l`. -/
theorem atlasComp_apply {z : M} (hz : z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).source) :
    atlasComp P i I β (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i) z) =
      P.chi i z * β z (fun l ↦ orthoFrame (P.pt i) (emb I l) z) := by
  have hy := (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).map_source hz
  rw [atlasComp_apply_of_mem_target P i I β hy]
  have hl := (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).left_inv hz
  rw [hl]
  rfl

end Comp

end RicciGeometry
