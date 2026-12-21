module

public import RicciGeometry.Manifold.ComponentRiemannian
public import IntermediateCurvature.Statement.IsRiemannianVolume

/-!
# The Riemannian volume of an open subset

Let `M` be a smooth Riemannian manifold modelled on `𝔼 n`, with a Borel measurable structure, and
let `U : Opens M` carry the restricted charts and metric (`RicciGeometry.Manifold.OpenSubset`,
`RicciGeometry.Manifold.OpenRiemannian`). This file shows:

* `OpenSubset.chartGram_eq`: the Gram matrix of the metric of `U` in the preferred chart at `x`
  is the Gram matrix of the metric of `M` in the preferred chart at `x.1`, on the chart target
  of `U`;
* `OpenSubset.comap_apply`: `(μ.comap Subtype.val) S = μ (Subtype.val '' S)` for every `S ⊆ U`;
* `OpenSubset.isRiemannianVolume_comap`: if `μ` is the Riemannian volume of `M`, then
  `μ.comap Subtype.val` is the Riemannian volume of `U` (chart-by-chart characterization
  `IntermediateCurvature.IsRiemannianVolume`);
* `OpenSubset.image_eball_component`, `OpenSubset.image_closedEBall_component`: in a Riemannian
  manifold the (open, resp. closed of finite radius) ball of the connected component of `p`
  centred at `p` is, through the inclusion, the ball of `M` centred at `p`;
* `OpenSubset.comap_eball_component`, `OpenSubset.comap_closedEBall_component`: hence the
  restricted volume of those balls is the volume of the balls of `M`.
-/

@[expose] public section

open Set Filter Bundle TopologicalSpace Manifold MeasureTheory
open scoped Manifold Topology ContDiff ENNReal RealInnerProductSpace

namespace RicciGeometry

namespace OpenSubset

section Balls

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] [LocallyConnectedSpace H]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M]

variable (H) in
/-- The open ball of the connected component of `p`, centred at `p`, is the open ball of `M`. -/
theorem image_eball_component (I : ModelWithCorners ℝ E H)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M] (p : M) (r : ℝ≥0∞) :
    Subtype.val '' Metric.eball (⟨p, mem_componentOpens H p⟩ : componentOpens H p) r =
      Metric.eball p r := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro hz
    have hz' : edist p z ≠ ⊤ := by
      rw [edist_comm]
      exact ne_top_of_lt (Metric.mem_eball.1 hz)
    exact ⟨⟨z, mem_connectedComponent_of_edist_ne_top (I := I) hz'⟩, hz, rfl⟩

variable (H) in
/-- The closed ball of finite radius of the connected component of `p`, centred at `p`, is the
closed ball of `M`. -/
theorem image_closedEBall_component (I : ModelWithCorners ℝ E H)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M] (p : M) {r : ℝ≥0∞} (hr : r ≠ ⊤) :
    Subtype.val '' Metric.closedEBall (⟨p, mem_componentOpens H p⟩ : componentOpens H p) r =
      Metric.closedEBall p r := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro hz
    have hz' : edist p z ≠ ⊤ := by
      rw [edist_comm]
      exact ne_top_of_le_ne_top hr (Metric.mem_closedEBall.1 hz)
    exact ⟨⟨z, mem_connectedComponent_of_edist_ne_top (I := I) hz'⟩, hz, rfl⟩

variable [MeasurableSpace M] [BorelSpace M]

/-- The restriction `μ.comap Subtype.val` of a measure to an open subset gives each set the
measure of its image. -/
theorem comap_apply (U : Opens M) (μ : Measure M) (S : Set U) :
    μ.comap Subtype.val S = μ (Subtype.val '' S) :=
  (MeasurableEmbedding.subtype_coe U.isOpen.measurableSet).comap_apply μ S

variable (H) in
/-- The restricted measure of the open ball of the component of `p` is the measure of the open
ball of `M`. -/
theorem comap_eball_component (I : ModelWithCorners ℝ E H)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M] (μ : Measure M) (p : M) (r : ℝ≥0∞) :
    μ.comap Subtype.val
        (Metric.eball (⟨p, mem_componentOpens H p⟩ : componentOpens H p) r) =
      μ (Metric.eball p r) := by
  rw [comap_apply, image_eball_component H I]

variable (H) in
/-- The restricted measure of the closed ball (finite radius) of the component of `p` is the
measure of the closed ball of `M`. -/
theorem comap_closedEBall_component (I : ModelWithCorners ℝ E H)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M] (μ : Measure M) (p : M) {r : ℝ≥0∞} (hr : r ≠ ⊤) :
    μ.comap Subtype.val
        (Metric.closedEBall (⟨p, mem_componentOpens H p⟩ : componentOpens H p) r) =
      μ (Metric.closedEBall p r) := by
  rw [comap_apply, image_closedEBall_component H I p hr]

end Balls

section Volume

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n)
  (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] in
/-- The inner product of `M` read at two equal points. -/
theorem inner_congr_point {q q' : M} (h : q = q') (v w : 𝔼 n) :
    @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ v w = @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) q') _ v w := by
  subst h
  rfl

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n)
  (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- On the chart target of `U`, the derivative of the inverse preferred chart of `U` at `x` is
the derivative of the inverse preferred chart of `M` at `x.1`. -/
theorem mfderiv_extChartAt_symm_eq {U : Opens M} (x : U) {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x).target) (v : 𝔼 n) :
    mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (extChartAt 𝓘(ℝ, 𝔼 n) x).symm y v =
      mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (extChartAt 𝓘(ℝ, 𝔼 n) (x : M)).symm y v := by
  have hT : (extChartAt 𝓘(ℝ, 𝔼 n) x).target ∈ 𝓝 y :=
    (isOpen_extChartAt_target x).mem_nhds hy
  have hd : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (extChartAt 𝓘(ℝ, 𝔼 n) x).symm y :=
    (mdifferentiableOn_extChartAt_symm (I := 𝓘(ℝ, 𝔼 n)) (x := x) y hy).mdifferentiableAt hT
  have hev : (Subtype.val ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x).symm) =ᶠ[𝓝 y]
      (extChartAt 𝓘(ℝ, 𝔼 n) (x : M)).symm :=
    Filter.eventuallyEq_of_mem hT (val_comp_extChartAt_symm_eqOn x)
  have h := (((hasMFDerivAt_subtypeVal (I := 𝓘(ℝ, 𝔼 n)) (U := U) _).comp y
    hd.hasMFDerivAt).congr_of_eventuallyEq hev.symm).mfderiv
  rw [h]
  rfl

/-- **Gram matrices of an open subset.** On the chart target of `U`, the Gram matrix of the
restricted metric in the preferred chart of `U` at `x` is the Gram matrix of the metric of `M`
in the preferred chart at `x.1`. -/
theorem chartGram_eq {U : Opens M} (x : U) {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x).target) :
    IntermediateCurvature.chartGram x y = IntermediateCurvature.chartGram (x : M) y := by
  ext i j
  simp only [IntermediateCurvature.chartGram, Matrix.of_apply]
  have h1 := mfderiv_extChartAt_symm_eq x hy (EuclideanSpace.single i 1)
  have h2 := mfderiv_extChartAt_symm_eq x hy (EuclideanSpace.single j 1)
  refine Eq.trans ?_ (inner_congr_point (M := M) (val_comp_extChartAt_symm_eqOn x hy) _ _)
  exact congrArg₂ (fun a b : 𝔼 n ↦
    @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y : M)) _ a b) h1 h2

variable [MeasurableSpace M] [BorelSpace M]

/-- **The Riemannian volume restricts to open subsets.** If `μ` is the Riemannian volume of `M`,
then `μ.comap Subtype.val` is the Riemannian volume of the open subset `U` (with the restricted
charts and metric). -/
theorem isRiemannianVolume_comap (U : Opens M) {μ : Measure M}
    (hμ : IntermediateCurvature.IsRiemannianVolume n M μ) :
    IntermediateCurvature.IsRiemannianVolume n U (μ.comap Subtype.val) := by
  intro x A hA hAs
  have hemb : MeasurableEmbedding (Subtype.val : U → M) :=
    MeasurableEmbedding.subtype_coe U.isOpen.measurableSet
  rw [hemb.comap_apply]
  have hA' : MeasurableSet (Subtype.val '' A) := hemb.measurableSet_image.2 hA
  have hAs' : Subtype.val '' A ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) (x : M)).source := by
    rintro _ ⟨a, ha, rfl⟩
    have h := hAs ha
    rw [extChartAt_source] at h
    exact h
  rw [hμ (x : M) _ hA' hAs']
  have himg : extChartAt 𝓘(ℝ, 𝔼 n) (x : M) '' (Subtype.val '' A) =
      extChartAt 𝓘(ℝ, 𝔼 n) x '' A := by
    rw [image_image]
    rfl
  have hsub : extChartAt 𝓘(ℝ, 𝔼 n) x '' A ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x).target := by
    rintro _ ⟨a, ha, rfl⟩
    exact (extChartAt 𝓘(ℝ, 𝔼 n) x).map_source (hAs ha)
  rw [himg]
  refine lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub ?_)
  refine ae_restrict_of_forall_mem (isOpen_extChartAt_target x).measurableSet fun y hy ↦ ?_
  dsimp only
  rw [chartGram_eq x hy]

end Volume

end OpenSubset

end RicciGeometry
