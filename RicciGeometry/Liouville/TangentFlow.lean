module

public import RicciGeometry.Liouville.Reduction
public import RicciGeometry.Liouville.Globalize

/-!
# The normalized geodesic flow as a local flow on `TM \ 0`

Part of the proof of Lemma 17.4.

* `secondCountableTopology_tangentBundle`: `TM` is second countable when `M` is;
* `isLocalFlowOn_normalizedGeodesicFlow`: `Φ̃` is a flow, the identity on the zero section,
  continuous on `TM \ 0` in space and time;
* **`tangentLiouvilleInput_of_smallTime`**: small-time local invariance of `m` near every point
  of `TM \ 0` implies `TangentLiouvilleInput` (via `map_eq_of_local_invariance`).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Measure Bundle Manifold IntermediateCurvature Filter
open scoped ENNReal Manifold ContDiff Topology

namespace RicciGeometry

open scoped Liouville

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

local notation "TM" => TangentBundle 𝓘(ℝ, 𝔼 n) M

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- The tangent bundle of a second countable manifold is second countable. -/
theorem secondCountableTopology_tangentBundle [SecondCountableTopology M] :
    SecondCountableTopology TM := by
  have : SecondCountableTopology (ModelProd (𝔼 n) (𝔼 n)) :=
    inferInstanceAs (SecondCountableTopology ((𝔼 n) × (𝔼 n)))
  obtain ⟨s₀, hs₀c, hs₀⟩ := TopologicalSpace.countable_cover_nhds
    (fun x : M ↦ chart_source_mem_nhds (𝔼 n) x)
  refine ChartedSpace.secondCountable_of_countable_cover (ModelProd (𝔼 n) (𝔼 n))
    (s := (fun x : M ↦ (⟨x, 0⟩ : TM)) '' s₀) ?_ (hs₀c.image _)
  refine eq_univ_of_forall fun z ↦ ?_
  have hz : z.proj ∈ ⋃ x ∈ s₀, (chartAt (𝔼 n) x).source := by rw [hs₀]; trivial
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hz
  exact mem_iUnion₂.2 ⟨⟨x, 0⟩, mem_image_of_mem _ hx,
    (TangentBundle.mem_chart_source_iff z ⟨x, 0⟩).2 hzx⟩

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

variable (n M) in
/-- `TM \ 0`. -/
def nonzeroTangent : Set TM := {z | 0 < ‖z.2‖}

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] in
theorem isOpen_nonzeroTangent : IsOpen (nonzeroTangent n M) :=
  isOpen_lt continuous_const continuous_norm_tangentBundle

theorem normalizedGeodesicFlow_add (s h : ℝ) (z : TM) :
    normalizedGeodesicFlow h (normalizedGeodesicFlow s z) = normalizedGeodesicFlow (s + h) z := by
  unfold normalizedGeodesicFlow
  rw [show ‖(geodesicFlow z (s / ‖z.2‖)).2‖ = ‖z.2‖ from
    norm_normalizedGeodesicFlow s z, geodesicFlow_add, add_div]

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] in
theorem normalizedGeodesicFlow_zero (z : TM) : normalizedGeodesicFlow 0 z = z := by
  unfold normalizedGeodesicFlow
  rw [zero_div, geodesicFlow_zero]

/-- `Φ̃` is a local flow on `TM \ 0`. -/
theorem isLocalFlowOn_normalizedGeodesicFlow :
    IsLocalFlowOn (normalizedGeodesicFlow (n := n) (M := M)) (nonzeroTangent n M) where
  isOpen := isOpen_nonzeroTangent
  zero := normalizedGeodesicFlow_zero
  add := normalizedGeodesicFlow_add
  measurable := measurable_normalizedGeodesicFlow
  mapsTo s z hz := by
    show 0 < ‖(normalizedGeodesicFlow s z).2‖
    rw [norm_normalizedGeodesicFlow]; exact hz
  eq_self s z hz := by
    have h0 : ‖z.2‖ = 0 := le_antisymm (not_lt.1 hz) (norm_nonneg _)
    unfold normalizedGeodesicFlow
    rw [h0, div_zero, geodesicFlow_zero]
  continuousOn s := by
    refine continuous_geodesicFlowUncurry.comp_continuousOn
      (continuousOn_id.prodMk (continuousOn_const.div
        continuous_norm_tangentBundle.continuousOn fun z hz ↦ (ne_of_gt hz)))
  continuous_time z _ :=
    continuous_geodesicFlowUncurry.comp (continuous_const.prodMk
      (continuous_id.div_const _))

variable [MeasurableSpace M] [BorelSpace M]

variable (n M) in
/-- **Small-time local invariance** of `m` near every point of `TM \ 0` (the remaining local
statement of Liouville's theorem). -/
def TangentLiouvilleLocal [SecondCountableTopology M] (μ : Measure M) : Prop :=
  IsLocalFlowOn.SmallTimeInv (tangentMeasure n μ) (normalizedGeodesicFlow (n := n) (M := M))
    (nonzeroTangent n M)

/-- **Local-to-global**: `TangentLiouvilleLocal` implies `TangentLiouvilleInput`. -/
theorem tangentLiouvilleInput_of_local [SecondCountableTopology M] {μ : Measure M}
    (h : TangentLiouvilleLocal n M μ) : TangentLiouvilleInput n M μ := by
  have := secondCountableTopology_tangentBundle (n := n) (M := M)
  exact map_eq_of_local_invariance isLocalFlowOn_normalizedGeodesicFlow h

end RicciGeometry
