module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Riemannian coverings

`IsRiemannianCover pr`: a Mathlib covering map that is a smooth local diffeomorphism with isometric
differential (`g' = pr^* g`).  Surjectivity is proved from connectedness of the base and
nonemptiness of the cover.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u v

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  {M' : Type v} [EMetricSpace M'] [ChartedSpace (𝔼 n) M'] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M']
  [RiemannianBundle (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- `pr : M' → M` is a Riemannian covering: a smooth covering map (Mathlib covering map whose sheets
are mapped diffeomorphically, i.e. a local diffeomorphism) whose differential is isometric
(`g' = pr^* g`). -/
structure IsRiemannianCover (pr : M' → M) : Prop where
  isCoveringMap : IsCoveringMap pr
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ pr
  inner_mfderiv : ∀ (x : M') (v w : TangentSpace 𝓘(ℝ, 𝔼 n) x),
    @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (pr x)) _ (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) pr x v)
      (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) pr x w) = @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v w

/-- A covering map with connected base and nonempty total space is surjective: the range is open
and closed (over a point outside the range the fibre is empty, so is the preimage of an evenly
covering neighbourhood). -/
theorem isCoveringMap_surjective_of_connectedSpace {X E : Type*} [TopologicalSpace X]
    [TopologicalSpace E] [ConnectedSpace X] [Nonempty E] {p : E → X} (hp : IsCoveringMap p) :
    Function.Surjective p := by
  have hopen : IsOpen (range p) := hp.isOpenMap.isOpen_range
  have hclosed : IsClosed (range p) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨hdisc, U, hyU, hU, -, H, hH⟩ := hp y
    refine Filter.mem_of_superset (hU.mem_nhds hyU) ?_
    intro z hz hzr
    obtain ⟨e, rfl⟩ := hzr
    have he : e ∈ p ⁻¹' U := hz
    refine hy ⟨H.symm (⟨y, hyU⟩, (H ⟨e, he⟩).2), ?_⟩
    have := hH (H.symm (⟨y, hyU⟩, (H ⟨e, he⟩).2))
    simpa using this.symm
  intro x
  have : range p = univ :=
    (isClopen_iff.mp ⟨hclosed, hopen⟩).resolve_left (range_nonempty p).ne_empty
  have hx : x ∈ range p := by rw [this]; exact mem_univ x
  exact hx

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M'] in
/-- Surjectivity of a Riemannian covering (connected base, nonempty cover). -/
theorem IsRiemannianCover.surjective [ConnectedSpace M] [Nonempty M'] {pr : M' → M}
    (hpr : IsRiemannianCover (n := n) pr) : Function.Surjective pr :=
  isCoveringMap_surjective_of_connectedSpace hpr.isCoveringMap

/-- A manifold modelled on `𝔼 n` is locally path connected. -/
theorem locallyPathConnectedSpace_of_euclidean (N : Type*) [TopologicalSpace N]
    [ChartedSpace (𝔼 n) N] : LocallyPathConnectedSpace N :=
  ChartedSpace.locallyPathConnectedSpace (𝔼 n) N

/-- A simply connected space (e.g. a universal Riemannian cover) is connected. -/
theorem connectedSpace_of_simplyConnectedSpace (X : Type*) [TopologicalSpace X]
    [SimplyConnectedSpace X] : ConnectedSpace X := inferInstance

/-- A simply connected space (e.g. a universal Riemannian cover) is nonempty. -/
theorem nonempty_of_simplyConnectedSpace (X : Type*) [TopologicalSpace X]
    [SimplyConnectedSpace X] : Nonempty X := inferInstance

end RicciGeometry
