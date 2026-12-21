module

public import RicciGeometry.Covering.RiemannianCover
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Fundamental set of a compact base, and finiteness of `π₁`

* `IsRiemannianCover.exists_isCompact_surjOn`: for a Riemannian cover of a compact manifold with
  surjective projection there is a compact `K ⊆ M'` meeting every fibre.  (The printed form without
  surjectivity is false: an empty total space over a nonempty base is a covering map.)
* `IsCoveringMap.injective_monodromy_apply`: for a covering `p : E → X` with `E` simply connected,
  `π₁(X, x)` injects into the fibre over `x` through the monodromy action on a point `e`.
* `IsCoveringMap.finite_fundamentalGroup`: finite fibre implies finite `π₁`.
* `IsCoveringMap.finite_fiber_of_compactSpace`: compact total space implies finite fibres.
-/

@[expose] public section

noncomputable section

open Set Function Topology Bundle Manifold
open scoped Manifold ContDiff

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u v

/-- General fundamental-set lemma: a surjective local homeomorphism from a locally compact space onto
a compact space admits a compact set meeting every fibre. -/
theorem exists_isCompact_surjOn_of_isOpenMap {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [CompactSpace X] [LocallyCompactSpace E] {p : E → X} (hopen : IsOpenMap p)
    (hsurj : Function.Surjective p) :
    ∃ K : Set E, IsCompact K ∧ ∀ x : X, ∃ y ∈ K, p y = x := by
  classical
  have h : ∀ x : X, ∃ K : Set E, IsCompact K ∧ p '' K ∈ 𝓝 x := fun x ↦ by
    obtain ⟨y, rfl⟩ := hsurj x
    obtain ⟨K, hKc, hKn⟩ := exists_compact_mem_nhds y
    exact ⟨K, hKc, hopen.image_mem_nhds hKn⟩
  choose K hKc hKn using h
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x ↦ p '' K x) hKn
  refine ⟨⋃ x ∈ t, K x, t.isCompact_biUnion fun x _ ↦ hKc x, fun x ↦ ?_⟩
  have hx : x ∈ ⋃ z ∈ t, p '' K z := by rw [ht]; exact mem_univ x
  simp only [mem_iUnion] at hx ⊢
  obtain ⟨z, hz, y, hy, rfl⟩ := hx
  exact ⟨y, ⟨z, hz, hy⟩, rfl⟩

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  {M' : Type v} [EMetricSpace M'] [ChartedSpace (𝔼 n) M'] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M']
  [RiemannianBundle (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M'] in
/-- **Fundamental set.** A Riemannian cover of a compact manifold with surjective projection has a
compact set meeting every fibre.  (Surjectivity is automatic for connected `M` and nonempty `M'`,
see `IsRiemannianCover.surjective`.) -/
theorem IsRiemannianCover.exists_isCompact_surjOn [CompactSpace M] {pr : M' → M}
    (hpr : IsRiemannianCover (n := n) pr) (hsurj : Function.Surjective pr) :
    ∃ K : Set M', IsCompact K ∧ ∀ x : M, ∃ y ∈ K, pr y = x :=
  have : LocallyCompactSpace M' := ChartedSpace.locallyCompactSpace (𝔼 n) M'
  exists_isCompact_surjOn_of_isOpenMap hpr.isCoveringMap.isOpenMap hsurj

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M'] in
/-- Fundamental set, connected form: `M` compact and connected, `M'` nonempty. -/
theorem IsRiemannianCover.exists_isCompact_surjOn_of_connected [CompactSpace M] [ConnectedSpace M]
    [Nonempty M'] {pr : M' → M} (hpr : IsRiemannianCover (n := n) pr) :
    ∃ K : Set M', IsCompact K ∧ ∀ x : M, ∃ y ∈ K, pr y = x :=
  hpr.exists_isCompact_surjOn hpr.surjective

end RicciGeometry

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- **`π₁` injects into the fibre.** For a covering `p : E → X` with `E` simply connected, the map
`γ ↦ γ • e` (monodromy) from `π₁(X, x)` to the fibre is injective.  (General-covering version of
`IsQuotientCoveringMap.monodromyPerm_injective`.) -/
theorem injective_monodromy_apply [SimplyConnectedSpace E] (cov : IsCoveringMap p) {x : X}
    (e : p ⁻¹' {x}) :
    Function.Injective fun γ : FundamentalGroup X x ↦ cov.monodromy γ.asHom e := by
  intro γ γ' h
  simp only at h
  have ha := cov.map_liftPathQuotient γ.asHom e
  have hb := cov.map_liftPathQuotient γ'.asHom e
  have hy : ((cov.monodromy γ'.asHom e : p ⁻¹' {x}) : E) = (cov.monodromy γ.asHom e : E) :=
    congrArg Subtype.val h.symm
  have hab : cov.liftPathQuotient γ'.asHom e =
      (cov.liftPathQuotient γ.asHom e).cast rfl hy := Subsingleton.elim _ _
  rw [hab, Path.Homotopic.Quotient.map_cast, ha] at hb
  have inj : ∀ {a b a' b' : X} (q q' : Path.Homotopic.Quotient a b) (ha : a' = a) (hb : b' = b),
      q.cast ha hb = q'.cast ha hb → q = q' := by
    intro a b a' b' q q' ha hb h
    subst ha hb
    simpa using h
  exact CategoryTheory.End.ext (inj _ _ (e.2 : p e = x) _
    ((Path.Homotopic.Quotient.cast_cast _ _ _ _ _).symm.trans hb))

/-- If `E` is simply connected and the fibre over `x` is finite and contains a point `e`, then
`π₁(X, x)` is finite. -/
theorem finite_fundamentalGroup [SimplyConnectedSpace E] (cov : IsCoveringMap p) {x : X}
    (e : p ⁻¹' {x}) [Finite (p ⁻¹' {x})] : Finite (FundamentalGroup X x) :=
  Finite.of_injective _ (cov.injective_monodromy_apply e)

/-- Surjective version: if `p` is surjective with finite fibre over `x` and `E` is simply connected,
then `π₁(X, x)` is finite. -/
theorem finite_fundamentalGroup_of_surjective [SimplyConnectedSpace E] (cov : IsCoveringMap p)
    (hs : Function.Surjective p) (x : X) [Finite (p ⁻¹' {x})] : Finite (FundamentalGroup X x) :=
  cov.finite_fundamentalGroup ⟨(hs x).choose, (hs x).choose_spec⟩

/-- A covering map with compact total space and `T₁` base has finite fibres. -/
theorem finite_fiber_of_compactSpace [CompactSpace E] [T1Space X] (cov : IsCoveringMap p) (x : X) :
    Finite (p ⁻¹' {x}) := by
  have hc : IsCompact (p ⁻¹' {x}) := (isClosed_singleton.preimage cov.continuous).isCompact
  have : DiscreteTopology (p ⁻¹' {x}) := (cov x).discreteTopology_fiber
  exact (hc.finite (isDiscrete_iff_discreteTopology.mpr this)).to_subtype

end IsCoveringMap
