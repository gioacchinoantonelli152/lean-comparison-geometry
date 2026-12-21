module

public import RicciGeometry.Cone.TangentCone
public import RicciGeometry.Cone.ConeLimitManifold
public import RicciGeometry.Measure.Prop65
public import RicciGeometry.GromovHausdorff.MeasuredConvergence

/-!
# Corollary 16.21: statement scaffolding

Lecture notes, Corollary 16.21 (p. 100), first part. This file contains no proof of substance; it
fixes the objects the statement uses:

* `IsTangentCone.of_isometryEquiv` — Definition 9.6 limits are invariant under isometries, so
  `IsTangentCone X x' (𝔼 n) 0` is equivalent to "some tangent cone at `x'` is isometric to `𝔼 n`"
  (`isTangentCone_euclidean_of_isometryEquiv`, `isTangentCone_euclidean_iff`);
* `hausdorffMeasureNotes_pointedComponent_apply` and `hausdorffMeasureNotes_pointedComponent_eq_comap`
  — the notes' `Hⁿ` of the metric space `PointedComponent n p` is the Riemannian volume
  `notesVolume n M` of `M` on the component;
* an instance: this measure is locally finite (no Ricci bound, no completeness);
* `isRiemannianVolume_notesVolume`-based bridge `notesVolume_eball_toReal_eq` for the noncollapsing
  hypothesis;
* `SingularSetNullInput` — the **theorem-shaped input** `Hⁿ(X ∖ R_n) = 0` for
  noncollapsed Ricci limits (the case `k = n − 1` of Theorem 16.3 together with noncollapsing of
  tangent cones). Results using it are *conditional*.

`PointedComponent n p` carries **no** `MeasurableSpace` instance (it is a `def`-synonym
`MetricOf (componentOpens (𝔼 n) p)`), so statements about measures on it take
`[MeasurableSpace (PointedComponent n p)] [BorelSpace (PointedComponent n p)]` as binders.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u v w

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local instance instLocallyConnectedSpaceEuclidean1621 (n : ℕ) : LocallyConnectedSpace (𝔼 n) :=
  inferInstance

/-! ### Tangent cones are invariant under isometries -/

/-- Pointed Gromov–Hausdorff convergence is invariant under an isometry of the limit. -/
theorem PointedGHConverges.of_isometryEquiv {A : ℕ → Type u} [∀ i, MetricSpace (A i)]
    [∀ i, ProperSpace (A i)] {a : ∀ i, A i} {Y : Type v} [MetricSpace Y] [ProperSpace Y] {y : Y}
    {Y' : Type v} [MetricSpace Y'] [ProperSpace Y'] (e : Y ≃ᵢ Y')
    (h : PointedGHConverges a y) : PointedGHConverges a (e y) := by
  obtain ⟨Z, _, hc, hs, Ψi, Ψ, hΨi, hΨ, hev⟩ := h
  refine ⟨Z, inferInstance, hc, hs, Ψi, Ψ ∘ e.symm, hΨi, hΨ.comp e.symm.isometry, fun ε hε R hR ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := hev ε hε R hR
  refine ⟨i₀, fun i hi ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hi₀ i hi
  have himg : ∀ r : ℝ, (Ψ ∘ e.symm) '' closedBall (e y) r = Ψ '' closedBall y r := fun r ↦ by
    rw [Set.image_comp, e.symm.image_closedBall, e.symm_apply_apply]
  refine ⟨by simpa using h1, ?_, ?_⟩
  · rw [himg]; exact h2
  · rw [himg]; exact h3

/-- A tangent cone `(Y, y)` of `X` at `x'` gives the tangent cone `(Y', e y)` for every isometry
`e : Y ≃ᵢ Y'` in the same universe (the realization space `Z` of Definition 9.6 lives in
`Type (max u v)`, so the universe of the cone is not changed). -/
theorem IsTangentCone.of_isometryEquiv {X : Type w} [MetricSpace X] [ProperSpace X] {x' : X}
    {Y : Type v} [MetricSpace Y] [ProperSpace Y] {y : Y} {Y' : Type v} [MetricSpace Y']
    [ProperSpace Y'] (e : Y ≃ᵢ Y') (h : IsTangentCone X x' Y y) : IsTangentCone X x' Y' (e y) := by
  obtain ⟨r, hr, hr0, φ, hφ, hconv⟩ := h
  exact ⟨r, hr, hr0, φ, hφ, hconv.of_isometryEquiv e⟩

/-- If some tangent cone `(Y, y)` of `X` at `x'` is isometric to `𝔼 n`, then `(𝔼 n, 0)` is a
tangent cone at `x'` (Euclidean space is homogeneous: the base point is moved to `0`). -/
theorem isTangentCone_euclidean_of_isometryEquiv {X : Type w} [MetricSpace X] [ProperSpace X]
    {x' : X} {n : ℕ} {Y : Type} [MetricSpace Y] [ProperSpace Y] {y : Y}
    (h : IsTangentCone X x' Y y) (e : Y ≃ᵢ 𝔼 n) : IsTangentCone X x' (𝔼 n) 0 := by
  have := h.of_isometryEquiv (e.trans (IsometryEquiv.addRight (-(e y))))
  simpa using this

/-- `IsTangentCone X x' (𝔼 n) 0` holds iff some tangent cone of `X` at `x'` is isometric to
`𝔼 n`. -/
theorem isTangentCone_euclidean_iff {X : Type w} [MetricSpace X] [ProperSpace X] {x' : X}
    {n : ℕ} : IsTangentCone X x' (𝔼 n) 0 ↔
      ∃ (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y) (y : Y),
        IsTangentCone X x' Y y ∧ Nonempty (Y ≃ᵢ 𝔼 n) :=
  ⟨fun h ↦ ⟨𝔼 n, inferInstance, inferInstance, 0, h, ⟨IsometryEquiv.refl _⟩⟩,
    fun ⟨_, _, _, _, h, ⟨e⟩⟩ ↦ isTangentCone_euclidean_of_isometryEquiv h e⟩

/-! ### The Riemannian volume and `Hⁿ` on the pointed component -/

section Component

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] in
/-- The inclusion of the pointed component is an isometry (for `edist`). -/
theorem isometry_pcVal (p : M) : Isometry (pcVal : PointedComponent n p → M) :=
  fun _ _ ↦ rfl

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
/-- The notes' `Hⁿ` of the metric space `PointedComponent n p` evaluated on `A` is the Riemannian
volume `notesVolume n M` of the image of `A` in `M` (no measurability needed: outer measures). -/
theorem hausdorffMeasureNotes_pointedComponent_apply (p : M)
    [MeasurableSpace (PointedComponent n p)] [BorelSpace (PointedComponent n p)]
    (A : Set (PointedComponent n p)) :
    (hausdorffMeasureNotes (n : ℝ) : Measure (PointedComponent n p)) A =
      notesVolume n M (pcVal '' A) := by
  rw [hausdorffMeasureNotes_apply_eq, notesVolume, hausdorffMeasureNotes_apply_eq,
    ← (isometry_pcVal p).hausdorffMeasure_image (Or.inl (Nat.cast_nonneg n))]

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
/-- **Identity.** `Hⁿ` of the component equals `notesVolume n M` pulled back along the
inclusion of the component. -/
theorem hausdorffMeasureNotes_pointedComponent_eq_comap (p : M)
    [MeasurableSpace (PointedComponent n p)] [BorelSpace (PointedComponent n p)] :
    (hausdorffMeasureNotes (n : ℝ) : Measure (PointedComponent n p)) =
      (notesVolume n M).comap pcVal := by
  have hemb : Topology.IsOpenEmbedding (pcVal : PointedComponent n p → M) := by
    refine ⟨(isometry_pcVal p).isEmbedding, ?_⟩
    have : range (pcVal : PointedComponent n p → M) = (componentOpens (𝔼 n) p : Set M) := by
      ext x
      refine ⟨fun ⟨q, hq⟩ ↦ hq ▸ (ofMetricOf q : componentOpens (𝔼 n) p).2, fun hx ↦ ?_⟩
      exact ⟨toMetricOf ⟨x, hx⟩, rfl⟩
    rw [this]
    exact (componentOpens (𝔼 n) p).isOpen
  ext1 A hA
  rw [hemb.measurableEmbedding.comap_apply, hausdorffMeasureNotes_pointedComponent_apply]

/-- `Hⁿ` of the pointed component is locally finite (no Ricci bound, no completeness): it is the
restriction of the locally finite Riemannian volume `notesVolume n M`
(`isLocallyFiniteMeasure_of_isRiemannianVolume`, `isRiemannianVolume_notesVolume`). -/
instance instIsLocallyFiniteMeasureHausdorffPointedComponent (p : M)
    [MeasurableSpace (PointedComponent n p)] [BorelSpace (PointedComponent n p)] :
    IsLocallyFiniteMeasure (hausdorffMeasureNotes (n : ℝ) : Measure (PointedComponent n p)) := by
  have hloc : IsLocallyFiniteMeasure (notesVolume n M) :=
    isLocallyFiniteMeasure_of_isRiemannianVolume isRiemannianVolume_notesVolume
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨V, hV, hVf⟩ := hloc.finiteAtNhds (pcVal z)
  refine ⟨pcVal ⁻¹' V, (isometry_pcVal p).continuous.continuousAt hV, ?_⟩
  rw [hausdorffMeasureNotes_pointedComponent_apply]
  exact lt_of_le_of_lt (measure_mono (image_preimage_subset _ _)) hVf

/-- **Bridge for the noncollapsing hypothesis.** `notesVolume n M` is a Riemannian volume, so
`hv` stated with `notesVolume` feeds `theorem_18_6`, `corollary_16_20` and Bishop–Gromov. -/
theorem notesVolume_isRiemannianVolume : IsRiemannianVolume n M (notesVolume n M) :=
  isRiemannianVolume_notesVolume

end Component

/-! ### The theorem-shaped input -/

/-- **`SingularSetNullInput`**: the `k = n − 1` consequence of Theorem 16.3
(p. 96) for noncollapsed limits. For complete Riemannian `n`-manifolds `M i` with `Ric ≥ −1`
whose unit balls around `p i` have volume `≥ v > 0` (`notesVolume`, printed `Vol_i = Hⁿ`) and whose
pointed components converge (Definition 9.6) to a proper space `X`, the set of points of `X`
without a tangent cone `ℝⁿ` (the complement of `R_n`, Definition 16.4, by Corollary 16.20) is
`Hⁿ`-null, `Hⁿ = hausdorffMeasureNotes n` (Definition 6.1). A true theorem (consequence of the
cited Theorem 16.3 and noncollapsing of tangent cones), proved as `singularSetNullInput`
(`Comparison/SingularSetNull.lean`). -/
def SingularSetNullInput : Prop :=
  ∀ (n : ℕ) (M : ℕ → Type u) [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
    [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
    [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n)
      (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
    [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)],
    (∀ i, RicciGE n (M i) (-1)) → ∀ p : ∀ i, M i,
    (∃ v > 0, ∀ i, v ≤ (notesVolume n (M i) (eball (p i) (ENNReal.ofReal 1))).toReal) →
    ∀ (X : Type w) [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] (x : X),
    PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x →
    (hausdorffMeasureNotes (n : ℝ) : Measure X) {x' : X | ¬ IsTangentCone X x' (𝔼 n) 0} = 0

end RicciGeometry
