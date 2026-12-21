module

public import RicciGeometry.Comparison.SingularSetNullCone
public import RicciGeometry.Comparison.SingularSetNullMeasure
public import RicciGeometry.Comparison.Corollary1621Statement
public import RicciGeometry.Comparison.SingularSetLowDim

/-!
# `SingularSetNullInput` holds

* `measure_setOf_not_isTangentCone_euclidean` — for `1 ≤ n`, every vague limit
  `ν = μ.comap Ψ` of the component volumes is carried by the points with tangent cone
  `(𝔼 n, 0)`: `ν`-a.e. point is good and good points have a Euclidean tangent cone.
* `singularSetNullInput` — the theorem-shaped input `SingularSetNullInput` of
  `Corollary1621Statement.lean`, proved as stated: `n = 0` (the limit is a point,
  so the set is empty); `1 ≤ n`: a vague limit `μ` of the pushed-forward volumes from the
  realization of Definition 9.6 (`exists_limitMeasure`), the Bishop–Gromov package of
  `ν = μ.comap Ψ` (`isBGMeasure_limit`), `measure_setOf_not_isTangentCone_euclidean`, and the
  transfer to `Hⁿ` (`hausdorffMeasureNotes_eq_zero_of_isBGMeasure`).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter TopologicalSpace
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u v w

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Main

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  {p : ∀ i, M i} [∀ i, MeasurableSpace (PointedComponent n (p i))]
  [∀ i, BorelSpace (PointedComponent n (p i))]
  {X : Type v} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] {x : X}
  {Z : Type w} [MetricSpace Z] [CompleteSpace Z] [SeparableSpace Z] [MeasurableSpace Z]
  [BorelSpace Z] {Ψi : ∀ i, PointedComponent n (p i) → Z} {Ψ : X → Z}

/-- **J2.** For `1 ≤ n`, the vague limit `ν = μ.comap Ψ` of the component volumes gives measure
zero to the points without tangent cone `(𝔼 n, 0)`. Hypotheses: those of
`IsGoodPoint.exists_cone_at` and `IsGeodesicSpace X`. -/
theorem measure_setOf_not_isTangentCone_euclidean (hn : 1 ≤ n)
    (hRic : ∀ i, RicciGE n (M i) (-1))
    {v : ℝ} (hv0 : 0 < v)
    (hv : ∀ i, v ≤ (notesVolume n (M i) (eball (p i) (ENNReal.ofReal 1))).toReal)
    (hΨi : ∀ i, Isometry (Ψi i)) (hΨ : Isometry Ψ)
    (hclause : ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
        dist (Ψi i (PointedComponent.base n (p i))) (Ψ x) ≤ ε ∧
        Ψi i '' closedBall (PointedComponent.base n (p i)) R ⊆
          cthickening ε (Ψ '' closedBall x (R + ε)) ∧
        Ψ '' closedBall x R ⊆
          cthickening ε (Ψi i '' closedBall (PointedComponent.base n (p i)) (R + ε)))
    {ms : ℕ → ℕ} (hms : StrictMono ms) {μ : Measure Z} [IsLocallyFiniteMeasure μ]
    (hconc : μ (range Ψ)ᶜ = 0)
    (hL : IsPushforwardLimit (fun i ↦ (hausdorffMeasureNotes (n : ℝ) :
      Measure (PointedComponent n (p i)))) Ψi ms μ)
    (hX : IsGeodesicSpace X) :
    (μ.comap Ψ) {x' : X | ¬ IsTangentCone X x' (𝔼 n) 0} = 0 := by
  obtain ⟨-, hBG, -⟩ := isBGMeasure_limit hn hRic hv0 hv hΨi hΨ hclause hms hconc hL
  refine measure_mono_null (fun x' hx' ↦ ?_) (measure_setOf_not_isGoodPoint hBG hn)
  exact fun hg ↦ hx' (IsGoodPoint.isTangentCone_euclidean_of_one_le hn hRic hv0 hv hΨi hΨ hclause
    hms hconc hL hX hg)

end Main

/-- **`SingularSetNullInput` holds.** For complete Riemannian `n`-manifolds with
`Ric ≥ −1` and `Vol(B₁(p i)) ≥ v > 0` whose pointed components converge (Definition 9.6) to a proper
`X`, the points of `X` without tangent cone `(𝔼 n, 0)` form an `Hⁿ`-null set. -/
theorem singularSetNullInput : SingularSetNullInput.{u, w} := by
  intro n M _ _ _ _ _ _ _ _ _ hRic p hv X _ _ _ _ x hconv
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have := subsingleton_of_pointedGHConverges_dim_zero rfl p hconv
    have he : {x' : X | ¬ IsTangentCone X x' (𝔼 0) 0} = ∅ :=
      eq_empty_of_forall_notMem fun x' hx' ↦ hx' (isTangentCone_zero_of_subsingleton x')
    rw [he, measure_empty]
  have hn1 : 1 ≤ n := hn
  obtain ⟨v, hv0, hv⟩ := hv
  let _ : ∀ i, MeasurableSpace (PointedComponent n (p i)) := fun _ ↦ borel _
  have : ∀ i, BorelSpace (PointedComponent n (p i)) := fun _ ↦ ⟨rfl⟩
  have hX : IsGeodesicSpace X := isGeodesicSpace_of_pointedGHCloseConverges
    (fun i ↦ isGeodesicSpace_pointedComponent (p i)) hconv.pointedGHCloseConverges
  obtain ⟨Z, _, hc, hs, Ψi, Ψ, hΨi, hΨ, hclause⟩ := id hconv
  let _ : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  obtain ⟨ms, hms, μ, hμ, hconc, hL⟩ := exists_limitMeasure hn1 hRic hΨi hΨ hclause
  obtain ⟨-, hBG, -⟩ := isBGMeasure_limit hn1 hRic hv0 hv hΨi hΨ hclause hms hconc hL
  exact hausdorffMeasureNotes_eq_zero_of_isBGMeasure hn1 hBG
    (measure_setOf_not_isTangentCone_euclidean hn1 hRic hv0 hv hΨi hΨ hclause hms hconc hL hX)

end RicciGeometry
