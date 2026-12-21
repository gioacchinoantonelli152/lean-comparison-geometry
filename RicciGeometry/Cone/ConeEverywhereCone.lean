module

public import RicciGeometry.Cone.ConeEverywhere

/-!
# Tangent cones at good points are metric cones

`IsGoodPoint.exists_cone_at`: under the hypotheses of `IsGoodPoint.isConeLimitData_rescaled`, a
tangent cone `(C, o)` at a good point `x'` of the limit measure is, for every base point `z ∈ C`, a metric
cone `C(Z)` with `diam Z ≤ π`, by an isometry sending `z` to the tip.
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

/-- **E2.** A tangent cone at a good point of the limit measure is a metric cone with vertex at
any prescribed point. -/
theorem IsGoodPoint.exists_cone_at (hn : 1 ≤ n)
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
    {x' : X} (hx' : IsGoodPoint n (μ.comap Ψ) x')
    {C : Type v} [MetricSpace C] [ProperSpace C] {o : C} (hC : IsGeodesicSpace C)
    (hT : IsTangentCone X x' C o) (z : C) :
    ∃ (Zz : Type v) (_ : MetricSpace Zz), Metric.ediam (univ : Set Zz) ≤ ENNReal.ofReal π ∧
      ∃ e : C ≃ᵢ MetricCone Zz, e z = MetricCone.tip :=
  (isConeData_of_rescaled hC fun _ hR ↦ hx'.isConeLimitData_rescaled hn hRic hv0 hv hΨi hΨ
    hclause hms hconc hL hC hT z hR).exists_isometryEquiv_cone

end Main

end RicciGeometry
