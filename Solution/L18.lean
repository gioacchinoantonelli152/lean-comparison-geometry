import RicciGeometry.Cone.AlmostCone
import RicciGeometry.Cone.TangentCone
import RicciGeometry.Cone.Prop188
import RicciGeometry.Cone.AnnulusSupPointwise
import RicciGeometry.Cone.Lemma1810
import RicciGeometry.Cone.Lemma1811

/-!
# Solution, Lecture 18: Almost volume implies almost metric cone

The theorems of `Challenge/L18.lean`, stated identically and proved from the library.
-/

set_option autoImplicit false

namespace RicciGeometry

section AlmostCone

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u

open IntermediateCurvature OpenSubset MetricCone

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Catalogue entry 18.1 (Almost volume cone implies almost metric cone). -/
theorem _root_.Challenge.L18.almost_metric_cone (n : ℕ) {ε ν : ℝ} (hε : 0 < ε) (hν : 0 < ν) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-(((n : ℝ) - 1) * δ)) →
        ∀ p : M, ν ≤ (μ (eball p (ENNReal.ofReal 1))).toReal →
        (μ (eball p (ENNReal.ofReal δ))).toReal / volModel n (-δ) δ -
          (μ (eball p (ENNReal.ofReal 16))).toReal / volModel n (-δ) 16 < δ →
        ∃ (Z : Type u) (_ : MetricSpace Z),
          pghEDist (EBall p 1) (EBall (tip : MetricCone Z) 1) (EBall.center p one_pos)
            (EBall.center _ one_pos) ≤ ENNReal.ofReal ε :=
  RicciGeometry.almost_metric_cone n hε hν

/-- Catalogue entry 18.4 (Almost volume cone implies almost metric cone, with a cross-section of
diameter at most `π`). -/
theorem _root_.Challenge.L18.almost_metric_cone_diam (n : ℕ) {ε ν : ℝ} (hε : 0 < ε) (hν : 0 < ν) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-(((n : ℝ) - 1) * δ)) →
        ∀ p : M, ν ≤ (μ (eball p (ENNReal.ofReal 1))).toReal →
        (μ (eball p (ENNReal.ofReal 8))).toReal / volModel n (-δ) 8 -
          (μ (eball p (ENNReal.ofReal 16))).toReal / volModel n (-δ) 16 < δ →
        ∃ (Z : Type u) (_ : MetricSpace Z), Metric.ediam (univ : Set Z) ≤ ENNReal.ofReal π ∧
          pghEDist (EBall p 1) (EBall (tip : MetricCone Z) 1) (EBall.center p one_pos)
            (EBall.center _ one_pos) ≤ ENNReal.ofReal ε :=
  RicciGeometry.almost_metric_cone_diam n hε hν

end AlmostCone

section TangentCones

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u v w

open IntermediateCurvature MetricCone

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]

/-- Catalogue entry 18.3 (Tangent cones of noncollapsed Ricci limits are metric cones). -/
theorem _root_.Challenge.L18.theorem_18_6 (μ : ∀ i, Measure (M i))
    (hμ : ∀ i, IsRiemannianVolume n (M i) (μ i))
    (hRic : ∀ i, RicciGE n (M i) (-1)) (p : ∀ i, M i)
    (hv : ∃ v > 0, ∀ i, v ≤ (μ i (eball (p i) (ENNReal.ofReal 1))).toReal)
    {X : Type w} [MetricSpace X] [ProperSpace X] {x : X}
    (hconv : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x) :
    ∀ x' : X, ∀ r : ℕ → ℝ, (∀ j, 0 < r j) → Tendsto r atTop (𝓝 0) →
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (Y : Type v) [MetricSpace Y] [ProperSpace Y] (y : Y),
        PointedGHConverges (fun j ↦ toRescaled (r (φ j)) x') y →
        ∃ (Z : Type v) (_ : MetricSpace Z), Metric.ediam (univ : Set Z) ≤ ENNReal.ofReal π ∧
          Nonempty (Y ≃ᵢ MetricCone Z) :=
  RicciGeometry.theorem_18_6 μ hμ hRic p hv hconv

end TangentCones

section ConicalFunctions

open Set Metric MeasureTheory Manifold Bundle Filter Function TopologicalSpace
open scoped ENNReal NNReal Manifold ContDiff Real Topology RealInnerProductSpace

universe u

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Catalogue entry 18.6 (Existence of conical functions). -/
theorem _root_.Challenge.L18.prop_18_8 (n : ℕ) {ν ε τ : ℝ} (hν : 0 < ν) (hε : 0 < ε)
    (hε2 : ε < 1 / 2)
    (hτ : 0 < τ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-(((n : ℝ) - 1) * δ)) →
        ∀ p : M,
        (μ (eball p (ENNReal.ofReal δ))).toReal / volModel n (-δ) δ -
          (μ (eball p (ENNReal.ofReal 16))).toReal / volModel n (-δ) 16 < δ →
        ν ≤ (μ (eball p (ENNReal.ofReal 1))).toReal →
        ∃ (h : M → ℝ) (U : Set M), IsOpen U ∧ annulus p ε 1 ⊆ U ∧
          ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h U ∧ IsConicalFunction n μ p ε τ h :=
  RicciGeometry.prop_18_8 n hν hε hε2 hτ

/-- Catalogue entry 18.8 (Almost cosine law at the vertex). -/
theorem _root_.Challenge.L18.lemma_18_10 (n : ℕ) {ν ε τ : ℝ} (hν : 0 < ν) (hε : 0 < ε)
    (hτ : 0 < τ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-(((n : ℝ) - 1) * δ)) →
        ∀ p : M,
        (μ (eball p (ENNReal.ofReal δ))).toReal / volModel n (-δ) δ -
          (μ (eball p (ENNReal.ofReal 16))).toReal / volModel n (-δ) 16 < δ →
        ν ≤ (μ (eball p (ENNReal.ofReal 1))).toReal →
        ∀ x ∈ annulus p ε 1, ∀ z₁ ∈ annulus p ε 1, ∀ z₂ ∈ annulus p ε 1,
          |(edist p z₂).toReal - ((edist p z₁).toReal + (edist z₁ z₂).toReal)| < δ →
          |((edist x z₁).toReal ^ 2 - (edist x p).toReal ^ 2 - (edist z₁ p).toReal ^ 2) /
              (2 * (edist z₁ p).toReal * (edist x p).toReal) -
            ((edist x z₂).toReal ^ 2 - (edist x p).toReal ^ 2 - (edist z₂ p).toReal ^ 2) /
              (2 * (edist z₂ p).toReal * (edist x p).toReal)| ≤ τ :=
  RicciGeometry.lemma_18_10 n hν hε hτ

end ConicalFunctions

section AnnulusSup

open Set Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff Real

universe u

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Catalogue entry 18.7 (Sup bound on the annulus from an integral bound). -/
theorem _root_.Challenge.L18.lemma_18_9_pointwise (n : ℕ) {ν ε τ : ℝ} (hν : 0 < ν) (hε : 0 < ε)
    (hε2 : ε < 1 / 2)
    (hτ : 0 < τ) :
    ∃ τ' : ℝ, 0 < τ' ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-(((n : ℝ) - 1) * δ)) →
        ∀ p : M, ν ≤ (μ (eball p (ENNReal.ofReal 1))).toReal →
        (μ (eball p (ENNReal.ofReal δ))).toReal / volModel n (-δ) δ -
          (μ (eball p (ENNReal.ofReal 16))).toReal / volModel n (-δ) 16 < δ →
        ∀ f : M → ℝ, (∀ (y : M) (r : ℝ),
            eball y (ENNReal.ofReal r) ⊆ annulus p (3 * ε / 4) (3 / 2) →
            ∀ z ∈ eball y (ENNReal.ofReal r), |f z - f y| ≤ (edist y z).toReal) →
          ∫⁻ x in annulus p (3 * ε / 4) (3 / 2), ENNReal.ofReal |f x| ∂μ ≤ ENNReal.ofReal τ' →
          ∀ x ∈ annulus p ε 1, |f x| ≤ τ :=
  RicciGeometry.lemma_18_9_pointwise n hν hε hε2 hτ

end AnnulusSup

section Lemma1811

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal Manifold ContDiff Real

universe u

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Catalogue entry 18.9 (Points of the annulus lie near a minimizing geodesic from the vertex). -/
theorem _root_.Challenge.L18.lemma_18_11 (n : ℕ) {ν ε τ : ℝ} (hν : 0 < ν) (hε : 0 < ε)
    (hτ : 0 < τ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-(((n : ℝ) - 1) * δ)) →
        ∀ p : M,
        (μ (eball p (ENNReal.ofReal δ))).toReal / volModel n (-δ) δ -
          (μ (eball p (ENNReal.ofReal 16))).toReal / volModel n (-δ) 16 < δ →
        ν ≤ (μ (eball p (ENNReal.ofReal 1))).toReal →
        ∀ x ∈ annulus p ε 1, ∃ γ : ℝ → M, γ 0 = p ∧
          (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
            edist (γ s) (γ t) = ENNReal.ofReal |s - t|) ∧
          ∃ s ∈ Icc (0 : ℝ) 1, edist x (γ s) ≤ ENNReal.ofReal τ :=
  RicciGeometry.lemma_18_11 n hν hε hτ

end Lemma1811

end RicciGeometry
