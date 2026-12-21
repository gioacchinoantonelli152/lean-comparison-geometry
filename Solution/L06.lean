import RicciGeometry.Comparison.LaplacianComparisonDomain
import RicciGeometry.Comparison.LaplacianComparisonAll
import RicciGeometry.Comparison.LaplacianComparisonDist
import RicciGeometry.Comparison.LaplacianComparisonBarrier
import RicciGeometry.Comparison.Lemma77

set_option autoImplicit false

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Metric
open scoped Manifold ContDiff ENNReal Real
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 6.2 (Laplacian comparison): `RicciGeometry.laplacianComparison_domain`. -/
theorem _root_.Challenge.L06.laplacianComparison_domain
    {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
    [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1)) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]
    [CompleteSpace M] [ConnectedSpace M] (hm : 0 < m) {k : ℝ}
    (hRic : RicciGE (m + 1) M (m * k)) (p : M) :
    (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p ⊆
      {x | k ≤ 0 ∨ edist p x < ENNReal.ofReal (π / √k)} :=
  RicciGeometry.laplacianComparison_domain hm hRic p
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter Function Metric Matrix
open scoped Manifold ContDiff Topology ENNReal Real
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 6.2 (Laplacian comparison): `RicciGeometry.laplacianComparison_pointwise_all`. -/
theorem _root_.Challenge.L06.laplacianComparison_pointwise_all
    {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
    [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1)) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]
    [CompleteSpace M] [ConnectedSpace M] {k : ℝ}
    (hRic : RicciGE (m + 1) M (m * k)) (p : M) {x : M}
    (hx : x ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p)
    (hxp : x ≠ p) :
    ContMDiffAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ (distFn p) x ∧
      rlap (𝔼 (m + 1)) (distFn p) x ≤ m * cs k (distFn p x) / sn k (distFn p x) :=
  RicciGeometry.laplacianComparison_pointwise_all hRic p hx hxp
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 6.2 (Laplacian comparison): `RicciGeometry.laplacianComparison_distrib`. -/
theorem _root_.Challenge.L06.laplacianComparison_distrib
    {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
    [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1)) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (hm : 0 < m) {k : ℝ} (hRic : RicciGE (m + 1) M (m * k))
    {μ : Measure M} (hμ : IsRiemannianVolume (m + 1) M μ) (p : M) {φ : M → ℝ} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) (hφc : HasCompactSupport φ) (hφ0 : ∀ y, 0 ≤ φ y) :
    Integrable (fun y ↦ cs k (distFn p y) / sn k (distFn p y) * φ y) μ ∧
      -∫ y, ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) y, rgrad (E := 𝔼 (m + 1)) φ y⟫ ∂μ ≤
        m * ∫ y, cs k (distFn p y) / sn k (distFn p y) * φ y ∂μ :=
  RicciGeometry.laplacianComparison_distrib hm hRic hμ p hφ hφc hφ0
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter Function Metric Matrix
open scoped Manifold ContDiff Topology ENNReal Real
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 6.2 (Laplacian comparison): `RicciGeometry.laplacianComparison_barrier`. -/
theorem _root_.Challenge.L06.laplacianComparison_barrier
    {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
    [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1)) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]
    [CompleteSpace M] [ConnectedSpace M] (hm : 0 < m) {k : ℝ}
    (hRic : RicciGE (m + 1) M (m * k)) (p x : M) (hxp : x ≠ p)
    (hxT : k ≤ 0 ∨ distFn p x < π / √k) {η : ℝ} (hη : 0 < η) :
    ∃ h : M → ℝ, CMDiffAt 2 h x ∧ (∀ᶠ y in 𝓝 x, distFn p y ≤ h y) ∧ h x = distFn p x ∧
      rlap (𝔼 (m + 1)) h x ≤ m * cs k (distFn p x) / sn k (distFn p x) + η :=
  RicciGeometry.laplacianComparison_barrier hm hRic p x hxp hxT hη
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter Function Metric Matrix
open scoped Manifold ContDiff Topology ENNReal Real
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 6.2 (Laplacian comparison): `RicciGeometry.laplacianComparison_viscosity_all`. -/
theorem _root_.Challenge.L06.laplacianComparison_viscosity_all
    {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
    [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1)) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]
    [CompleteSpace M] [ConnectedSpace M] {k : ℝ}
    (hRic : RicciGE (m + 1) M (m * k)) (p x : M) (hxp : x ≠ p)
    (hxT : k ≤ 0 ∨ distFn p x < π / √k) {h : M → ℝ} (hh : CMDiffAt 2 h x)
    (hle : ∀ᶠ y in 𝓝 x, h y ≤ distFn p y) (heq : h x = distFn p x) :
    rlap (𝔼 (m + 1)) h x ≤ m * cs k (distFn p x) / sn k (distFn p x) :=
  RicciGeometry.laplacianComparison_viscosity_all hRic p x hxp hxT hh hle heq
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter Function Metric Matrix
open scoped Manifold ContDiff Topology ENNReal Real RealInnerProductSpace
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 6.3 (Preliminaries for the Laplacian comparison): `RicciGeometry.lemma77A`. -/
theorem _root_.Challenge.L06.lemma77A
    {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
    [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1)) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]
    [CompleteSpace M] [ConnectedSpace M] (p : M) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > (0 : ℝ), ∀ x : M, edist p x < ENNReal.ofReal ρ → x ≠ p →
      x ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p ∧
      ContMDiffAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ (distFn p) x ∧
      (∀ a b : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x,
        |⟪rhess (𝔼 (m + 1)) (distFn p) x a, b⟫ - (distFn p x)⁻¹ *
            (⟪a, b⟫ - ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) x, a⟫ *
              ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) x, b⟫)| ≤ ε * (‖a‖ * ‖b‖)) ∧
      |rlap (𝔼 (m + 1)) (distFn p) x - m / distFn p x| ≤ ε :=
  RicciGeometry.lemma77A p hε
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter Function Metric Matrix
open scoped Manifold ContDiff Topology ENNReal Real RealInnerProductSpace
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 6.3 (Preliminaries for the Laplacian comparison): `RicciGeometry.lemma77B`. -/
theorem _root_.Challenge.L06.lemma77B
    {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
    [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1)) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]
    [CompleteSpace M] [ConnectedSpace M] (hm : 0 < m) {k : ℝ}
    (hRic : RicciGE (m + 1) M (m * k)) (p : M) {θ : 𝔼 (m + 1)}
    (hθ : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ = 1) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hv : (t₀ • θ : 𝔼 (m + 1)) ∈ segInt (𝔼 (m + 1)) p) :
    ∃ d : ℝ, HasDerivAt (fun t : ℝ ↦ rlap (𝔼 (m + 1)) (distFn p)
        (expMap (E := 𝔼 (m + 1)) p (t • θ : 𝔼 (m + 1)))) d t₀ ∧
      d + (rlap (𝔼 (m + 1)) (distFn p) (expMap (E := 𝔼 (m + 1)) p (t₀ • θ : 𝔼 (m + 1)))) ^ 2 / m
        + m * k ≤ 0 :=
  RicciGeometry.lemma77B hm hRic p hθ ht₀ hv
end RicciGeometry
end

