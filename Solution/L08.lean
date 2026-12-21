import RicciGeometry.Comparison.HessianComparisonUpper
import RicciGeometry.Comparison.HessianComparison
import RicciGeometry.Comparison.Theorem91Rigidity
import RicciGeometry.Comparison.Doubling
import RicciGeometry.Comparison.ComponentReduction
import RicciGeometry.GromovHausdorff.GromovPrecompact
import RicciGeometry.GromovHausdorff.Precompactness

set_option autoImplicit false

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal Real RealInnerProductSpace
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 8.1 (Hessian comparison): `RicciGeometry.hessianComparison_le`. -/
theorem _root_.Challenge.L08.hessianComparison_le
    {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
    [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1)) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]
    [CompleteSpace M] [ConnectedSpace M] {k : ℝ} (p : M)
    (hsect : ∀ x ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p,
      x ≠ p → ∀ X : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x,
        ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) x, X⟫ = 0 → ‖X‖ = 1 →
          k ≤ sect x (rgrad (E := 𝔼 (m + 1)) (distFn p) x) X)
    {x : M} (hx : x ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p)
    (hxp : x ≠ p) (hxk : k ≤ 0 ∨ edist p x < ENNReal.ofReal (π / √k)) :
    ContMDiffAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ (distFn p) x ∧
      ∀ v : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x,
        ⟪rhess (𝔼 (m + 1)) (distFn p) x v, v⟫ ≤
          cs k (distFn p x) / sn k (distFn p x) *
            (‖v‖ ^ 2 - ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) x, v⟫ ^ 2) :=
  RicciGeometry.hessianComparison_le p hsect hx hxp hxk
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal Real RealInnerProductSpace
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 8.1 (Hessian comparison): `RicciGeometry.hessianComparison_ge`. -/
theorem _root_.Challenge.L08.hessianComparison_ge
    {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
    [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1)) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]
    [CompleteSpace M] [ConnectedSpace M] {k : ℝ} (p : M)
    (hsect : ∀ x ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p,
      x ≠ p → ∀ X : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x,
        ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) x, X⟫ = 0 → ‖X‖ = 1 →
          sect x (rgrad (E := 𝔼 (m + 1)) (distFn p) x) X ≤ k)
    {x : M} (hx : x ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p)
    (hxp : x ≠ p) (hxk : k ≤ 0 ∨ edist p x < ENNReal.ofReal (π / √k)) :
    ContMDiffAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ (distFn p) x ∧
      ∀ v : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x,
        cs k (distFn p x) / sn k (distFn p x) *
            (‖v‖ ^ 2 - ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) x, v⟫ ^ 2) ≤
          ⟪rhess (𝔼 (m + 1)) (distFn p) x v, v⟫ :=
  RicciGeometry.hessianComparison_ge p hsect hx hxp hxk
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal Real RealInnerProductSpace
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 8.1 (Hessian comparison): `RicciGeometry.hessian_rigidity_of_sect_ge`. -/
theorem _root_.Challenge.L08.hessian_rigidity_of_sect_ge
    {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
    [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1)) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]
    [CompleteSpace M] [ConnectedSpace M] {k R : ℝ} (p : M)
    (_hsect : ∀ x ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p,
      x ≠ p → ∀ X : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x,
        ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) x, X⟫ = 0 → ‖X‖ = 1 →
          k ≤ sect x (rgrad (E := 𝔼 (m + 1)) (distFn p) x) X)
    (hB : ∀ x : M, edist p x < ENNReal.ofReal R → x ≠ p →
      x ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p ∧
        (k ≤ 0 ∨ edist p x < ENNReal.ofReal (π / √k)))
    (hEq : ∀ x : M, edist p x < ENNReal.ofReal R → x ≠ p →
      ∀ v : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x,
        cs k (distFn p x) / sn k (distFn p x) *
            (‖v‖ ^ 2 - ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) x, v⟫ ^ 2) =
          ⟪rhess (𝔼 (m + 1)) (distFn p) x v, v⟫)
    {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))} (hL : IsOrthonormalCoord p L) :
    IsModelBall k R p L :=
  RicciGeometry.hessian_rigidity_of_sect_ge p _hsect hB hEq hL
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal Real RealInnerProductSpace
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 8.1 (Hessian comparison): `RicciGeometry.hessian_rigidity_of_sect_le`. -/
theorem _root_.Challenge.L08.hessian_rigidity_of_sect_le
    {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
    [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1)) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]
    [CompleteSpace M] [ConnectedSpace M] {k R : ℝ} (p : M)
    (_hsect : ∀ x ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p,
      x ≠ p → ∀ X : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x,
        ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) x, X⟫ = 0 → ‖X‖ = 1 →
          sect x (rgrad (E := 𝔼 (m + 1)) (distFn p) x) X ≤ k)
    (hB : ∀ x : M, edist p x < ENNReal.ofReal R → x ≠ p →
      x ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p ∧
        (k ≤ 0 ∨ edist p x < ENNReal.ofReal (π / √k)))
    (hEq : ∀ x : M, edist p x < ENNReal.ofReal R → x ≠ p →
      ∀ v : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x,
        cs k (distFn p x) / sn k (distFn p x) *
            (‖v‖ ^ 2 - ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) x, v⟫ ^ 2) =
          ⟪rhess (𝔼 (m + 1)) (distFn p) x v, v⟫)
    {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))} (hL : IsOrthonormalCoord p L) :
    IsModelBall k R p L :=
  RicciGeometry.hessian_rigidity_of_sect_le p _hsect hB hEq hL
end RicciGeometry
end

section
namespace RicciGeometry
open Set Metric MeasureTheory
open scoped ENNReal
/-- Catalogue entry 8.3 (Doubling measures give doubling spaces): `RicciGeometry.IsDoubling.isMetricallyDoubling`. -/
theorem _root_.Challenge.L08.IsDoubling.isMetricallyDoubling
    {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {m : Measure X} (hD : IsDoubling m)
    (hm : ∀ x : X, ∀ r : ℝ, 0 < r →
      0 < m (eball x (ENNReal.ofReal r)) ∧ m (eball x (ENNReal.ofReal r)) < ∞) :
    IsMetricallyDoubling X :=
  RicciGeometry.IsDoubling.isMetricallyDoubling hD hm
end RicciGeometry
end

section
namespace RicciGeometry
open Set Metric MeasureTheory
open scoped ENNReal
/-- Catalogue entry 8.3 (Doubling measures give doubling spaces): `RicciGeometry.IsLocallyDoubling.isLocallyMetricallyDoubling`. -/
theorem _root_.Challenge.L08.IsLocallyDoubling.isLocallyMetricallyDoubling
    {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {m : Measure X} (hD : IsLocallyDoubling m)
    (hm : ∀ x : X, ∀ r : ℝ, 0 < r →
      0 < m (eball x (ENNReal.ofReal r)) ∧ m (eball x (ENNReal.ofReal r)) < ∞) :
    IsLocallyMetricallyDoubling X :=
  RicciGeometry.IsLocallyDoubling.isLocallyMetricallyDoubling hD hm
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Set Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff Real
open IntermediateCurvature OpenSubset
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
-- NOTE (source context, not replicated): local instance instLocallyConnectedSpaceEuclidean (n : ℕ) : LocallyConnectedSpace (𝔼 n) :=
/-- Catalogue entry 8.4 (Uniform doubling under a Ricci lower bound): `RicciGeometry.exists_measure_eball_two_mul_le`. -/
theorem _root_.Challenge.L08.exists_measure_eball_two_mul_le
    (n : ℕ) (hn : 1 ≤ n) (k : ℝ) (hk : k ≤ 0)
    (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
      [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
      IsRiemannianVolume n M μ → RicciGE n M (((n : ℝ) - 1) * k) →
      ∀ p : M, ∀ r : ℝ, 0 < r → r < R →
        μ (eball p (ENNReal.ofReal (2 * r))) ≤
          ENNReal.ofReal C * μ (eball p (ENNReal.ofReal r)) :=
  RicciGeometry.exists_measure_eball_two_mul_le n hn k hk R hR
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Set Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff Real
open IntermediateCurvature OpenSubset
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
-- NOTE (source context, not replicated): local instance instLocallyConnectedSpaceEuclidean (n : ℕ) : LocallyConnectedSpace (𝔼 n) :=
/-- Catalogue entry 8.4 (Uniform doubling under a Ricci lower bound): `RicciGeometry.exists_finset_cover`. -/
theorem _root_.Challenge.L08.exists_finset_cover
    (n : ℕ) (hn : 1 ≤ n) (k : ℝ) (hk : k ≤ 0)
    (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M],
      RicciGE n M (((n : ℝ) - 1) * k) →
      ∀ x : M, ∀ r : ℝ, 0 < r → r < R → ∃ s : Finset M, (s.card : ℝ) ≤ C ∧
        eball x (ENNReal.ofReal r) ⊆ ⋃ y ∈ s, eball y (ENNReal.ofReal (r / 2)) :=
  RicciGeometry.exists_finset_cover n hn k hk R hR
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Set Metric Filter
open scoped Topology
open IntermediateCurvature IntermediateCurvature.Gromov
/-- Catalogue entry 8.6 (Gromov precompactness): `RicciGeometry.exists_subseq_pointedGHConverges_of_cov_le`. -/
theorem _root_.Challenge.L08.exists_subseq_pointedGHConverges_of_cov_le
    {X : ℕ → Type u}
    [∀ i, MetricSpace (X i)] [∀ i, ProperSpace (X i)] (x : ∀ i, X i) (α : ℝ → ℝ)
    (N : ℝ → ℝ → ℝ) (hα : ∀ R, 0 < R → 0 < α R)
    (hcov : ∀ i, ∀ R, 0 < R → ∀ ε, 0 < ε → ε < α R → ∃ s : Finset (X i),
      (s.card : ℝ) ≤ N R ε ∧ closedBall (x i) R ⊆ ⋃ w ∈ s, closedBall w ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Y : Type u) (_ : MetricSpace Y) (_ : ProperSpace Y) (y : Y),
      PointedGHConverges (fun j ↦ x (φ j)) y :=
  RicciGeometry.exists_subseq_pointedGHConverges_of_cov_le x α N hα hcov
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Set Metric Manifold Bundle Filter
open scoped ENNReal Manifold ContDiff
open IntermediateCurvature OpenSubset
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
-- NOTE (source context, not replicated): local instance instLocallyConnectedSpaceEuclidean' (n : ℕ) : LocallyConnectedSpace (𝔼 n) :=
/-- Catalogue entry 8.7 (Precompactness of manifolds with a Ricci lower bound): `RicciGeometry.exists_subseq_pointedGHConverges_of_ricciGE`. -/
theorem _root_.Challenge.L08.exists_subseq_pointedGHConverges_of_ricciGE
    {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
    [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
    [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
    (hn : 1 ≤ n) (k : ℝ)
    (hRic : ∀ i, RicciGE n (M i) (((n : ℝ) - 1) * k)) (p : ∀ i, M i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Y : Type u) (_ : MetricSpace Y) (_ : ProperSpace Y) (y : Y),
      PointedGHConverges (fun j ↦ PointedComponent.base n (p (φ j))) y :=
  RicciGeometry.exists_subseq_pointedGHConverges_of_ricciGE hn k hRic p
end RicciGeometry
end

