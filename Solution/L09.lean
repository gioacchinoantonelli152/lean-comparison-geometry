import RicciGeometry.Comparison.Theorem101
import RicciGeometry.Comparison.CalabiYau
import RicciGeometry.Comparison.AbreschGromollVolumeOne
import RicciGeometry.Analysis.ChengYauReadingA
import RicciGeometry.Manifold.LocalHopfRinowComplete

set_option autoImplicit false

section
namespace RicciGeometry
universe u
open Set Filter Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff Real Topology
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 9.1 (Volume growth under nonnegative Ricci curvature): `RicciGeometry.measure_eball_le_unitBallVolume_mul_pow_of_ricciGE_zero`. -/
theorem _root_.Challenge.L09.measure_eball_le_unitBallVolume_mul_pow_of_ricciGE_zero
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
    [CompleteSpace M]
    (hn : 1 ≤ n) (hRic : RicciGE n M 0) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    (p : M) {r : ℝ} (hr : 0 < r) :
    μ (eball p (ENNReal.ofReal r)) ≤ ENNReal.ofReal (unitBallVolume n * r ^ n) :=
  RicciGeometry.measure_eball_le_unitBallVolume_mul_pow_of_ricciGE_zero hn hRic hμ p hr
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Set Filter Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff Real Topology
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 9.1 (Volume growth under nonnegative Ricci curvature): `RicciGeometry.exists_pos_mul_le_measure_eball_of_ricciGE_zero`. -/
theorem _root_.Challenge.L09.exists_pos_mul_le_measure_eball_of_ricciGE_zero
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M]
    [ConnectedSpace M]
    (hn : 1 ≤ n) (hRic : RicciGE n M 0)
    (hnc : ¬ CompactSpace M) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → ENNReal.ofReal (C * r) ≤ μ (eball p (ENNReal.ofReal r)) :=
  RicciGeometry.exists_pos_mul_le_measure_eball_of_ricciGE_zero hn hRic hnc hμ p
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Set Filter Metric MeasureTheory Manifold Bundle
open scoped ENNReal NNReal Manifold ContDiff Real Topology RealInnerProductSpace
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 9.1 (Volume growth under nonnegative Ricci curvature): `RicciGeometry.measure_eball_ge_half_ratio_sub_one_of_ricciGE_zero_of_one_le`. -/
theorem _root_.Challenge.L09.measure_eball_ge_half_ratio_sub_one_of_ricciGE_zero_of_one_le
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M]
    [ConnectedSpace M]
    (hn : 1 ≤ n)
    (hRic : RicciGE n M 0) (hnc : ¬ CompactSpace M) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) :
    ENNReal.ofReal (1 / 2 * (R / r - 1)) * μ (eball p (ENNReal.ofReal r)) ≤
      μ (eball p (ENNReal.ofReal R)) :=
  RicciGeometry.measure_eball_ge_half_ratio_sub_one_of_ricciGE_zero_of_one_le hn hRic hnc hμ p hr hrR
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 9.2 (Cheng–Yau gradient estimate): `RicciGeometry.chengYau_sharp_of_isComplete`. -/
theorem _root_.Challenge.L09.chengYau_sharp_of_isComplete
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    (hn : 1 ≤ n) {p : M} {R : ℝ} (hR : 0 < R)
    (hcpl : IsComplete (closedEBall p (ENNReal.ofReal (2 * R))))
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) 0) {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball p (ENNReal.ofReal (2 * R))))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = 0) :
    ∀ y ∈ eball p (ENNReal.ofReal R),
      ‖rgrad (E := 𝔼 n) (fun z ↦ Real.log (u z)) y‖ ≤ 4 * n / R :=
  RicciGeometry.chengYau_sharp_of_isComplete hn hR hcpl hRic hu hpos hΔ
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 9.2 (Cheng–Yau gradient estimate): `RicciGeometry.chengYau_sharp_of_isCompact`. -/
theorem _root_.Challenge.L09.chengYau_sharp_of_isCompact
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    (hn : 1 ≤ n) {p : M} {R : ℝ} (hR : 0 < R)
    (hcpt : IsCompact (closedEBall p (ENNReal.ofReal (2 * R))))
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) 0) {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball p (ENNReal.ofReal (2 * R))))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = 0) :
    ∀ y ∈ eball p (ENNReal.ofReal R),
      ‖rgrad (E := 𝔼 n) (fun z ↦ Real.log (u z)) y‖ ≤ 4 * n / R :=
  RicciGeometry.chengYau_sharp_of_isCompact hn hR hcpt hRic hu hpos hΔ
end RicciGeometry
end

section
namespace RicciGeometry
open Set Filter Topology Metric Manifold Bundle IntermediateCurvature
open scoped ENNReal NNReal Manifold ContDiff
/-- Catalogue entry 9.2 (Cheng–Yau gradient estimate): `RicciGeometry.isCompact_closedEBall_of_isComplete`. -/
theorem _root_.Challenge.L09.isCompact_closedEBall_of_isComplete
    {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
    [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M]
    (p : M) {r : ℝ} (hc : IsComplete (closedEBall p (ENNReal.ofReal r))) :
    IsCompact (closedEBall p (ENNReal.ofReal r)) :=
  RicciGeometry.isCompact_closedEBall_of_isComplete (n := n) (M := M) p hc
end RicciGeometry
end

