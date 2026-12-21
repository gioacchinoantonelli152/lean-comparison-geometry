import RicciGeometry.Comparison.LaplacianRigidity
import RicciGeometry.Comparison.BonnetMyers
import RicciGeometry.BV.BishopGromovPerimeter
import RicciGeometry.Comparison.BishopGromovAnnulus
import RicciGeometry.Comparison.BishopGromovLimit
import RicciGeometry.Comparison.BishopGromovFull
import RicciGeometry.BV.BishopGromovPerimeterRatios
import RicciGeometry.BV.BishopGromovRigidityDimOne
import RicciGeometry.Comparison.RigidityDimOneVolume
import RicciGeometry.Comparison.Lemma86

set_option autoImplicit false

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter Function Matrix Metric
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 7.1 (Rigidity of the Laplacian comparison): `RicciGeometry.model_metric_of_rlap_eq`. -/
theorem _root_.Challenge.L07.model_metric_of_rlap_eq
    {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
    [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1)) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]
    [CompleteSpace M] [ConnectedSpace M] (hm : 0 < m) {κ : ℝ}
    (hRic : RicciGE (m + 1) M (m * κ)) (p : M)
    (hΔ : ∀ x ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p,
      x ≠ p → rlap (𝔼 (m + 1)) (distFn p) x = m * cs κ (distFn p x) / sn κ (distFn p x))
    {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))} (hL : IsOrthonormalCoord p L) {v : 𝔼 (m + 1)}
    (hv : (L v : 𝔼 (m + 1)) ∈ segInt (𝔼 (m + 1)) p) (a b : 𝔼 (m + 1)) :
    @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) p (L v))) _
        (dExp p (L v : 𝔼 (m + 1)) (L a)) (dExp p (L v : 𝔼 (m + 1)) (L b)) =
      modelPolarInner κ v a b :=
  RicciGeometry.model_metric_of_rlap_eq hm hRic p hΔ hL hv a b
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal Real
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 7.2 (Bonnet–Myers diameter bound): `RicciGeometry.bonnetMyers`. -/
theorem _root_.Challenge.L07.bonnetMyers
    {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
    [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1)) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]
    [CompleteSpace M] [ConnectedSpace M] (hm : 0 < m) {k : ℝ} (hk : 0 < k)
    (hRic : RicciGE (m + 1) M (m * k)) :
    Metric.ediam (univ : Set M) ≤ ENNReal.ofReal (π / √k) :=
  RicciGeometry.bonnetMyers hm hk hRic
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology Real
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 7.3 (Bishop–Gromov volume comparison): `RicciGeometry.antitoneOn_perimeter_eball_div_modelArea`. -/
theorem _root_.Challenge.L07.antitoneOn_perimeter_eball_div_modelArea
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M]
    [ConnectedSpace M]
    (hn : 1 ≤ n) {k : ℝ}
    (hRic : RicciGE n M ((n - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M) :
    AntitoneOn (fun r ↦ perimeter n μ (eball p (ENNReal.ofReal r)) / ENNReal.ofReal (modelArea n k r))
      {r | 0 < r ∧ (k ≤ 0 ∨ r < Real.pi / √k)} :=
  RicciGeometry.antitoneOn_perimeter_eball_div_modelArea hn hRic hμ p
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology Real
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 7.3 (Bishop–Gromov volume comparison): `RicciGeometry.tendsto_perimeter_eball_div_modelArea`. -/
theorem _root_.Challenge.L07.tendsto_perimeter_eball_div_modelArea
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M]
    [ConnectedSpace M]
    (hn : 1 ≤ n) {k : ℝ}
    (hRic : RicciGE n M ((n - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M) :
    Tendsto (fun r ↦ perimeter n μ (eball p (ENNReal.ofReal r)) / ENNReal.ofReal (modelArea n k r))
      (𝓝[>] 0) (𝓝 1) :=
  RicciGeometry.tendsto_perimeter_eball_div_modelArea hn hRic hμ p
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology Real
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 7.3 (Bishop–Gromov volume comparison): `RicciGeometry.perimeter_eball_le_modelArea`. -/
theorem _root_.Challenge.L07.perimeter_eball_le_modelArea
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M]
    [ConnectedSpace M]
    (hn : 1 ≤ n) {k : ℝ}
    (hRic : RicciGE n M ((n - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M)
    {r : ℝ} (hr : 0 < r) (hrk : k ≤ 0 ∨ r ≤ Real.pi / √k) :
    perimeter n μ (eball p (ENNReal.ofReal r)) ≤ ENNReal.ofReal (modelArea n k r) :=
  RicciGeometry.perimeter_eball_le_modelArea hn hRic hμ p hr hrk
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology Real
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 7.3 (Bishop–Gromov volume comparison): `RicciGeometry.annulus_ratio_le`. -/
theorem _root_.Challenge.L07.annulus_ratio_le
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M]
    [ConnectedSpace M]
    (hn : 1 ≤ n) {k : ℝ} (hRic : RicciGE n M ((n - 1) * k))
    {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M) {r₁ r₂ r₃ r₄ : ℝ} (h01 : 0 ≤ r₁)
    (h12 : r₁ < r₂) (h23 : r₂ ≤ r₃) (h34 : r₃ < r₄) (hr₄ : k ≤ 0 ∨ r₄ < Real.pi / √k) :
    (μ (eball p (ENNReal.ofReal r₄)) - μ (eball p (ENNReal.ofReal r₃))) /
        ENNReal.ofReal (volModel n k r₄ - volModel n k r₃) ≤
      (μ (eball p (ENNReal.ofReal r₂)) - μ (eball p (ENNReal.ofReal r₁))) /
        ENNReal.ofReal (volModel n k r₂ - volModel n k r₁) :=
  RicciGeometry.annulus_ratio_le hn hRic hμ p h01 h12 h23 h34 hr₄
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Set Filter Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff Real Topology
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 7.3 (Bishop–Gromov volume comparison): `RicciGeometry.antitoneOn_and_tendsto_measure_eball_div_volModel_of_ricciGE`. -/
theorem _root_.Challenge.L07.antitoneOn_and_tendsto_measure_eball_div_volModel_of_ricciGE
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
    [CompleteSpace M]
    (hn : 1 ≤ n) {k : ℝ} (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) :
    AntitoneOn (fun r ↦ μ (Metric.eball p (ENNReal.ofReal r)) /
        ENNReal.ofReal (volModel n k r)) {r | 0 < r ∧ (k ≤ 0 ∨ r < π / √k)} ∧
      Tendsto (fun r ↦ μ (Metric.eball p (ENNReal.ofReal r)) /
        ENNReal.ofReal (volModel n k r)) (𝓝[>] 0) (𝓝 1) :=
  RicciGeometry.antitoneOn_and_tendsto_measure_eball_div_volModel_of_ricciGE hn hRic hμ p
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Set Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff Real
open IntermediateCurvature OpenSubset
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
-- NOTE (source context, not replicated): local instance instLocallyConnectedSpaceEuclideanBG (n : ℕ) : LocallyConnectedSpace (𝔼 n) :=
/-- Catalogue entry 7.3 (Bishop–Gromov volume comparison): `RicciGeometry.measure_eball_le_volModel_of_ricciGE`. -/
theorem _root_.Challenge.L07.measure_eball_le_volModel_of_ricciGE
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
    [CompleteSpace M] (hn : 1 ≤ n) {k : ℝ}
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    (p : M) {r : ℝ} (hr : 0 < r) (hrk : k ≤ 0 ∨ r < π / √k) :
    μ (Metric.eball p (ENNReal.ofReal r)) ≤ ENNReal.ofReal (volModel n k r) :=
  RicciGeometry.measure_eball_le_volModel_of_ricciGE hn hRic hμ p hr hrk
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology Real
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 7.3 (Bishop–Gromov volume comparison): `RicciGeometry.perimeter_div_le_annulus_ratio_le`. -/
theorem _root_.Challenge.L07.perimeter_div_le_annulus_ratio_le
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M]
    [ConnectedSpace M]
    (hn : 1 ≤ n) {k : ℝ}
    (hRic : RicciGE n M ((n - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h₁₂ : r₁ < r₂) (hr₂ : k ≤ 0 ∨ r₂ < Real.pi / √k) :
    perimeter n μ (eball p (ENNReal.ofReal r₂)) / ENNReal.ofReal (modelArea n k r₂) ≤
        (μ (eball p (ENNReal.ofReal r₂)) - μ (eball p (ENNReal.ofReal r₁))) /
          ENNReal.ofReal (volModel n k r₂ - volModel n k r₁) ∧
      (μ (eball p (ENNReal.ofReal r₂)) - μ (eball p (ENNReal.ofReal r₁))) /
          ENNReal.ofReal (volModel n k r₂ - volModel n k r₁) ≤
        perimeter n μ (eball p (ENNReal.ofReal r₁)) / ENNReal.ofReal (modelArea n k r₁) :=
  RicciGeometry.perimeter_div_le_annulus_ratio_le hn hRic hμ p hr₁ h₁₂ hr₂
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology Real
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 7.3 (Bishop–Gromov volume comparison): `RicciGeometry.perimeter_div_modelArea_le_measure_div_volModel`. -/
theorem _root_.Challenge.L07.perimeter_div_modelArea_le_measure_div_volModel
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M]
    [ConnectedSpace M]
    (hn : 1 ≤ n) {k : ℝ}
    (hRic : RicciGE n M ((n - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M)
    {r : ℝ} (hr : 0 < r) (hrk : k ≤ 0 ∨ r < Real.pi / √k) :
    perimeter n μ (eball p (ENNReal.ofReal r)) / ENNReal.ofReal (modelArea n k r) ≤
      μ (eball p (ENNReal.ofReal r)) / ENNReal.ofReal (volModel n k r) :=
  RicciGeometry.perimeter_div_modelArea_le_measure_div_volModel hn hRic hμ p hr hrk
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology Real
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 7.4 (Rigidity in the Bishop–Gromov inequalities): `RicciGeometry.isModelBall_of_perimeter_ratio_eq_of_one_le`. -/
theorem _root_.Challenge.L07.isModelBall_of_perimeter_ratio_eq_of_one_le
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M]
    [ConnectedSpace M]
    (hn : 1 ≤ n) {k : ℝ}
    (hRic : RicciGE n M ((n - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hR : k ≤ 0 ∨ R < Real.pi / √k)
    (heq : perimeter n μ (eball p (ENNReal.ofReal r)) / ENNReal.ofReal (modelArea n k r) =
      perimeter n μ (eball p (ENNReal.ofReal R)) / ENNReal.ofReal (modelArea n k R))
    (hpos : perimeter n μ (eball p (ENNReal.ofReal R)) / ENNReal.ofReal (modelArea n k R) ≠ 0) :
    ∀ L : (𝔼 n) ≃L[ℝ] (𝔼 n), IsOrthonormalCoord p L → IsModelBall k R p L :=
  RicciGeometry.isModelBall_of_perimeter_ratio_eq_of_one_le hn hRic hμ p hr hrR hR heq hpos
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter Function Matrix Metric MeasureTheory IntermediateCurvature
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace Real
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 7.4 (Rigidity in the Bishop–Gromov inequalities): `RicciGeometry.isModelBall_of_annulus_ratio_eq_of_one_le`. -/
theorem _root_.Challenge.L07.isModelBall_of_annulus_ratio_eq_of_one_le
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M]
    [ConnectedSpace M]
    (hn : 1 ≤ n) {k : ℝ}
    (hRic : RicciGE n M ((n - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M)
    {r₁ r₂ r₃ r₄ : ℝ} (h01 : 0 ≤ r₁) (h12 : r₁ < r₂) (h23 : r₂ ≤ r₃) (h34 : r₃ < r₄)
    (hr₄ : k ≤ 0 ∨ r₄ < Real.pi / √k)
    (heq : (μ (eball p (ENNReal.ofReal r₄)) - μ (eball p (ENNReal.ofReal r₃))) /
        ENNReal.ofReal (volModel n k r₄ - volModel n k r₃) =
      (μ (eball p (ENNReal.ofReal r₂)) - μ (eball p (ENNReal.ofReal r₁))) /
        ENNReal.ofReal (volModel n k r₂ - volModel n k r₁))
    (hpos : (μ (eball p (ENNReal.ofReal r₄)) - μ (eball p (ENNReal.ofReal r₃))) /
        ENNReal.ofReal (volModel n k r₄ - volModel n k r₃) ≠ 0) :
    ∀ L : (𝔼 n) ≃L[ℝ] (𝔼 n), IsOrthonormalCoord p L → IsModelBall k r₄ p L :=
  RicciGeometry.isModelBall_of_annulus_ratio_eq_of_one_le hn hRic hμ p h01 h12 h23 h34 hr₄ heq hpos
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter Function Matrix Metric MeasureTheory IntermediateCurvature
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace Real
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 7.4 (Rigidity in the Bishop–Gromov inequalities): `RicciGeometry.isModelBall_of_volume_ratio_eq_of_one_le`. -/
theorem _root_.Challenge.L07.isModelBall_of_volume_ratio_eq_of_one_le
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M]
    [ConnectedSpace M]
    (hn : 1 ≤ n) {k : ℝ}
    (hRic : RicciGE n M ((n - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hR : k ≤ 0 ∨ R < Real.pi / √k)
    (heq : μ (eball p (ENNReal.ofReal R)) / ENNReal.ofReal (volModel n k R) =
      μ (eball p (ENNReal.ofReal r)) / ENNReal.ofReal (volModel n k r)) :
    ∀ L : (𝔼 n) ≃L[ℝ] (𝔼 n), IsOrthonormalCoord p L → IsModelBall k R p L :=
  RicciGeometry.isModelBall_of_volume_ratio_eq_of_one_le hn hRic hμ p hr hrR hR heq
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology Real
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 7.4 (Rigidity in the Bishop–Gromov inequalities): `RicciGeometry.isModelBall_of_perimeter_eq_annulus_ratio_of_one_le`. -/
theorem _root_.Challenge.L07.isModelBall_of_perimeter_eq_annulus_ratio_of_one_le
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M]
    [ConnectedSpace M]
    (hn : 1 ≤ n) {k : ℝ}
    (hRic : RicciGE n M ((n - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h₁₂ : r₁ < r₂) (hr₂ : k ≤ 0 ∨ r₂ < Real.pi / √k)
    (heq : perimeter n μ (eball p (ENNReal.ofReal r₂)) / ENNReal.ofReal (modelArea n k r₂) =
      (μ (eball p (ENNReal.ofReal r₂)) - μ (eball p (ENNReal.ofReal r₁))) /
        ENNReal.ofReal (volModel n k r₂ - volModel n k r₁))
    (hpos : perimeter n μ (eball p (ENNReal.ofReal r₂)) / ENNReal.ofReal (modelArea n k r₂) ≠ 0) :
    ∀ L : (𝔼 n) ≃L[ℝ] (𝔼 n), IsOrthonormalCoord p L → IsModelBall k r₂ p L :=
  RicciGeometry.isModelBall_of_perimeter_eq_annulus_ratio_of_one_le hn hRic hμ p hr₁ h₁₂ hr₂ heq hpos
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology Real
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 7.4 (Rigidity in the Bishop–Gromov inequalities): `RicciGeometry.isModelBall_of_annulus_ratio_eq_perimeter_of_one_le`. -/
theorem _root_.Challenge.L07.isModelBall_of_annulus_ratio_eq_perimeter_of_one_le
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M]
    [ConnectedSpace M]
    (hn : 1 ≤ n) {k : ℝ}
    (hRic : RicciGE n M ((n - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h₁₂ : r₁ < r₂) (hr₂ : k ≤ 0 ∨ r₂ < Real.pi / √k)
    (heq : (μ (eball p (ENNReal.ofReal r₂)) - μ (eball p (ENNReal.ofReal r₁))) /
        ENNReal.ofReal (volModel n k r₂ - volModel n k r₁) =
      perimeter n μ (eball p (ENNReal.ofReal r₁)) / ENNReal.ofReal (modelArea n k r₁))
    (hpos : perimeter n μ (eball p (ENNReal.ofReal r₁)) / ENNReal.ofReal (modelArea n k r₁) ≠ 0) :
    ∀ L : (𝔼 n) ≃L[ℝ] (𝔼 n), IsOrthonormalCoord p L → IsModelBall k r₂ p L :=
  RicciGeometry.isModelBall_of_annulus_ratio_eq_perimeter_of_one_le hn hRic hμ p hr₁ h₁₂ hr₂ heq hpos
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology Real
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 7.4 (Rigidity in the Bishop–Gromov inequalities): `RicciGeometry.isModelBall_of_perimeter_eq_volume_ratio_of_one_le`. -/
theorem _root_.Challenge.L07.isModelBall_of_perimeter_eq_volume_ratio_of_one_le
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M]
    [ConnectedSpace M]
    (hn : 1 ≤ n) {k : ℝ}
    (hRic : RicciGE n M ((n - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M)
    {r : ℝ} (hr : 0 < r) (hrk : k ≤ 0 ∨ r < Real.pi / √k)
    (heq : perimeter n μ (eball p (ENNReal.ofReal r)) / ENNReal.ofReal (modelArea n k r) =
      μ (eball p (ENNReal.ofReal r)) / ENNReal.ofReal (volModel n k r)) :
    ∀ L : (𝔼 n) ≃L[ℝ] (𝔼 n), IsOrthonormalCoord p L → IsModelBall k r p L :=
  RicciGeometry.isModelBall_of_perimeter_eq_volume_ratio_of_one_le hn hRic hμ p hr hrk heq
end RicciGeometry
end

section
namespace RicciGeometry
open Set MeasureTheory
/-- Catalogue entry 7.5 (Cheeger–Gromov–Taylor ratio lemma): `RicciGeometry.lemma86`. -/
theorem _root_.Challenge.L07.lemma86
    {f g : ℝ → ℝ} (hf : LocallyIntegrableOn f (Ici 0))
    (hg : LocallyIntegrableOn g (Ici 0)) (hg0 : ∀ t ∈ Ioi (0 : ℝ), 0 < g t)
    (hfg : AntitoneOn (fun t ↦ f t / g t) (Ioi 0))
    {r₁ r₂ r₃ r₄ : ℝ} (h01 : 0 ≤ r₁) (h12 : r₁ < r₂) (h23 : r₂ ≤ r₃) (h34 : r₃ < r₄) :
    (∫ t in r₃..r₄, f t) / (∫ t in r₃..r₄, g t) ≤
      (∫ t in r₁..r₂, f t) / (∫ t in r₁..r₂, g t) :=
  RicciGeometry.lemma86 hf hg hg0 hfg h01 h12 h23 h34
end RicciGeometry
end

