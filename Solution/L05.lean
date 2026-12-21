import RicciGeometry.Measure.Hausdorff
import RicciGeometry.Measure.SmallBalls
import RicciGeometry.Measure.Prop65
import RicciGeometry.Measure.EuclideanHausdorff
import RicciGeometry.Measure.CutLocusNull
import RicciGeometry.BV.DeGiorgiLetta
import RicciGeometry.BV.Lsc
import RicciGeometry.BV.Subadditive
import RicciGeometry.BV.DualityEq
import RicciGeometry.BV.CoareaBorel
import RicciGeometry.BV.LipschitzVariationMeasure
import RicciGeometry.BV.LipschitzVariation
import RicciGeometry.BV.CoareaOpen
import RicciGeometry.BV.SmoothApprox
import RicciGeometry.BV.Compactness
import RicciGeometry.BV.Isoperimetric

set_option autoImplicit false

section
namespace RicciGeometry
open MeasureTheory Measure Set Filter Metric
open scoped ENNReal NNReal Topology
/-- Catalogue entry 5.2 (Hausdorff measure and Lipschitz maps): `RicciGeometry.hausdorffMeasureNotes_image_le_of_lipschitzWith`. -/
theorem _root_.Challenge.L05.hausdorffMeasureNotes_image_le_of_lipschitzWith
    {X : Type*} {Y : Type*} [EMetricSpace X] [EMetricSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    {L : ℝ≥0} {f : X → Y}
    (hf : LipschitzWith L f) {k : ℝ} (hk : 0 ≤ k) (A : Set X) :
    hausdorffMeasureNotes k (f '' A) ≤ (L : ℝ≥0∞) ^ k * hausdorffMeasureNotes k A :=
  RicciGeometry.hausdorffMeasureNotes_image_le_of_lipschitzWith hf hk A
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter Function Metric MeasureTheory Measure
open scoped Manifold ContDiff Topology ENNReal NNReal
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 5.4 (Volume of small balls): `RicciGeometry.tendsto_measure_eball_div_unitBallVolume`. -/
theorem _root_.Challenge.L05.tendsto_measure_eball_div_unitBallVolume
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
    [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    (hn : 0 < n) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) :
    Tendsto (fun r ↦ μ (eball p (ENNReal.ofReal r)) /
      ENNReal.ofReal (unitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 1) :=
  RicciGeometry.tendsto_measure_eball_div_unitBallVolume hn hμ p
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter Function Metric MeasureTheory Measure
open scoped Manifold ContDiff Topology ENNReal NNReal
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 5.5 (Riemannian volume and Hausdorff measure): `RicciGeometry.isRiemannianVolume_notesVolume`. -/
theorem _root_.Challenge.L05.isRiemannianVolume_notesVolume
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
    [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] :
    IsRiemannianVolume n M (notesVolume n M) :=
  RicciGeometry.isRiemannianVolume_notesVolume
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter Function Metric MeasureTheory Measure
open scoped Manifold ContDiff Topology ENNReal NNReal
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 5.5 (Riemannian volume and Hausdorff measure): `RicciGeometry.eq_notesVolume_of_isRiemannianVolume`. -/
theorem _root_.Challenge.L05.eq_notesVolume_of_isRiemannianVolume
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
    [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    [ConnectedSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) :
    μ = notesVolume n M :=
  RicciGeometry.eq_notesVolume_of_isRiemannianVolume hμ
end RicciGeometry
end

section
namespace RicciGeometry
open MeasureTheory Measure Set Filter Metric
open scoped ENNReal NNReal Topology
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 5.5 (Riemannian volume and Hausdorff measure): `RicciGeometry.hausdorffMeasureNotes_eq_volume`. -/
theorem _root_.Challenge.L05.hausdorffMeasureNotes_eq_volume
    (n : ℕ) :
    (hausdorffMeasureNotes n : Measure (𝔼 n)) = volume :=
  RicciGeometry.hausdorffMeasureNotes_eq_volume n
end RicciGeometry
end

section
namespace RicciGeometry
open MeasureTheory Measure Set Filter Metric
open scoped ENNReal NNReal Topology
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 5.5 (Riemannian volume and Hausdorff measure): `RicciGeometry.hausdorffMeasureNotes_finrank_eq_volume`. -/
-- binder order from source; verify
theorem _root_.Challenge.L05.hausdorffMeasureNotes_finrank_eq_volume
    {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    (hausdorffMeasureNotes (Module.finrank ℝ V) : Measure V) = volume :=
  RicciGeometry.hausdorffMeasureNotes_finrank_eq_volume
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 5.6 (The cut locus is null): `RicciGeometry.lemma_6_6`. -/
theorem _root_.Challenge.L05.lemma_6_6
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] [MeasurableSpace M]
    [BorelSpace M]
    (_hn : n ≠ 0) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M) :
    μ (Set.univ \ (fun v : 𝔼 n ↦ expMap (E := 𝔼 n) p v) '' segInt (𝔼 n) p) = 0 :=
  RicciGeometry.lemma_6_6 _hn hμ p
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 5.6 (The cut locus is null): `RicciGeometry.lemma_6_6_hausdorff`. -/
theorem _root_.Challenge.L05.lemma_6_6_hausdorff
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] [MeasurableSpace M]
    [BorelSpace M]
    (_hn : n ≠ 0) (p : M) :
    notesVolume n M
        (Set.univ \ (fun v : 𝔼 n ↦ expMap (E := 𝔼 n) p v) '' segInt (𝔼 n) p) = 0 :=
  RicciGeometry.lemma_6_6_hausdorff _hn p
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter MeasureTheory Topology TopologicalSpace
open scoped Manifold ContDiff ENNReal NNReal
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 5.9 (Properties of the total variation): `RicciGeometry.exists_measure_eq_tvBorel`. -/
theorem _root_.Challenge.L05.exists_measure_eq_tvBorel
    {M : Type u} [EMetricSpace M] [MeasurableSpace M] {n : ℕ} [ChartedSpace (𝔼 n) M]
    [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [BorelSpace M] [ConnectedSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {f : M → ℝ} (hf : BVLoc n μ f) :
    ∃ ν : Measure M, ∀ B : Set M, MeasurableSet B → ν B = tvBorel n μ f B :=
  RicciGeometry.exists_measure_eq_tvBorel hμ hf
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter MeasureTheory Topology
open scoped Manifold ContDiff ENNReal
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 5.9 (Properties of the total variation): `RicciGeometry.tvOpen_le_liminf`. -/
theorem _root_.Challenge.L05.tvOpen_le_liminf
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] [MeasurableSpace M] [BorelSpace M]
    [ConnectedSpace M] {μ : Measure M} {A : Set M}
    (hA : IsOpen A) {F : ℕ → M → ℝ} {f : M → ℝ}
    (hF : ∀ k, LocallyIntegrable (F k) μ)
    (hconv : ∀ K ⊆ A, IsCompact K →
      Tendsto (fun k ↦ ∫⁻ x in K, ‖F k x - f x‖ₑ ∂μ) atTop (𝓝 0)) :
    tvOpen n μ f A ≤ liminf (fun k ↦ tvOpen n μ (F k) A) atTop :=
  RicciGeometry.tvOpen_le_liminf hA hF hconv
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter MeasureTheory Topology
open scoped Manifold ContDiff ENNReal NNReal
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 5.9 (Properties of the total variation): `RicciGeometry.tvOpen_add_le`. -/
theorem _root_.Challenge.L05.tvOpen_add_le
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
    {μ : Measure M} {A : Set M}
    (hμ : IsRiemannianVolume n M μ) (hA : IsOpen A) {f g : M → ℝ}
    (hf : LocallyIntegrable f μ) (hg : LocallyIntegrable g μ) :
    tvOpen n μ (f + g) A ≤ tvOpen n μ f A + tvOpen n μ g A :=
  RicciGeometry.tvOpen_add_le hμ hA hf hg
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter MeasureTheory Topology TopologicalSpace
open scoped Manifold ContDiff ENNReal NNReal
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 5.9 (Properties of the total variation): `RicciGeometry.tvBorel_add_le`. -/
theorem _root_.Challenge.L05.tvBorel_add_le
    {M : Type u} [EMetricSpace M] [MeasurableSpace M] {n : ℕ} [ChartedSpace (𝔼 n) M]
    [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [BorelSpace M] [ConnectedSpace M] {μ : Measure M}
    {B : Set M}
    (hμ : IsRiemannianVolume n M μ) {f g : M → ℝ} (hf : LocallyIntegrable f μ)
    (hg : LocallyIntegrable g μ) (_hB : MeasurableSet B) :
    tvBorel n μ (f + g) B ≤ tvBorel n μ f B + tvBorel n μ g B :=
  RicciGeometry.tvBorel_add_le hμ hf hg _hB
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Set Metric MeasureTheory Manifold Bundle Filter Function
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 5.10 (Duality formula for the total variation): `RicciGeometry.tvOpen_eq_iSup_integral_mul_rdiv`. -/
theorem _root_.Challenge.L05.tvOpen_eq_iSup_integral_mul_rdiv
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
    {μ : Measure M} {A : Set M}
    (hμ : IsRiemannianVolume n M μ) (hA : IsOpen A)
    {f : M → ℝ} (hf : LocallyIntegrable f μ) :
    tvOpen n μ f A = ⨆ (X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x) (_ : IsTestFieldOn A X)
      (_ : ∀ z, ‖X z‖ ≤ 1), ENNReal.ofReal (∫ z, f z * rdiv X z ∂μ) :=
  RicciGeometry.tvOpen_eq_iSup_integral_mul_rdiv hμ hA hf
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter MeasureTheory Topology TopologicalSpace
open scoped Manifold ContDiff ENNReal NNReal
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 5.11 (Coarea formula): `RicciGeometry.coarea`. -/
theorem _root_.Challenge.L05.coarea
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
    {μ : Measure M} {B : Set M}
    (hμ : IsRiemannianVolume n M μ) {f : M → ℝ} (hf : BVLoc n μ f)
    (hB : MeasurableSet B) :
    AEMeasurable (fun t : ℝ ↦ tvBorel n μ ({x | t < f x}.indicator (1 : M → ℝ)) B) ∧
      tvBorel n μ f B = ∫⁻ t : ℝ, tvBorel n μ ({x | t < f x}.indicator (1 : M → ℝ)) B :=
  RicciGeometry.coarea hμ hf hB
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter MeasureTheory Topology TopologicalSpace
open scoped Manifold ContDiff ENNReal NNReal
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 5.11 (Coarea formula): `RicciGeometry.lintegral_tvMeasure_eq`. -/
theorem _root_.Challenge.L05.lintegral_tvMeasure_eq
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
    {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {f : M → ℝ} (hf : BVLoc n μ f)
    {v : M → ℝ≥0∞} (hv : Measurable v) :
    ∫⁻ x, v x ∂(tvMeasure n μ f) =
      ∫⁻ t : ℝ, ∫⁻ x, v x ∂(tvMeasure n μ ({x | t < f x}.indicator (1 : M → ℝ))) :=
  RicciGeometry.lintegral_tvMeasure_eq hμ hf hv
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter Function MeasureTheory Topology
open scoped Manifold ContDiff ENNReal NNReal
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 5.11 (Coarea formula): `RicciGeometry.tvBorel_eq_setLIntegral`. -/
theorem _root_.Challenge.L05.tvBorel_eq_setLIntegral
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
    {μ : Measure M} {B : Set M}
    (hμ : IsRiemannianVolume n M μ) {f : M → ℝ}
    (hf : LocallyLipschitz f) (hB : MeasurableSet B) :
    tvBorel n μ f B = ∫⁻ x in B, ENNReal.ofReal ‖rgrad (E := 𝔼 n) f x‖ ∂μ :=
  RicciGeometry.tvBorel_eq_setLIntegral hμ hf hB
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter Function MeasureTheory Topology
open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 5.11 (Coarea formula): `RicciGeometry.tvOpen_eq_lintegral_norm_rgrad`. -/
theorem _root_.Challenge.L05.tvOpen_eq_lintegral_norm_rgrad
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
    {μ : Measure M} {A : Set M}
    (hμ : IsRiemannianVolume n M μ) (hA : IsOpen A)
    {f : M → ℝ} (hf : LocallyLipschitzOn A f) :
    tvOpen n μ f A = ∫⁻ x in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) f x‖ ∂μ :=
  RicciGeometry.tvOpen_eq_lintegral_norm_rgrad hμ hA hf
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter MeasureTheory Topology
open scoped Manifold ContDiff ENNReal NNReal
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 5.11 (Coarea formula): `RicciGeometry.tvOpen_eq_lintegral_perimeterIn`. -/
theorem _root_.Challenge.L05.tvOpen_eq_lintegral_perimeterIn
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
    {μ : Measure M} {A : Set M}
    (hμ : IsRiemannianVolume n M μ) (hA : IsOpen A)
    {f : M → ℝ} (hf : LocallyIntegrable f μ) :
    tvOpen n μ f A = ∫⁻ t : ℝ, perimeterIn n μ {x | t < f x} A :=
  RicciGeometry.tvOpen_eq_lintegral_perimeterIn hμ hA hf
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter MeasureTheory Topology
open scoped Manifold ContDiff ENNReal NNReal
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 5.12 (Smooth approximation and compactness of sets of finite perimeter): `RicciGeometry.exists_smoothBounded_approx`. -/
theorem _root_.Challenge.L05.exists_smoothBounded_approx
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
    {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {E : Set M}
    (hE : HasFinitePerimeter n μ E) :
    ∃ F : ℕ → Set M, (∀ k, IsSmoothBoundedSet n (F k)) ∧ (∀ k, HasFinitePerimeter n μ (F k)) ∧
      (∀ K : Set M, IsCompact K → Tendsto (fun k ↦ ∫⁻ x in K,
        ‖(F k).indicator (1 : M → ℝ) x - E.indicator (1 : M → ℝ) x‖ₑ ∂μ) atTop (𝓝 0)) ∧
      Tendsto (fun k ↦ perimeter n μ (F k)) atTop (𝓝 (perimeter n μ E)) :=
  RicciGeometry.exists_smoothBounded_approx hμ hE
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter MeasureTheory Topology
open scoped Manifold ContDiff ENNReal NNReal
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 5.12 (Smooth approximation and compactness of sets of finite perimeter): `RicciGeometry.exists_smoothBounded_approx_weakStar`. -/
theorem _root_.Challenge.L05.exists_smoothBounded_approx_weakStar
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
    {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {E : Set M}
    (hE : HasFinitePerimeter n μ E) :
    ∃ F : ℕ → Set M, (∀ k, IsSmoothBoundedSet n (F k)) ∧ (∀ k, HasFinitePerimeter n μ (F k)) ∧
      (∀ K : Set M, IsCompact K → Tendsto (fun k ↦ ∫⁻ x in K,
        ‖(F k).indicator (1 : M → ℝ) x - E.indicator (1 : M → ℝ) x‖ₑ ∂μ) atTop (𝓝 0)) ∧
      Tendsto (fun k ↦ perimeter n μ (F k)) atTop (𝓝 (perimeter n μ E)) ∧
      ∀ φ : M → ℝ, Continuous φ → HasCompactSupport φ →
        Tendsto (fun k ↦ ∫ x, φ x ∂(tvMeasure n μ ((F k).indicator 1))) atTop
          (𝓝 (∫ x, φ x ∂(tvMeasure n μ (E.indicator 1)))) :=
  RicciGeometry.exists_smoothBounded_approx_weakStar hμ hE
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff RealInnerProductSpace Topology
open IntermediateCurvature IntermediateCurvature.PDE
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 5.12 (Smooth approximation and compactness of sets of finite perimeter): `RicciGeometry.exists_subseq_tendsto_of_measure_add_perimeter_le`. -/
theorem _root_.Challenge.L05.exists_subseq_tendsto_of_measure_add_perimeter_le
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
    {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ)
    {E : ℕ → Set M} (hE : ∀ k, HasFinitePerimeter n μ (E k))
    (hb : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ k, μ (E k) + perimeter n μ (E k) ≤ C) :
    ∃ F : Set M, HasFinitePerimeter n μ F ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ K : Set M, IsCompact K → Tendsto (fun k ↦ ∫⁻ x in K,
        ‖(E (φ k)).indicator (1 : M → ℝ) x - F.indicator (1 : M → ℝ) x‖ₑ ∂μ) atTop (𝓝 0) :=
  RicciGeometry.exists_subseq_tendsto_of_measure_add_perimeter_le hμ hE hb
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff RealInnerProductSpace Topology
open IntermediateCurvature IntermediateCurvature.PDE
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 5.13 (Existence of isoperimetric sets in compact manifolds): `RicciGeometry.exists_isoperimetric_set`. -/
theorem _root_.Challenge.L05.exists_isoperimetric_set
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
    {μ : Measure M}
    [CompactSpace M] (hn : 0 < n) (hμ : IsRiemannianVolume n M μ)
    {v : ℝ} (hv0 : 0 < v) (hv : ENNReal.ofReal v < μ univ) :
    ∃ E : Set M, MeasurableSet E ∧ μ E = ENNReal.ofReal v ∧
      isoProfile n μ v = perimeterIn n μ E univ :=
  RicciGeometry.exists_isoperimetric_set hn hμ hv0 hv
end RicciGeometry
end

