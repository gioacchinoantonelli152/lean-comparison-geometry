import RicciGeometry.Comparison.Theorem141
import RicciGeometry.Analysis.SegmentUniqueProd
import RicciGeometry.Analysis.Poincare
import RicciGeometry.Analysis.SobolevPoincareLocal
import RicciGeometry.Analysis.SobolevPoincareBallSmooth
import RicciGeometry.Analysis.MaximalFunction
import RicciGeometry.Analysis.WeakSobolevPoincare

/-!
# Solution, Lecture 14: Volume comparison, the segment inequality and local Poincaré inequalities

The theorems of `Challenge/L14.lean`, stated identically and proved from the library.
-/

set_option autoImplicit false

namespace RicciGeometry

section VolumeComparison

open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology ENNReal
open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]

/-- Catalogue entry 14.1 (Volume comparison in polar coordinates). -/
theorem _root_.Challenge.L14.polarDensity_div_sn_pow_antitoneOn_and_tendsto [CompleteSpace M]
    {κ : ℝ}
    (hRic : RicciGE (m + 1) M (m * κ)) {p : M} {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))}
    (hL : IsOrthonormalCoord p L) {θ : 𝔼 (m + 1)} (hθ : ‖θ‖ = 1) :
    AntitoneOn (fun t ↦ polarDensity p L θ t / sn κ t ^ m)
        {t | 0 < t ∧ ENNReal.ofReal t < cutTime p (L θ)} ∧
      Tendsto (fun t ↦ polarDensity p L θ t / sn κ t ^ m) (𝓝[>] 0) (𝓝 1) :=
  RicciGeometry.polarDensity_div_sn_pow_antitoneOn_and_tendsto hRic hL hθ

end VolumeComparison

section SegmentInequality

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]

include m in
/-- Catalogue entry 14.2 (Segment inequality): almost every pair of points is joined by a unique
unit-speed segment. -/
theorem _root_.Challenge.L14.ae_prod_existsUnique_unitSegment [CompleteSpace M] [ConnectedSpace M]
    {μ : Measure M}
    (hμ : IsRiemannianVolume (m + 1) M μ) :
    ∀ᵐ z ∂(μ.prod μ), ∃ γ : ℝ → M, IsUnitSegment z.1 z.2 γ ∧
      ∀ γ' : ℝ → M, IsUnitSegment z.1 z.2 γ' → EqOn γ' γ (Icc 0 (edist z.1 z.2).toReal) :=
  RicciGeometry.ae_prod_existsUnique_unitSegment hμ

include m in
/-- Catalogue entry 14.2 (Segment inequality): the segment inequality. -/
theorem _root_.Challenge.L14.segment_inequality_printed_unique [CompleteSpace M] [ConnectedSpace M]
    {μ : Measure M} (hμ : IsRiemannianVolume (m + 1) M μ) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE (m + 1) M (m * k)) {f : M → ℝ≥0∞} (hf : Measurable f)
    {A B W : Set M} (hA : MeasurableSet A) (hB : MeasurableSet B) (hW : MeasurableSet W)
    (hAW : A ⊆ W) (hBW : B ⊆ W) {D : ℝ} (hdiam : ediam W ≤ ENNReal.ofReal D)
    (hseg : ∀ᵐ z ∂(μ.prod μ), z ∈ A ×ˢ B → ∀ γ, IsUnitSegment z.1 z.2 γ →
      (∀ γ', IsUnitSegment z.1 z.2 γ' → EqOn γ' γ (Icc 0 (edist z.1 z.2).toReal)) →
      ∀ t ∈ Icc (0 : ℝ) 1, γ (t * (edist z.1 z.2).toReal) ∈ W) :
    ∫⁻ z in A ×ˢ B, segUnitIntegral f z.1 z.2 ∂(μ.prod μ) ≤
      ENNReal.ofReal (segPrintedConst m (k * D ^ 2)) * (μ A + μ B) * ∫⁻ y in W, f y ∂μ :=
  RicciGeometry.segment_inequality_printed_unique hμ hk hRic hf hA hB hW hAW hBW hdiam hseg

end SegmentInequality

section Poincare

open Set Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff
open IntermediateCurvature OpenSubset TopologicalSpace

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- Catalogue entry 14.3 (Local `(1,1)`-Poincaré inequality). -/
theorem _root_.Challenge.L14.poincare_one_one [CompleteSpace M] (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ u) (p : M) {R : ℝ} (hR : 0 < R) :
    ⨍ x in eball p (ENNReal.ofReal R), |u x - ⨍ y in eball p (ENNReal.ofReal R), u y ∂μ| ∂μ ≤
      poincareConst n (k * R ^ 2) * R *
        ⨍ x in eball p (ENNReal.ofReal (2 * R)), ‖rgrad (E := 𝔼 n) u x‖ ∂μ :=
  RicciGeometry.poincare_one_one hn hk hRic hμ hu p hR

end Poincare

section SobolevPoincare

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- Catalogue entry 14.4 (Local Sobolev–Poincaré inequality). -/
theorem _root_.Challenge.L14.sobolev_poincare [CompleteSpace M] [ConnectedSpace M] (hn : 2 ≤ n)
    {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ u) (p : M) {R : ℝ} (hR : 0 < R) :
    (⨍ x in eball p (ENNReal.ofReal R),
        |u x - ⨍ y in eball p (ENNReal.ofReal R), u y ∂μ| ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ)
        ^ (((n : ℝ) - 1) / n) ≤
      sobPoincConst n (k * R ^ 2) * R * ⨍ x in eball p (ENNReal.ofReal R), ‖rgrad (E := 𝔼 n) u x‖ ∂μ :=
  RicciGeometry.sobolev_poincare hn hk hRic hμ hu p hR

/-- Catalogue entry 14.4 (Local Sobolev–Poincaré inequality): the version for functions smooth on
the ball. -/
theorem _root_.Challenge.L14.sobolev_poincare_of_contMDiffOn [CompleteSpace M] [ConnectedSpace M]
    (hn : 2 ≤ n)
    {k : ℝ} (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) {R : ℝ} (hR : 0 < R) {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ u (eball p (ENNReal.ofReal R)))
    (hui : IntegrableOn u (eball p (ENNReal.ofReal R)) μ)
    (hgi : IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) u x‖) (eball p (ENNReal.ofReal R)) μ) :
    IntegrableOn (fun x ↦ |u x - ⨍ y in eball p (ENNReal.ofReal R), u y ∂μ| ^
        ((n : ℝ) / ((n : ℝ) - 1))) (eball p (ENNReal.ofReal R)) μ ∧
      (⨍ x in eball p (ENNReal.ofReal R),
          |u x - ⨍ y in eball p (ENNReal.ofReal R), u y ∂μ| ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ)
          ^ (((n : ℝ) - 1) / n) ≤
        sobPoincConst n (k * R ^ 2) * R *
          ⨍ x in eball p (ENNReal.ofReal R), ‖rgrad (E := 𝔼 n) u x‖ ∂μ :=
  RicciGeometry.sobolev_poincare_of_contMDiffOn hn hk hRic hμ p hR hu hui hgi

end SobolevPoincare

section MaximalFunction

open Set Metric MeasureTheory
open scoped ENNReal

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

open Manifold Bundle IntermediateCurvature
open scoped Manifold ContDiff

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- Catalogue entry 14.6 (Weak-`(1,1)` bound for the local maximal function). -/
theorem _root_.Challenge.L14.measure_lt_localMaximalFunction_le_of_ricciGE [CompleteSpace M]
    (hn : 1 ≤ n) {k : ℝ}
    (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {F : M → ℝ} (hF : Integrable F μ) (p : M) {R : ℝ}
    (hR : 0 < R) {t : ℝ} (ht : 0 < t) :
    t * μ.real {x | x ∈ eball p (ENNReal.ofReal R) ∧
        ENNReal.ofReal t < localMaximalFunction μ F R x} ≤
      maximalConst n (k * R ^ 2) * ∫ x, |F x| ∂μ :=
  RicciGeometry.measure_lt_localMaximalFunction_le_of_ricciGE hn hk hRic hμ hF p hR ht

end MaximalFunction

section WeakSobolevPoincare

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature
open scoped ENNReal NNReal Manifold ContDiff

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

include n in
/-- Catalogue entry 14.7 (Weak-type Sobolev–Poincaré inequality). -/
theorem _root_.Challenge.L14.weak_sobolev_poincare [CompleteSpace M] [ConnectedSpace M]
    (hn : 2 ≤ n) {k : ℝ}
    (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ)
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ u) (p : M) {R : ℝ} (hR : 0 < R)
    {t : ℝ} (ht : 0 < t) :
    t ^ ((n : ℝ) / ((n : ℝ) - 1)) *
        μ.real {x | x ∈ eball p (ENNReal.ofReal R) ∧
          t < |u x - ⨍ y in eball p (ENNReal.ofReal (R / 8)), u y ∂μ|} ≤
      weakSobConst n (k * R ^ 2) * R ^ ((n : ℝ) / ((n : ℝ) - 1)) *
        μ.real (eball p (ENNReal.ofReal R)) *
        (⨍ x in eball p (ENNReal.ofReal R), ‖rgrad (E := 𝔼 n) u x‖ ∂μ) ^
          ((n : ℝ) / ((n : ℝ) - 1)) :=
  RicciGeometry.weak_sobolev_poincare hn hk hRic hμ hu p hR ht

end WeakSobolevPoincare

end RicciGeometry
