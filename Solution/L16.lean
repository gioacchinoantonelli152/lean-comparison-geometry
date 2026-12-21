import RicciGeometry.Splitting.AlmostSplitting
import RicciGeometry.Splitting.RicciLimit
import RicciGeometry.Comparison.Theorem163
import RicciGeometry.Comparison.QuantStratumDim
import RicciGeometry.Comparison.StratificationLowDim
import RicciGeometry.Splitting.SpacesToMapsUnconditional
import RicciGeometry.Splitting.SplittingSpaceFixed
import RicciGeometry.Comparison.VolumeConvergenceLowerFinal
import RicciGeometry.Cone.VolumeConeT2
import RicciGeometry.Comparison.Corollary1619
import RicciGeometry.Comparison.Corollary1620
import RicciGeometry.Comparison.Corollary1621Unconditional
import RicciGeometry.Comparison.Corollary1621Collapsed

/-!
# Solution, Lecture 16: An introduction to Ricci-limit spaces

The theorems of `Challenge/L16.lean`, stated identically and proved from the library.
-/

set_option autoImplicit false

namespace RicciGeometry

section AlmostSplitting

open Metric Bundle
open scoped Manifold ContDiff ENNReal

universe u

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

open OpenSubset in
/-- Catalogue entry 16.1 (Almost splitting theorem). -/
theorem _root_.Challenge.L16.almost_splitting (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M],
        IntermediateCurvature.RicciGE n M (-(((n : ℝ) - 1) * δ)) →
        ∀ p qp qm : M,
          δ⁻¹ ≤ min (edist p qp).toReal (edist p qm).toReal →
          (edist p qp).toReal + (edist p qm).toReal - (edist qp qm).toReal ≤ δ →
          ∃ (X : Type u) (_ : MetricSpace X), ProperSpace X ∧ ∃ x : X,
            pghEDist (EBall p 1) (EBall (WithLp.toLp 2 (x, (0 : ℝ))) 1)
              (EBall.center p one_pos) (EBall.center _ one_pos) ≤ ENNReal.ofReal ε :=
  RicciGeometry.almost_splitting n hε

end AlmostSplitting

section RicciLimitSplitting

open Set Metric Manifold Bundle Filter
open scoped ENNReal Manifold ContDiff Topology

universe u v

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Catalogue entry 16.2 (Splitting theorem for Ricci limits). -/
theorem _root_.Challenge.L16.ricciLimit_splitting {n : ℕ} {M : ℕ → Type u}
    [∀ i, EMetricSpace (M i)]
    [∀ i, ChartedSpace (𝔼 n) (M i)] [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
    [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n)
      (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i, RicciGE n (M i) (-(((n : ℝ) - 1) * δ i))) (p : ∀ i, M i)
    {X : Type v} [MetricSpace X] [ProperSpace X] {x : X}
    (hconv : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x)
    {γ : ℝ → X} (hγ : IsLine γ) :
    ∃ (Y : Type v) (_ : MetricSpace Y), ProperSpace Y ∧ CompleteSpace Y ∧ IsLengthSpace Y ∧
      Nonempty (X ≃ᵢ WithLp 2 (ℝ × Y)) :=
  RicciGeometry.ricciLimit_splitting hδ hRic p hconv hγ

end RicciLimitSplitting

section Strata

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Topology

universe u w

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Catalogue entry 16.4 (Dimension of the singular strata of noncollapsed Ricci limits). -/
theorem _root_.Challenge.L16.theorem_16_3 {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)]
    [∀ i, ChartedSpace (𝔼 n) (M i)] [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
    [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n)
      (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
    [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
    (hRic : ∀ i, RicciGE n (M i) (-1)) (p : ∀ i, M i)
    (hv : ∃ v > 0, ∀ i, v ≤ (notesVolume n (M i) (eball (p i) (ENNReal.ofReal 1))).toReal)
    {X : Type w} [MetricSpace X] [ProperSpace X] {x : X}
    (hconv : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x) (k : ℕ) :
    dimH (singularStratum n X k) ≤ k :=
  RicciGeometry.theorem_16_3 hRic p hv hconv k

end Strata

section QuantStratumDim

open Set Metric MeasureTheory Filter Manifold
open scoped ENNReal NNReal Topology Manifold ContDiff

universe u w

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Catalogue entry 16.8 (Hausdorff dimension of the quantitative strata): the case `n ≥ 2`. -/
theorem _root_.Challenge.L16.dimH_quantStratum_le_of_two_le {n : ℕ} (hn : 2 ≤ n) {X : Type w}
    [MetricSpace X]
    [ProperSpace X] {x : X} (h : IsNCRicciLimit.{u, w} n X x) (k : ℕ) :
    dimH (quantStratum X k) ≤ k :=
  RicciGeometry.dimH_quantStratum_le_of_two_le hn h k

end QuantStratumDim

section QuantStratumLowDim

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u v w

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {X : Type w} [MetricSpace X] [ProperSpace X] {x : X}

/-- Catalogue entry 16.8 (Hausdorff dimension of the quantitative strata): the case `n ≤ 1`. -/
theorem _root_.Challenge.L16.dimH_quantStratum_le_of_le_one {n : ℕ} (hn : n ≤ 1) {X : Type w}
    [MetricSpace X]
    [ProperSpace X] {x : X} (h : IsNCRicciLimit.{u, w} n X x) (k : ℕ) :
    dimH (quantStratum X k) ≤ k :=
  RicciGeometry.dimH_quantStratum_le_of_le_one hn h k

end QuantStratumLowDim

section SplittingMaps

open Bundle Manifold Set Filter Function Metric MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

universe u v

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Catalogue entry 16.10 (Gradient bound for splitting maps). -/
theorem _root_.Challenge.L16.gradient_bound (n : ℕ) (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
        [CompleteSpace M] (μ : Measure M), IsRiemannianVolume n M μ →
        ∀ r : ℝ, 0 < r → RicciGE n M (-(ε / r ^ 2)) →
        ∀ (k : ℕ) (p : M) (u : Fin k → M → ℝ),
          (∀ i, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (u i) (eball p (ENNReal.ofReal r))) →
          (∀ i, ∀ y ∈ eball p (ENNReal.ofReal r), rlap (𝔼 n) (u i) y = 0) →
          (∀ i j, ∫⁻ y in eball p (ENNReal.ofReal r),
              ENNReal.ofReal |⟪rgrad (E := 𝔼 n) (u i) y, rgrad (E := 𝔼 n) (u j) y⟫ -
                if i = j then 1 else 0| ∂μ ≤
              ENNReal.ofReal ε * μ (eball p (ENNReal.ofReal r))) →
          (∀ i, ENNReal.ofReal (r ^ 2) * ∫⁻ y in eball p (ENNReal.ofReal r),
              ENNReal.ofReal (hsNormSq (rhess (𝔼 n) (u i) y)) ∂μ ≤
              ENNReal.ofReal ε * μ (eball p (ENNReal.ofReal r))) →
          (∀ i, ∀ y ∈ eball p (ENNReal.ofReal r), ‖rgrad (E := 𝔼 n) (u i) y‖ ≤ C) →
          ∀ i, ∀ y ∈ eball p (ENNReal.ofReal (r / 2)), ‖rgrad (E := 𝔼 n) (u i) y‖ ≤ 1 + η :=
  RicciGeometry.gradient_bound n C hη

/-- Catalogue entry 16.12 (From splitting spaces to splitting maps). -/
theorem _root_.Challenge.L16.splitting_map_of_splitting_space (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, ∃ hδ : 0 < δ,
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
        [CompleteSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-(((n : ℝ) - 1) * δ)) →
        ∀ (k : ℕ) (p : M) (Z : Type v) [MetricSpace Z], CompleteSpace Z → IsLengthSpace Z →
        ∀ z : Z,
          pghEDist (EBall p δ⁻¹) (EBall (WithLp.toLp 2 (z, (0 : 𝔼 k))) δ⁻¹)
            (EBall.center p (inv_pos.2 hδ)) (EBall.center _ (inv_pos.2 hδ)) <
              ENNReal.ofReal δ →
          ∃ u : Fin k → M → ℝ, IsSplittingMap n μ k ε 1 p u :=
  RicciGeometry.splitting_map_of_splitting_space n hε

end SplittingMaps

section SplittingSpaceFixed

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

/-- Catalogue entry 16.11 (From splitting maps to splitting spaces). -/
theorem _root_.Challenge.L16.splitting_space_of_splitting_map (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
        [CompleteSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-(((n : ℝ) - 1) * δ)) →
        ∀ (k : ℕ) (p : M) (u : Fin k → M → ℝ), IsSplittingMap n μ k δ 16 p u →
          ∃ (Z : Type u) (_ : MetricSpace Z), CompleteSpace Z ∧ IsLengthSpace Z ∧ ∃ z : Z,
            pghEDist (EBall p 1) (EBall (WithLp.toLp 2 (z, (0 : 𝔼 k))) 1)
              (EBall.center p one_pos) (EBall.center _ one_pos) < ENNReal.ofReal ε :=
  RicciGeometry.splitting_space_of_splitting_map n hε

end SplittingSpaceFixed

section VolumeConvergenceLower

open Bundle Manifold Set Metric MeasureTheory
open scoped Manifold ContDiff ENNReal

universe u

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Catalogue entry 16.13 (Volume and Gromov–Hausdorff closeness to a Euclidean ball (Colding)):
volume closeness. -/
theorem _root_.Challenge.L16.theorem_16_18_vol (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-Λ) →
        ∀ p : M, pghEDist (EBall p 1) (EBall (0 : 𝔼 n) 1) (EBall.center p one_pos)
            (EBall.center 0 one_pos) < ENNReal.ofReal δ →
        |(μ (eball p (ENNReal.ofReal (1 / 2)))).toReal - unitBallVolume n * (1 / 2) ^ n| < ε :=
  RicciGeometry.theorem_16_18_vol n hε

end VolumeConvergenceLower

section VolumeConeT2

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Catalogue entry 16.13 (Volume and Gromov–Hausdorff closeness to a Euclidean ball (Colding)):
Gromov–Hausdorff closeness of the ball of radius `1/16`. -/
theorem _root_.Challenge.L16.theorem_16_18_gh_sixteenth (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]
        (μ : Measure M), IsRiemannianVolume n M μ → RicciGE n M (-Λ) →
        ∀ p : M, |(μ (eball p (ENNReal.ofReal 1))).toReal - unitBallVolume n| ≤ δ →
          pghEDist (EBall p (1 / 16)) (EBall (0 : 𝔼 n) (1 / 16))
            (EBall.center p (by norm_num)) (EBall.center 0 (by norm_num)) < ENNReal.ofReal ε :=
  RicciGeometry.theorem_16_18_gh_sixteenth n hε

end VolumeConeT2

section Corollary1619

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

universe u

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Catalogue entry 16.14 (Almost Euclidean balls at all small scales): pointed version. -/
theorem _root_.Challenge.L16.corollary_16_19 (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-δ) →
        ∀ p : M, pghEDist (EBall p 1) (EBall (0 : 𝔼 n) 1) (EBall.center p one_pos)
            (EBall.center 0 one_pos) < ENNReal.ofReal δ →
        ∀ (x : M) (r : ℝ) (hr : 0 < r),
          closure (eball x (ENNReal.ofReal r)) ⊆ eball p (ENNReal.ofReal (1 / 2)) →
          pghEDist (EBall x r) (EBall (0 : 𝔼 n) r) (EBall.center x hr) (EBall.center 0 hr) <
            ENNReal.ofReal (ε * r) :=
  RicciGeometry.corollary_16_19 n hε

/-- Catalogue entry 16.14 (Almost Euclidean balls at all small scales): unpointed version. -/
theorem _root_.Challenge.L16.corollary_16_19_unpointed (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-δ) →
        ∀ p : M, pghEDist (EBall p 1) (EBall (0 : 𝔼 n) 1) (EBall.center p one_pos)
            (EBall.center 0 one_pos) < ENNReal.ofReal δ →
        ∀ (x : M) (r : ℝ), 0 < r →
          closure (eball x (ENNReal.ofReal r)) ⊆ eball p (ENNReal.ofReal (1 / 2)) →
          ReifenbergCheegerColding.ghEDist (EBall x r) (EBall (0 : 𝔼 n) r) <
            ENNReal.ofReal (ε * r) :=
  RicciGeometry.corollary_16_19_unpointed n hε

end Corollary1619

section Corollary1620

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal

universe u v v' w

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]

/-- Catalogue entry 16.15 (Euclidean tangent cones). -/
theorem _root_.Challenge.L16.corollary_16_20 (hRic : ∀ i, RicciGE n (M i) (-1)) (p : ∀ i, M i)
    {X : Type w} [MetricSpace X] [ProperSpace X] {x : X}
    (hconv : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x) (x' : X)
    {Y₀ : Type v'} [MetricSpace Y₀] [ProperSpace Y₀] {y₀ : Y₀} (h₀ : IsTangentCone X x' Y₀ y₀)
    (e₀ : Nonempty (Y₀ ≃ᵢ 𝔼 n)) :
    ∀ (Y : Type v) [MetricSpace Y] [ProperSpace Y] (y : Y), IsTangentCone X x' Y y →
      Nonempty (Y ≃ᵢ 𝔼 n) :=
  RicciGeometry.corollary_16_20 hRic p hconv x' h₀ e₀

end Corollary1620

section Corollary1621

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u w

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Catalogue entry 16.16 (Volume convergence for Ricci limits): noncollapsed case. -/
theorem _root_.Challenge.L16.corollary_16_21 {n : ℕ}
    {M : ℕ → Type u}
    [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
    [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
    [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n)
      (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
    [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
    (hRic : ∀ i, RicciGE n (M i) (-1)) (p : ∀ i, M i)
    (hv : ∃ v > 0, ∀ i, v ≤ (notesVolume n (M i) (eball (p i) (ENNReal.ofReal 1))).toReal)
    [∀ i, MeasurableSpace (PointedComponent n (p i))] [∀ i, BorelSpace (PointedComponent n (p i))]
    {X : Type w} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] {x : X}
    (hconv : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x) :
    ∃ _ : IsLocallyFiniteMeasure (hausdorffMeasureNotes (n : ℝ) : Measure X),
      PointedMeasuredGHConverges (fun i ↦ PointedComponent.base n (p i))
        (fun i ↦ (hausdorffMeasureNotes (n : ℝ) : Measure (PointedComponent n (p i))))
        x (hausdorffMeasureNotes (n : ℝ)) :=
  RicciGeometry.corollary_16_21 hRic p hv hconv

end Corollary1621

section Corollary1621Collapsed

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u w

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Catalogue entry 16.16 (Volume convergence for Ricci limits): collapsed case. -/
theorem _root_.Challenge.L16.corollary_16_21_collapsed {n : ℕ} {M : ℕ → Type u}
    [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
    [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
    [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
    [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
    (hRic : ∀ i, RicciGE n (M i) (-1)) (p : ∀ i, M i)
    (hv : ¬ ∃ v > 0, ∀ i, v ≤ (notesVolume n (M i) (eball (p i) (ENNReal.ofReal 1))).toReal)
    {X : Type w} [MetricSpace X] [ProperSpace X] {x : X}
    (hconv : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x) :
    dimH (univ : Set X) ≤ ((n - 1 : ℕ) : ℝ≥0∞) :=
  RicciGeometry.corollary_16_21_collapsed hRic p hv hconv

end Corollary1621Collapsed

end RicciGeometry
