import RicciGeometry.Splitting.Thm171
import RicciGeometry.Splitting.Lemma172
import RicciGeometry.Splitting.Lemma173
import RicciGeometry.Liouville.Lemma174

/-!
# Challenge, Lecture 17: The proof of the almost splitting theorem

Each theorem below is stated with `sorry`; `Solution/L17.lean` states the same theorems and proves them
from the library. Each statement is the statement of the cited library declaration, with its section
variables.
-/

set_option autoImplicit false

namespace RicciGeometry

section Theorem171

open Bundle Manifold Set Filter Function Metric MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal NNReal
open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

/-- Catalogue entry 17.1 (From splitting maps to splitting spaces). -/
theorem _root_.Challenge.L17.theorem_17_1 (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
        [CompleteSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-((n : ℝ) - 1)) →
        ∀ (k : ℕ) (p : M) (u : Fin k → M → ℝ), IsSplittingMap n μ k δ 16 p u →
          ∃ (Z : Type u) (_ : MetricSpace Z), CompleteSpace Z ∧ IsLengthSpace Z ∧ ∃ z : Z,
            pghEDist (EBall p 1) (EBall (WithLp.toLp 2 (z, (0 : 𝔼 k))) 1)
              (EBall.center p one_pos) (EBall.center _ one_pos) < ENNReal.ofReal ε :=
  sorry

end Theorem171

section Lemmas172And173

open Bundle Manifold Set Filter Function Metric MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

/-- Catalogue entry 17.2 (Almost Pythagorean theorem). -/
theorem _root_.Challenge.L17.lemma_17_2 (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
        [CompleteSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-((n : ℝ) - 1)) →
        ∀ (k : ℕ) (p : M) (u : Fin k → M → ℝ), IsSplittingMap n μ k δ 16 p u →
        ∀ x ∈ eball p (ENNReal.ofReal 2), ∀ z ∈ eball p (ENNReal.ofReal 2),
        ∀ w ∈ eball p (ENNReal.ofReal 2),
          ‖(WithLp.toLp 2 (fun i ↦ u i x) : 𝔼 k) - WithLp.toLp 2 (fun i ↦ u i z)‖ ≤ δ →
          |‖(WithLp.toLp 2 (fun i ↦ u i z) : 𝔼 k) - WithLp.toLp 2 (fun i ↦ u i w)‖ -
            (edist z w).toReal| ≤ δ →
          |(edist x z).toReal ^ 2 + (edist z w).toReal ^ 2 - (edist x w).toReal ^ 2| ≤ η :=
  sorry

/-- Catalogue entry 17.3 (Points realizing a prescribed value of a splitting map). -/
theorem _root_.Challenge.L17.lemma_17_3 (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
        [CompleteSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-((n : ℝ) - 1)) →
        ∀ (k : ℕ) (p : M) (u : Fin k → M → ℝ), IsSplittingMap n μ k δ 16 p u →
        ∀ x ∈ eball p (ENNReal.ofReal 2), ∀ v : 𝔼 k,
          ‖v - WithLp.toLp 2 (fun i ↦ u i x)‖ ≤ 4 →
          ∃ y ∈ eball p (ENNReal.ofReal 8),
            |‖(WithLp.toLp 2 (fun i ↦ u i x) : 𝔼 k) - WithLp.toLp 2 (fun i ↦ u i y)‖ -
              (edist x y).toReal| ≤ ε ∧
            ‖(WithLp.toLp 2 (fun i ↦ u i y) : 𝔼 k) - v‖ ≤ ε :=
  sorry

end Lemmas172And173

section Lemma174

open Set Metric MeasureTheory Measure Bundle Manifold IntermediateCurvature
open scoped ENNReal Manifold ContDiff Topology
open scoped Liouville

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Catalogue entry 17.4 (Colding's integral estimate along geodesics). -/
theorem _root_.Challenge.L17.lemma_17_4 [SecondCountableTopology M] (hn : n ≠ 0) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f)
    {ℓ r t : ℝ} (hℓ : 0 < ℓ) (hr : 0 < r) (ht : t ∈ Icc 0 ℓ) :
    (liouvilleMeasure n μ (sphereBall n p (ENNReal.ofReal r)))⁻¹ *
        ∫⁻ w in sphereBall n p (ENNReal.ofReal r),
          ENNReal.ofReal |deriv (fun s ↦ f (w.geodesic s)) t -
            (f (w.geodesic ℓ) - f (w.geodesic 0)) / ℓ| ∂liouvilleMeasure n μ ≤
      ENNReal.ofReal (2 * ℓ) / μ (eball p (ENNReal.ofReal r)) *
        ∫⁻ y in eball p (ENNReal.ofReal (r + ℓ)), hessNormE (𝔼 n) f y ∂μ :=
  sorry

end Lemma174

end RicciGeometry
