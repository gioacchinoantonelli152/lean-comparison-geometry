import RicciGeometry.Splitting.CGLemma51
import RicciGeometry.Splitting.CGLemma52
import RicciGeometry.Splitting.CGProduct
import RicciGeometry.HodgeAnalysis.HodgeTheorem
import RicciGeometry.Covering.FirstCohomology
import RicciGeometry.Splitting.BettiOne
import RicciGeometry.Splitting.Exercise54
import RicciGeometry.Bochner.Lichnerowicz
import RicciGeometry.Poisson.ClosedPoissonLambda
import RicciGeometry.Bochner.Obata
import RicciGeometry.Bochner.ObataHessian
import RicciGeometry.CurvatureOperator.Frames
import RicciGeometry.Forms.WeitzAlgebra
import RicciGeometry.CurvatureOperator.CurvOp
import RicciGeometry.CurvatureOperator.SoMap
import RicciGeometry.CurvatureOperator.PetersenWink
import RicciGeometry.Spectral.Gromov
import RicciGeometry.Spectral.RicciBoundCompact
import RicciGeometry.Spectral.MinMaxBasic
import RicciGeometry.Bochner.Killing

set_option autoImplicit false

section
namespace RicciGeometry
open Bundle Manifold Set Function
open scoped Manifold ContDiff Topology RealInnerProductSpace
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 4.1 (Harmonic functions with unit gradient on Euclidean space): `RicciGeometry.lemma_5_1`. -/
theorem _root_.Challenge.L04.lemma_5_1
    {n : ℕ} {u : (𝔼 n) → ℝ} (hu : ContDiff ℝ ∞ u)
    (hΔ : ∀ x, rlap (𝔼 n) (M := 𝔼 n) u x = 0)
    (hg : ∀ x, ‖rgrad (E := 𝔼 n) (M := 𝔼 n) u x‖ ^ 2 = 1) :
    ∃ (a : 𝔼 n) (c : ℝ), ∀ x, u x = ⟪a, x⟫ + c :=
  RicciGeometry.lemma_5_1 hu hΔ hg
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 4.2 (Splitting from a harmonic function of unit gradient): `RicciGeometry.lemma_5_2`. -/
theorem _root_.Challenge.L04.lemma_5_2
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
    (hRic : RicciGE n M 0) {u : M → ℝ}
    (hu : CMDiff ∞ u) (hΔ : ∀ x, rlap (𝔼 n) u x = 0)
    (hg : ∀ x, ‖rgrad (E := 𝔼 n) u x‖ ^ 2 = 1) :
    (∀ x, hsNormSq (rhess (𝔼 n) u x) = 0) ∧ (∀ x, rhess (𝔼 n) u x = 0) ∧ IsGradientSplitting (n := n) u :=
  RicciGeometry.lemma_5_2 hRic hu hΔ hg
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 4.2 (Splitting from a harmonic function of unit gradient): `RicciGeometry.cg_exists_isometryEquiv`. -/
theorem _root_.Challenge.L04.cg_exists_isometryEquiv
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] {u : M → ℝ}
    (hRic : RicciGE n M 0) (hu : CMDiff ∞ u) (hΔ : ∀ x, rlap (𝔼 n) u x = 0)
    (hg : ∀ x, ‖rgrad (E := 𝔼 n) u x‖ ^ 2 = 1) :
    ∃ e : M ≃ᵢ WithLp 2 (ℝ × (u ⁻¹' {0})), (∀ x, (e x).fst = u x) ∧
      ∀ (t : ℝ) (x : u ⁻¹' {0}), e.symm (WithLp.toLp 2 (t, x)) = cgFlow n u t x :=
  RicciGeometry.cg_exists_isometryEquiv hRic hu hΔ hg
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 4.3 (Ricci curvature and the first Betti number): `RicciGeometry.theorem_5_3_a_deRham`. -/
theorem _root_.Challenge.L04.theorem_5_3_a_deRham
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [CompactSpace M] [ConnectedSpace M]
    (hRic : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, 𝔼 n) x), v ≠ 0 →
      0 < (curvTensor (E := 𝔼 n) x).ricci v v) :
    ∀ c₁ c₂ : ↥(deRhamSucc (𝔼 n) M 0), c₁ = c₂ :=
  RicciGeometry.theorem_5_3_a_deRham hRic
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 4.3 (Ricci curvature and the first Betti number): `RicciGeometry.theorem_5_3_b_deRham`. -/
theorem _root_.Challenge.L04.theorem_5_3_b_deRham
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [CompactSpace M] [ConnectedSpace M]
    (hRic : RicciGE n M 0) :
    bettiNumber (𝔼 n) M 1 ≤ (n : Cardinal) :=
  RicciGeometry.theorem_5_3_b_deRham hRic
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 4.3 (Ricci curvature and the first Betti number): `RicciGeometry.theorem_5_3_a`. -/
theorem _root_.Challenge.L04.theorem_5_3_a
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    [CompactSpace M] [ConnectedSpace M]
    (hRic : ∀ (x : M) (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x))
      (v : TangentSpace 𝓘(ℝ, 𝔼 n) x), v ≠ 0 → 0 < ∑ i, ⟪riemannCurvature x v (e i) (e i), v⟫)
    (x : M) :
    Subsingleton (H1Hom M x) :=
  RicciGeometry.theorem_5_3_a hRic x
end RicciGeometry
end

section
namespace RicciGeometry
universe u v
open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 4.3 (Ricci curvature and the first Betti number): `RicciGeometry.theorem_5_3_b`. -/
theorem _root_.Challenge.L04.theorem_5_3_b
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    [CompactSpace M] [ConnectedSpace M] (hRic : RicciGE n M 0) (x : M) :
    Module.rank ℝ (H1Hom M x) ≤ n :=
  RicciGeometry.theorem_5_3_b hRic x
end RicciGeometry
end

section
namespace RicciGeometry
universe u v
open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 4.4 (Splitting of the universal cover): `RicciGeometry.exercise_5_4`. -/
theorem _root_.Challenge.L04.exercise_5_4
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    [CompactSpace M] [ConnectedSpace M] (hRic : RicciGE n M 0)
    {M' : Type v} [EMetricSpace M'] [ChartedSpace (𝔼 n) M'] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M']
    [RiemannianBundle (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M'] [SimplyConnectedSpace M'] {pr : M' → M}
    (hpr : IsRiemannianCover (n := n) pr) (x : M) (k : ℕ)
    (hk : Module.rank ℝ (H1Hom M x) = k) :
    ∃ (N : Type v) (_ : EMetricSpace N), Nonempty (M' ≃ᵢ WithLp 2 ((𝔼 k) × N)) :=
  RicciGeometry.exercise_5_4 hRic hpr x k hk
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 4.5 (Vanishing of cohomology under positive curvature term): `RicciGeometry.theorem_5_5_deRham`. -/
theorem _root_.Challenge.L04.theorem_5_5_deRham
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [CompactSpace M] [ConnectedSpace M]
    (p : ℕ)
    (hpos : ∀ (x : M) (a : FormAt (𝔼 n) (p + 1) x), a ≠ 0 → 0 < formInner (weitz (p + 1) a) a) :
    ∀ c₁ c₂ : ↥(deRhamSucc (𝔼 n) M p), c₁ = c₂ :=
  RicciGeometry.theorem_5_5_deRham p hpos
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 4.5 (Vanishing of cohomology under positive curvature term): `RicciGeometry.theorem_5_5_constSect`. -/
theorem _root_.Challenge.L04.theorem_5_5_constSect
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [CompactSpace M] [ConnectedSpace M]
    {k : ℝ} (hk0 : 0 < k)
    (hk : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, 𝔼 n) x), ‖v‖ = 1 → ‖w‖ = 1 →
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v w = 0 → sect x v w = k)
    (p : ℕ) (hp : p + 1 ≤ n - 1) :
    ∀ c₁ c₂ : ↥(deRhamSucc (𝔼 n) M p), c₁ = c₂ :=
  RicciGeometry.theorem_5_5_constSect hk0 hk p hp
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 4.6 (Lichnerowicz eigenvalue estimate and Obata rigidity): `RicciGeometry.lichnerowicz`. -/
theorem _root_.Challenge.L04.lichnerowicz
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompactSpace M] [ConnectedSpace M]
    (hn : 2 ≤ n) {k : ℝ} (_hk : 0 < k)
    (hRic : RicciGE n M ((n - 1 : ℝ) * k)) {f : M → ℝ} {lam : ℝ} (hf : CMDiff ∞ f)
    (hlamf : ∀ x, rlap (𝔼 n) f x = -lam * f x) (hnc : ∃ x y, f x ≠ f y) :
    (n : ℝ) * k ≤ lam :=
  RicciGeometry.lichnerowicz hn _hk hRic hf hlamf hnc
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 4.6 (Lichnerowicz eigenvalue estimate and Obata rigidity): `RicciGeometry.lichnerowicz_lambda_one_unconditional`. -/
theorem _root_.Challenge.L04.lichnerowicz_lambda_one_unconditional
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [ConnectedSpace M] (hn : 2 ≤ n) {k : ℝ} (hk : 0 < k)
    (hRic : RicciGE n M ((n - 1 : ℝ) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) :
    (n : ℝ) * k ≤ minMaxEigenvalue n M μ 1 :=
  RicciGeometry.lichnerowicz_lambda_one_unconditional hn hk hRic hμ
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal Real
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 4.6 (Lichnerowicz eigenvalue estimate and Obata rigidity): `RicciGeometry.obata`. -/
theorem _root_.Challenge.L04.obata
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompactSpace M] [ConnectedSpace M]
    (hn : 2 ≤ n) {k : ℝ} (hk : 0 < k) (hRic : RicciGE n M ((n - 1 : ℝ) * k))
    {f : M → ℝ} (hf : CMDiff ∞ f) (hlamf : ∀ x, rlap (𝔼 n) f x = -((n : ℝ) * k) * f x)
    (hnc : ∃ x y, f x ≠ f y) :
    ∃ F : M → 𝔼 (n + 1), IsRoundSphereIsometry n k F :=
  RicciGeometry.obata hn hk hRic hf hlamf hnc
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 4.6 (Lichnerowicz eigenvalue estimate and Obata rigidity): `RicciGeometry.obata_hessian`. -/
theorem _root_.Challenge.L04.obata_hessian
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompactSpace M] [ConnectedSpace M]
    (hn : 2 ≤ n) {k : ℝ} (hk : 0 < k)
    (hRic : RicciGE n M ((n - 1 : ℝ) * k)) {f : M → ℝ} (hf : CMDiff ∞ f)
    (hlamf : ∀ x, rlap (𝔼 n) f x = -((n : ℝ) * k) * f x) (hnc : ∃ x y, f x ≠ f y)
    (x : M) :
    rhess (𝔼 n) f x = (-k * f x) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
  RicciGeometry.obata_hessian hn hk hRic hf hlamf hnc x
end RicciGeometry
end

section
namespace RicciGeometry
open Module exteriorPower
open scoped RealInnerProductSpace
open IntermediateCurvature
/-- Catalogue entry 4.7 (The curvature term in the frame e^1,\dots,e^m and the intermediate curvature): `RicciGeometry.exercise_5_7_scal`. -/
theorem _root_.Challenge.L04.exercise_5_7_scal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : AlgCurvatureTensor E) {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E)
    (hs : (Finset.univ.filter fun a : Fin n ↦ a.val < n - 1).card = n - 1) :
    ⟪weitzenbockCurvature (n - 1) R (ιMulti ℝ (n - 1) (frame b _ hs)),
        ιMulti ℝ (n - 1) (frame b _ hs)⟫ +
      ∑ a : Fin n with a.val < n - 1, ⟪weitzenbockCurvature 1 R (ιMulti ℝ 1 ![b a]),
        ιMulti ℝ 1 ![b a]⟫ =
      ∑ i, R.ricci (b i) (b i) :=
  RicciGeometry.exercise_5_7_scal R b hs
end RicciGeometry
end

section
namespace RicciGeometry
open Module exteriorPower
open scoped RealInnerProductSpace
open IntermediateCurvature
/-- Catalogue entry 4.7 (The curvature term in the frame e^1,\dots,e^m and the intermediate curvature): `RicciGeometry.exercise_5_7_general`. -/
theorem _root_.Challenge.L04.exercise_5_7_general
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : AlgCurvatureTensor E) {n m : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E)
    (hs : (Finset.univ.filter fun a : Fin n ↦ a.val < m).card = m) :
    ⟪weitzenbockCurvature m R (ιMulti ℝ m (frame b _ hs)), ιMulti ℝ m (frame b _ hs)⟫ +
      ∑ a : Fin n with a.val < m, ⟪weitzenbockCurvature 1 R (ιMulti ℝ 1 ![b a]),
        ιMulti ℝ 1 ![b a]⟫ =
      2 * ∑ a : Fin n with a.val < m, ∑ c : Fin n with a < c, R.sect (b a) (b c) :=
  RicciGeometry.exercise_5_7_general R b hs
end RicciGeometry
end

section
namespace RicciGeometry
open Bundle Manifold Set Function
open scoped Manifold ContDiff RealInnerProductSpace
open IntermediateCurvature
/-- Catalogue entries 4.7, 4.10, 4.14 (The curvature term in the frame e^1,\dots,e^m and the intermediate curvature): `RicciGeometry.formToVec_weitz`. -/
theorem _root_.Challenge.L04.formToVec_weitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {p : ℕ} {x : M} (a : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) :
    formToVec (weitz p a) = weitzenbockCurvature p (curvTensor x) (formToVec a) :=
  RicciGeometry.formToVec_weitz a
end RicciGeometry
end

section
namespace RicciGeometry
open Module exteriorPower
open scoped RealInnerProductSpace
open IntermediateCurvature
/-- Catalogue entry 4.8 (The curvature operator): `RicciGeometry.exercise_5_8`. -/
-- binder order from source; verify
theorem _root_.Challenge.L04.exercise_5_8
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : AlgCurvatureTensor E) :
    (∀ T : ⋀[ℝ]^2 E →ₗ[ℝ] ⋀[ℝ]^2 E,
      (∀ X Y Z W : E, ⟪T (ιMulti ℝ 2 ![X, Y]), ιMulti ℝ 2 ![Z, W]⟫ = ⟪R X Y W, Z⟫) →
        T = R.curvOp) ∧
    R.curvOp.IsSymmetric ∧
    ∃ (Ξ : OrthonormalBasis (Fin ((finrank ℝ E).choose 2)) ℝ (⋀[ℝ]^2 E))
      (lam : Fin ((finrank ℝ E).choose 2) → ℝ),
      Monotone lam ∧ ∀ α, R.curvOp (Ξ α) = lam α • Ξ α :=
  RicciGeometry.exercise_5_8 R
end RicciGeometry
end

section
namespace IntermediateCurvature
namespace AlgCurvatureTensor
open Module exteriorPower
open scoped RealInnerProductSpace
open RicciGeometry
/-- Catalogue entry 4.8 (The curvature operator): `IntermediateCurvature.AlgCurvatureTensor.inner_curvOp_ιMulti`. -/
-- binder order from source; verify
theorem _root_.Challenge.L04.AlgCurvatureTensor.inner_curvOp_ιMulti
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : AlgCurvatureTensor E)
    (X Y Z W : E) :
    ⟪R.curvOp (ιMulti ℝ 2 ![X, Y]), ιMulti ℝ 2 ![Z, W]⟫ = ⟪R X Y W, Z⟫ :=
  IntermediateCurvature.AlgCurvatureTensor.inner_curvOp_ιMulti R X Y Z W
end AlgCurvatureTensor
end IntermediateCurvature
end

section
namespace RicciGeometry
open Module exteriorPower
open scoped RealInnerProductSpace
open IntermediateCurvature
/-- Catalogue entry 4.9 (\Lambda^2V\simeq\mathfrak{so}(V)): `RicciGeometry.exercise_5_9`. -/
-- binder order from source; verify
theorem _root_.Challenge.L04.exercise_5_9
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Function.Injective (soMap (E := E)) ∧
      Set.range (soMap (E := E)) = {A | ∀ x y : E, ⟪A x, y⟫ = -⟪x, A y⟫} :=
  RicciGeometry.exercise_5_9
end RicciGeometry
end

section
namespace RicciGeometry
open Module exteriorPower
open scoped RealInnerProductSpace
open IntermediateCurvature
/-- Catalogue entry 4.10 (The curvature term through the curvature operator): `RicciGeometry.proposition_5_10`. -/
theorem _root_.Challenge.L04.proposition_5_10
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : AlgCurvatureTensor E) {ι : Type*} [Fintype ι]
    (Ξ : OrthonormalBasis ι ℝ (⋀[ℝ]^2 E)) (lam : ι → ℝ) (hΞ : ∀ α, R.curvOp (Ξ α) = lam α • Ξ α)
    (p : ℕ) :
    weitzenbockCurvature p R =
        -∑ α, lam α • (wedgeDeriv p (soMap (Ξ α)) ∘ₗ wedgeDeriv p (soMap (Ξ α))) ∧
      ∀ w : ⋀[ℝ]^p E, ⟪weitzenbockCurvature p R w, w⟫ =
        ∑ α, lam α * ‖wedgeDeriv p (soMap (Ξ α)) w‖ ^ 2 :=
  RicciGeometry.proposition_5_10 R Ξ lam hΞ p
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 4.11 (Petersen–Wink vanishing theorem): `RicciGeometry.theorem_5_11_deRham`. -/
theorem _root_.Challenge.L04.theorem_5_11_deRham
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [CompactSpace M] [ConnectedSpace M]
    {p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n / 2)
    (hev : ∀ x : M, EigenvalueSumPos (curvTensor (E := 𝔼 n) x) (n - p)) :
    bettiNumber (𝔼 n) M p = 0 ∧ bettiNumber (𝔼 n) M (n - p) = 0 :=
  RicciGeometry.theorem_5_11_deRham hp hpn hev
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 4.12 (Betti numbers under \langle\mathcal R_p\omega,\omega\rangle\ge0): `RicciGeometry.exercise_5_12_deRham`. -/
theorem _root_.Challenge.L04.exercise_5_12_deRham
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [CompactSpace M] [ConnectedSpace M]
    (p : ℕ)
    (hR : ∀ (x : M) (a : FormAt (𝔼 n) (p + 1) x), 0 ≤ formInner (weitz (p + 1) a) a) :
    bettiNumber (𝔼 n) M (p + 1) ≤ (Nat.choose n (p + 1) : Cardinal) :=
  RicciGeometry.exercise_5_12_deRham p hR
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 4.13 (Total Betti number under nonnegative curvature term): `RicciGeometry.corollary_5_13_deRham`. -/
theorem _root_.Challenge.L04.corollary_5_13_deRham
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [CompactSpace M] [ConnectedSpace M]
    (hR : ∀ p : ℕ, 1 ≤ p → p ≤ n - 1 →
      ∀ (x : M) (a : FormAt (𝔼 n) p x), 0 ≤ formInner (weitz p a) a) :
    ∑ p ∈ Finset.range (n + 1), bettiNumber (𝔼 n) M p ≤ 2 ^ n :=
  RicciGeometry.corollary_5_13_deRham hR
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 4.13 (Total Betti number under nonnegative curvature term): `RicciGeometry.corollary_5_13_eq_deRham`. -/
theorem _root_.Challenge.L04.corollary_5_13_eq_deRham
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [CompactSpace M] [ConnectedSpace M]
    (hR : ∀ p : ℕ, 1 ≤ p → p ≤ n - 1 →
      ∀ (x : M) (a : FormAt (𝔼 n) p x), 0 ≤ formInner (weitz p a) a)
    (hsum : ∑ p ∈ Finset.range (n + 1), bettiNumber (𝔼 n) M p = 2 ^ n) :
    bettiNumber (𝔼 n) M 1 = n :=
  RicciGeometry.corollary_5_13_eq_deRham hR hsum
end RicciGeometry
end

section
namespace RicciGeometry
open Module exteriorPower
open scoped RealInnerProductSpace
open IntermediateCurvature
/-- Catalogue entry 4.14 (Nonnegative curvature operator): `RicciGeometry.note_5_14_pointwise`. -/
theorem _root_.Challenge.L04.note_5_14_pointwise
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : AlgCurvatureTensor E) (hR : ∀ ξ, 0 ≤ ⟪R.curvOp ξ, ξ⟫) (p : ℕ)
    (w : ⋀[ℝ]^p E) :
    0 ≤ ⟪weitzenbockCurvature p R w, w⟫ :=
  RicciGeometry.note_5_14_pointwise R hR p w
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Set Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 4.15 (Gromov's lower bound for eigenvalues): `RicciGeometry.gromov_eigenvalue_lower_bound`. -/
theorem _root_.Challenge.L04.gromov_eigenvalue_lower_bound
    (n : ℕ) (hn : 1 ≤ n) :
    Thm516One.{u} n :=
  RicciGeometry.gromov_eigenvalue_lower_bound n hn
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Set Filter Metric MeasureTheory Manifold Bundle VectorField FiberBundle IntermediateCurvature
open scoped ENNReal Manifold ContDiff Topology RealInnerProductSpace
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 4.15 (Gromov's lower bound for eigenvalues): `RicciGeometry.minMaxEigenvalue_zero_lt_one'`. -/
theorem _root_.Challenge.L04.minMaxEigenvalue_zero_lt_one'
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [ConnectedSpace M] [Nonempty M]
    (hn : 1 ≤ n) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) :
    minMaxEigenvalue n M μ 0 < minMaxEigenvalue n M μ 1 :=
  RicciGeometry.minMaxEigenvalue_zero_lt_one' hn hμ
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Set Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 4.15 (Gromov's lower bound for eigenvalues): `RicciGeometry.minMaxEigenvalue_zero`. -/
-- binder order from source; verify
theorem _root_.Challenge.L04.minMaxEigenvalue_zero
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [CompactSpace M]
    [Nonempty M] (hμ : IsRiemannianVolume n M μ) :
    minMaxEigenvalue n M μ 0 = 0 :=
  RicciGeometry.minMaxEigenvalue_zero hμ
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Set Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 4.15 (Gromov's lower bound for eigenvalues): `RicciGeometry.monotone_minMaxEigenvalue`. -/
-- binder order from source; verify
theorem _root_.Challenge.L04.monotone_minMaxEigenvalue
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    [CompactSpace M] [ConnectedSpace M] [Nonempty M]
    (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) :
    Monotone (minMaxEigenvalue n M μ) :=
  RicciGeometry.monotone_minMaxEigenvalue hn hμ
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 4.16 (Killing fields and the sign of the Ricci curvature): `RicciGeometry.killing_parallel_of_ricci_nonpos`. -/
theorem _root_.Challenge.L04.killing_parallel_of_ricci_nonpos
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [CompactSpace M] [ConnectedSpace M]
    {X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} (hX : CMDiff ∞ (T% X)) (hK : IsKillingField X)
    (hRic : ∀ (x : M) (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x))
      (v : TangentSpace 𝓘(ℝ, 𝔼 n) x), ∑ i, ⟪riemannCurvature x v (e i) (e i), v⟫ ≤ 0) :
    IsParallelField X :=
  RicciGeometry.killing_parallel_of_ricci_nonpos hX hK hRic
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 4.16 (Killing fields and the sign of the Ricci curvature): `RicciGeometry.killing_eq_zero_of_ricci_neg`. -/
theorem _root_.Challenge.L04.killing_eq_zero_of_ricci_neg
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [CompactSpace M] [ConnectedSpace M]
    {X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} (hX : CMDiff ∞ (T% X)) (hK : IsKillingField X)
    (hRic : ∀ (x : M) (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x))
      (v : TangentSpace 𝓘(ℝ, 𝔼 n) x), v ≠ 0 → ∑ i, ⟪riemannCurvature x v (e i) (e i), v⟫ < 0) :
    ∀ x, X x = 0 :=
  RicciGeometry.killing_eq_zero_of_ricci_neg hX hK hRic
end RicciGeometry
end

