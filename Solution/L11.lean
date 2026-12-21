import RicciGeometry.Splitting.CGEnds
import RicciGeometry.Splitting.CGRay
import RicciGeometry.Splitting.CheegerGromoll
import RicciGeometry.Splitting.CGBusemann
import RicciGeometry.Splitting.CGBusemannLaplacian
import RicciGeometry.Analysis.StrongMaxPrinciplePrinted
import RicciGeometry.Splitting.CGTheorem1215
import RicciGeometry.Splitting.CGCorollary1216Unconditional
import RicciGeometry.Splitting.CGCorollary1217
import RicciGeometry.Splitting.CGCorollary1217BUnconditional
import CatalogueBridges

/-!
# Solution, Lecture 11: The Cheeger–Gromoll splitting theorem

The theorems of `Challenge/L11.lean`, stated identically and proved from the library.
-/

set_option autoImplicit false

namespace RicciGeometry

section Ends

open Bundle Manifold Set Filter Function Metric TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace
open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

include n

/-- Catalogue entry 11.3(Two ends give a line). -/
theorem _root_.Challenge.L11.exists_isGeodesicLine_of_hasTwoEnds (h : HasTwoEnds M) :
    ∃ γ : ℝ → M, IsGeodesicLine (n := n) γ :=
  RicciGeometry.exists_isGeodesicLine_of_hasTwoEnds h

/-- Catalogue entry 11.10(No complete manifold with positive Ricci curvature and two ends). -/
theorem _root_.Challenge.L11.not_hasTwoEnds_of_ricci_pos (_hnc : ¬ CompactSpace M)
    (hpos : ∀ (p : M) (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p))
      (v : TangentSpace 𝓘(ℝ, 𝔼 n) p),
      v ≠ 0 → 0 < ∑ i, ⟪riemannCurvature p v (e i) (e i), v⟫) :
    ¬ HasTwoEnds M :=
  RicciGeometry.not_hasTwoEnds_of_ricci_pos _hnc hpos

end Ends

section Ray

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal
open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

section Riem

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

/-- Catalogue entry 11.2 (Rays and lines): a geodesic ray is a unit-speed isometric embedding of
`[0, ∞)`. -/
theorem _root_.Challenge.L11.IsGeodesicRay.edist_eq {γ : ℝ≥0 → M} (h : IsGeodesicRay (n := n) γ)
    (s t : ℝ≥0) :
    edist (γ s) (γ t) = ENNReal.ofReal |(s : ℝ) - t| :=
  RicciGeometry.IsGeodesicRay.edist_eq h s t

end Riem

end Ray

section CheegerGromoll

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace
open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

/-- Catalogue entry 11.4 (Cheeger–Gromoll splitting theorem): a line gives a gradient splitting. -/
theorem _root_.Challenge.L11.cheeger_gromoll (hRic : RicciGE n M 0) {γ : ℝ → M}
    (hγ : IsGeodesicLine (n := n) γ) :
    ∃ u : M → ℝ, CMDiff ∞ u ∧ IsGradientSplitting (n := n) u :=
  RicciGeometry.cheeger_gromoll hRic hγ

/-- Catalogue entry 11.4 (Cheeger–Gromoll splitting theorem): the splitting is an isometry
`M ≃ᵢ ℝ × u⁻¹(0)` (with the `ℓ²` product metric). -/
theorem _root_.Challenge.L11.cheeger_gromoll_isometryEquiv (hRic : RicciGE n M 0) {γ : ℝ → M}
    (hγ : IsGeodesicLine (n := n) γ) :
    ∃ u : M → ℝ, CMDiff ∞ u ∧ IsGradientSplitting (n := n) u ∧
      ∃ e : M ≃ᵢ WithLp 2 (ℝ × (u ⁻¹' {0})), (∀ x, (e x).fst = u x) ∧
        ∀ (t : ℝ) (x : u ⁻¹' {0}), e.symm (WithLp.toLp 2 (t, x)) = cgFlow n u t x :=
  RicciGeometry.cheeger_gromoll_isometryEquiv hRic hγ

end CheegerGromoll

namespace CatalogueBridges

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace
open IntermediateCurvature RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- Catalogue entry 11.4 (Cheeger–Gromoll splitting theorem): the splitting flow `Φ` is the same
flow that gives the isometry `M ≃ᵢ ℝ × u⁻¹(0)` (the composition lemma `cheeger_gromoll_same_flow`
of `verification/CatalogueBridges.lean`). -/
theorem _root_.Challenge.L11.cheeger_gromoll_same_flow
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
    [ConnectedSpace M] (hRic : RicciGE n M 0) {γ : ℝ → M} (hγ : IsGeodesicLine (n := n) γ) :
    ∃ u : M → ℝ, CMDiff ∞ u ∧ ∃ Φ : ℝ → M → M, IsGradientSplittingWith (n := n) u Φ ∧
      ∃ e : M ≃ᵢ WithLp 2 (ℝ × (u ⁻¹' {0})), (∀ x, (e x).fst = u x) ∧
        ∀ (t : ℝ) (x : u ⁻¹' {0}), e.symm (WithLp.toLp 2 (t, x)) = Φ t x :=
  RicciGeometry.CatalogueBridges.cheeger_gromoll_same_flow hRic hγ

end CatalogueBridges

section Busemann

open Filter Topology
open scoped NNReal

universe u

variable {X : Type u} [PseudoMetricSpace X] {γ : ℝ≥0 → X}

/-- Catalogue entry 11.5 (Properties of the approximating functions `b_t`): the bound. -/
theorem _root_.Challenge.L11.abs_busemannApprox_le (hγ : IsRay γ) (t : ℝ≥0) (x : X) :
    |busemannApprox γ t x| ≤ dist x (γ 0) :=
  RicciGeometry.abs_busemannApprox_le hγ t x

/-- Catalogue entry 11.5 (Properties of the approximating functions `b_t`): the Lipschitz bound. -/
theorem _root_.Challenge.L11.lipschitzWith_busemannApprox (γ : ℝ≥0 → X) (t : ℝ≥0) :
    LipschitzWith 1 (busemannApprox γ t) :=
  RicciGeometry.lipschitzWith_busemannApprox γ t

/-- Catalogue entry 11.5 (Properties of the approximating functions `b_t`): monotonicity in `t`. -/
theorem _root_.Challenge.L11.antitone_busemannApprox (hγ : IsRay γ) (x : X) :
    Antitone fun t ↦ busemannApprox γ t x :=
  RicciGeometry.antitone_busemannApprox hγ x

/-- Catalogue entry 11.6 (Busemann function): `b_t` converges to the Busemann function. -/
theorem _root_.Challenge.L11.tendsto_busemann (hγ : IsRay γ) (x : X) :
    Tendsto (fun t ↦ busemannApprox γ t x) atTop (𝓝 (busemann γ x)) :=
  RicciGeometry.tendsto_busemann hγ x

/-- Catalogue entry 11.7 (Properties of Busemann functions): the Lipschitz bound. -/
theorem _root_.Challenge.L11.lipschitzWith_busemann (hγ : IsRay γ) : LipschitzWith 1 (busemann γ) :=
  RicciGeometry.lipschitzWith_busemann hγ

/-- Catalogue entry 11.7 (Properties of Busemann functions): the value along the ray. -/
theorem _root_.Challenge.L11.busemann_ray (hγ : IsRay γ) (s : ℝ≥0) : busemann γ (γ s) = -s :=
  RicciGeometry.busemann_ray hγ s

/-- Catalogue entry 11.7 (Properties of Busemann functions): locally uniform convergence of the
approximations. -/
theorem _root_.Challenge.L11.tendstoLocallyUniformly_busemann (hγ : IsRay γ) :
    TendstoLocallyUniformly (fun t ↦ busemannApprox γ t) (busemann γ) atTop :=
  RicciGeometry.tendstoLocallyUniformly_busemann hγ

end Busemann

section BusemannLaplacian

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace
open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

/-- Catalogue entry 11.8 (Laplacian of a Busemann function). -/
theorem _root_.Challenge.L11.busemann_laplacian_le [CompleteSpace M] [ConnectedSpace M]
    [MeasurableSpace M]
    [BorelSpace M] {k : ℝ} (hk : 0 ≤ k) (hRic : RicciGE n M (-(((n : ℝ) - 1) * k)))
    {μ : Measure M} (hμ : IsRiemannianVolume n M μ) {γ : ℝ≥0 → M}
    (hγ : IsGeodesicRay (n := n) γ) {φ : M → ℝ} (hφ : CMDiff ∞ φ) (hφc : HasCompactSupport φ)
    (hφ0 : ∀ x, 0 ≤ φ x) :
    ∫ x, busemann γ x * rlap (𝔼 n) φ x ∂μ ≤ ((n : ℝ) - 1) * √k * ∫ x, φ x ∂μ :=
  RicciGeometry.busemann_laplacian_le hk hRic hμ hγ hφ hφc hφ0

end BusemannLaplacian

section StrongMaximumPrinciple

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal NNReal
open IntermediateCurvature IntermediateCurvature.PDE

universe u

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- Catalogue entry 11.9 (Strong maximum principle). -/
theorem _root_.Challenge.L11.strong_maximum_principle (hμ : IsRiemannianVolume n M μ) {Ω : Set M}
    (hΩ : IsOpen Ω)
    (hΩc : IsConnected Ω) {u : M → ℝ}
    (hW : ∀ Ω' : Set M, IsOpen Ω' → IsCompact (closure Ω') → closure Ω' ⊆ Ω →
      MemW12On (n := n) μ Ω' u)
    (hcont : ContinuousOn u (closure Ω))
    (hsuper : ∀ φ : M → ℝ, CMDiff ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω → (∀ x, 0 ≤ φ x) →
      ∫ x, u x * rlap (𝔼 n) φ x ∂μ ≤ 0)
    (hu0 : ∀ x ∈ Ω, 0 ≤ u x) {x₀ : M} (hx₀ : x₀ ∈ Ω) (hux₀ : u x₀ = 0) :
    ∀ x ∈ Ω, u x = 0 :=
  RicciGeometry.strong_maximum_principle hμ hΩ hΩc hW hcont hsuper hu0 hx₀ hux₀

end StrongMaximumPrinciple

section UniversalCovers

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace
open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u v

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

/-- Catalogue entry 11.11 (Universal covers of compact manifolds with nonnegative Ricci curvature). -/
theorem _root_.Challenge.L11.theorem_12_15 [CompactSpace M] [ConnectedSpace M] (hRic : RicciGE n M 0)
    {M' : Type v} [EMetricSpace M'] [ChartedSpace (𝔼 n) M'] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M']
    [RiemannianBundle (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M'] [SimplyConnectedSpace M']
    {pr : M' → M} (hpr : IsRiemannianCover (n := n) pr) :
    RicciGE n M' 0 ∧
    ∃ d ≤ n, ∃ u : Fin d → M' → ℝ,
      (∀ i, CMDiff ∞ (u i)) ∧ (∀ i x, rhess (𝔼 n) (u i) x = 0) ∧
      (∀ i j x, ⟪rgrad (E := 𝔼 n) (u i) x, rgrad (E := 𝔼 n) (u j) x⟫ = if i = j then 1 else 0) ∧
      (∀ i, IsGradientSplitting (n := n) (u i)) ∧
      (∀ i (x : M') (a b : TangentSpace 𝓘(ℝ, 𝔼 n) x),
        riemannCurvature x a b (rgrad (E := 𝔼 n) (u i) x) = 0) ∧
      IsCompact {x : M' | ∀ i, u i x = 0} ∧
      ∃ e : M' ≃ᵢ WithLp 2 ({x : M' | ∀ i, u i x = 0} × 𝔼 d),
        ∀ x, (e x).snd = WithLp.toLp 2 (fun i ↦ u i x) :=
  RicciGeometry.theorem_12_15 hRic hpr

/-- Catalogue entry 11.12 (Contractible universal cover of a compact manifold with nonnegative Ricci
curvature). -/
theorem _root_.Challenge.L11.corollary_12_16_unconditional [CompactSpace M]
    [ConnectedSpace M] (hRic : RicciGE n M 0)
    {M' : Type v} [EMetricSpace M'] [ChartedSpace (𝔼 n) M'] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M']
    [RiemannianBundle (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M'] [ContractibleSpace M']
    {pr : M' → M} (hpr : IsRiemannianCover (n := n) pr) :
    (∃ u : Fin n → M' → ℝ, (∀ i, CMDiff ∞ (u i)) ∧
      (∀ i j x, ⟪rgrad (E := 𝔼 n) (u i) x, rgrad (E := 𝔼 n) (u j) x⟫ = if i = j then 1 else 0) ∧
      ∃ e : M' ≃ᵢ 𝔼 n, ∀ x, e x = WithLp.toLp 2 (fun i ↦ u i x)) ∧
    ∀ (x : M) (a b c : TangentSpace 𝓘(ℝ, 𝔼 n) x), riemannCurvature x a b c = 0 :=
  RicciGeometry.corollary_12_16_unconditional hRic hpr

end UniversalCovers

section PositiveRicciAtOnePoint

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace
open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

/-- Catalogue entry 11.13 (Positive Ricci curvature at one point): no line. -/
theorem _root_.Challenge.L11.corollary_12_17_a (hRic : RicciGE n M 0) (p : M)
    (hp : ∀ (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p))
      (v : TangentSpace 𝓘(ℝ, 𝔼 n) p),
      v ≠ 0 → 0 < ∑ i, ⟪riemannCurvature p v (e i) (e i), v⟫) :
    ¬ ∃ γ : ℝ → M, IsGeodesicLine (n := n) γ :=
  RicciGeometry.corollary_12_17_a hRic p hp

end PositiveRicciAtOnePoint

section FiniteFundamentalGroup

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace
open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

/-- Catalogue entry 11.13 (Positive Ricci curvature at one point): finite fundamental group. -/
theorem _root_.Challenge.L11.corollary_12_17_b_unconditional {n : ℕ} {M : Type u}
    [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompactSpace M] [ConnectedSpace M]
    (hRic : RicciGE n M 0) (p : M)
    (hp : ∀ (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p))
      (v : TangentSpace 𝓘(ℝ, 𝔼 n) p),
      v ≠ 0 → 0 < ∑ i, ⟪riemannCurvature p v (e i) (e i), v⟫) (x : M) :
    Finite (FundamentalGroup M x) :=
  RicciGeometry.corollary_12_17_b_unconditional hRic p hp x

end FiniteFundamentalGroup

end RicciGeometry
