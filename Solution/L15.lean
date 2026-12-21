import RicciGeometry.BV.RelativeIsoperimetric
import RicciGeometry.Analysis.GlobalSobolev
import RicciGeometry.Analysis.SobolevBall
import RicciGeometry.Analysis.SobolevExponent
import RicciGeometry.Analysis.SobolevDirichlet
import RicciGeometry.BV.PerimeterBall
import RicciGeometry.BV.SobolevIsoperimetric
import RicciGeometry.BV.SmallVolume
import RicciGeometry.Analysis.MoserW12

/-!
# Solution, Lecture 15: Isoperimetric and Sobolev inequalities, and Moser iteration

The theorems of `Challenge/L15.lean`, stated identically and proved from the library.
-/

set_option autoImplicit false

namespace RicciGeometry

section Isoperimetric

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- Catalogue entry 15.1 (Relative isoperimetric inequality). -/
theorem _root_.Challenge.L15.relative_isoperimetric [CompleteSpace M] [ConnectedSpace M]
    (hn : 2 ≤ n) {k : ℝ}
    (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) {R : ℝ} (hR : 0 < R) {E : Set M}
    (hE : MeasurableSet E) (hP : perimeterIn n μ E (eball p (ENNReal.ofReal R)) < ⊤) :
    min (μ.real (E ∩ eball p (ENNReal.ofReal R))) (μ.real (eball p (ENNReal.ofReal R) \ E))
        ^ (((n : ℝ) - 1) / n) ≤
      relIsoConst n (k * R ^ 2) * R *
        (perimeterIn n μ E (eball p (ENNReal.ofReal R))).toReal /
          μ.real (eball p (ENNReal.ofReal R)) ^ ((1 : ℝ) / n) :=
  RicciGeometry.relative_isoperimetric hn hk hRic hμ p hR hE hP

/-- Catalogue entry 15.2 (A lower bound for the perimeter). -/
theorem _root_.Challenge.L15.relative_isoperimetric_lower [CompleteSpace M] [ConnectedSpace M]
    (hn : 2 ≤ n) {k : ℝ}
    (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {D v : ℝ} (p : M) {R : ℝ} (hR : 0 < R) (hRD : R ≤ D)
    (hv : 0 < v) (hvol : ENNReal.ofReal v ≤ μ (eball p (ENNReal.ofReal R))) {E : Set M}
    (hE : MeasurableSet E) (hP : perimeterIn n μ E (eball p (ENNReal.ofReal R)) < ⊤) :
    relIsoLowerConst n k D v *
        min (μ.real (E ∩ eball p (ENNReal.ofReal R))) (μ.real (eball p (ENNReal.ofReal R) \ E))
          ^ (((n : ℝ) - 1) / n) ≤
      (perimeterIn n μ E (eball p (ENNReal.ofReal R))).toReal :=
  RicciGeometry.relative_isoperimetric_lower hn hk hRic hμ p hR hRD hv hvol hE hP

/-- Catalogue entry 15.6 (Sobolev inequality for functions supported in a ball). -/
theorem _root_.Challenge.L15.sobolev_dirichlet [CompleteSpace M] [ConnectedSpace M] (hn : 2 ≤ n)
    {k : ℝ}
    (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) (hy : ∃ y : M, edist p y = ENNReal.ofReal (3 / 2))
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ u) (hus : HasCompactSupport u)
    (hsupp : tsupport u ⊆ eball p 1) :
    (⨍ x in eball p 1, |u x| ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ) ^ (((n : ℝ) - 1) / n) ≤
      dirichletSobConst n k * ⨍ x in eball p 1, ‖rgrad (E := 𝔼 n) u x‖ ∂μ :=
  RicciGeometry.sobolev_dirichlet hn hk hRic hμ p hy hu hus hsupp

/-- Catalogue entry 15.7 (Scaling of the Sobolev inequality on balls). -/
theorem _root_.Challenge.L15.sobolev_dirichlet_of_annulus [CompleteSpace M] [ConnectedSpace M]
    (hn : 2 ≤ n) {k : ℝ}
    (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) {R : ℝ} (hR : 0 < R)
    (hy : ∃ y : M, edist p y = ENNReal.ofReal (3 * R / 2))
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ u) (hus : HasCompactSupport u)
    (hsupp : tsupport u ⊆ eball p (ENNReal.ofReal R)) :
    (⨍ x in eball p (ENNReal.ofReal R), |u x| ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ)
        ^ (((n : ℝ) - 1) / n) ≤
      dirichletSobConst n (k * R ^ 2) * R *
        ⨍ x in eball p (ENNReal.ofReal R), ‖rgrad (E := 𝔼 n) u x‖ ∂μ :=
  RicciGeometry.sobolev_dirichlet_of_annulus hn hk hRic hμ p hR hy hu hus hsupp

/-- Catalogue entry 15.8 (Perimeter of a set inside a ball). -/
theorem _root_.Challenge.L15.perimeter_ge_of_subset_ball [CompleteSpace M] [ConnectedSpace M]
    (hn : 2 ≤ n) {k : ℝ}
    (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) (hy : ∃ y : M, edist p y = ENNReal.ofReal (3 / 2))
    {E : Set M} (hEB : E ⊆ eball p 1) (hE : HasFinitePerimeter n μ E) :
    (dirichletSobConst n k)⁻¹ * μ.real (eball p 1) ^ ((1 : ℝ) / n) *
        μ.real E ^ (((n : ℝ) - 1) / n) ≤ (perimeter n μ E).toReal :=
  RicciGeometry.perimeter_ge_of_subset_ball hn hk hRic hμ p hy hEB hE

/-- Catalogue entry 15.10 (Isoperimetric inequality for small volumes). -/
theorem _root_.Challenge.L15.isoperimetric_small_volume [CompleteSpace M] [ConnectedSpace M]
    (hn : 2 ≤ n) {k : ℝ}
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {v : ℝ} (hv : 0 < v) (hvol : ∀ x : M, ENNReal.ofReal v ≤ μ (eball x 1))
    {E : Set M} (hE : HasFinitePerimeter n μ E) (hEv : μ.real E ≤ v / 2) :
    smallIsoConst n k * v ^ ((1 : ℝ) / n) * μ.real E ^ (((n : ℝ) - 1) / n) ≤
      (perimeter n μ E).toReal :=
  RicciGeometry.isoperimetric_small_volume hn hRic hμ hv hvol hE hEv

end Isoperimetric

section GlobalSobolev

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature
open scoped ENNReal Manifold ContDiff

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- Catalogue entry 15.3 (Global Sobolev inequality). -/
theorem _root_.Challenge.L15.global_sobolev [CompleteSpace M] [ConnectedSpace M] (hn : 2 ≤ n)
    {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {v : ℝ} (hv : 0 < v) (hvol : ∀ x : M, ENNReal.ofReal v ≤ μ (eball x 1))
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ u) (hus : HasCompactSupport u) :
    (∫ x, |u x| ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ) ^ (((n : ℝ) - 1) / n) ≤
      globalSobConst n k v * (∫ x, ‖rgrad (E := 𝔼 n) u x‖ ∂μ + ∫ x, |u x| ∂μ) :=
  RicciGeometry.global_sobolev hn hk hRic hμ hv hvol hu hus

/-- Catalogue entry 15.4 (Sobolev inequality on balls). -/
theorem _root_.Challenge.L15.sobolev_ball_of_contMDiffOn [CompleteSpace M] [ConnectedSpace M]
    (hn : 2 ≤ n) {k : ℝ}
    (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) {R : ℝ} (hR : 0 < R) {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ u (eball p (ENNReal.ofReal R)))
    (hui : IntegrableOn u (eball p (ENNReal.ofReal R)) μ)
    (hgi : IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) u x‖) (eball p (ENNReal.ofReal R)) μ) :
    IntegrableOn (fun x ↦ |u x| ^ ((n : ℝ) / ((n : ℝ) - 1))) (eball p (ENNReal.ofReal R)) μ ∧
      (∫ x in eball p (ENNReal.ofReal R), |u x| ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ)
          ^ (((n : ℝ) - 1) / n) ≤
        sobPoincConst n (k * R ^ 2) * R / μ.real (eball p (ENNReal.ofReal R)) ^ ((1 : ℝ) / n) *
            ∫ x in eball p (ENNReal.ofReal R), ‖rgrad (E := 𝔼 n) u x‖ ∂μ +
          1 / μ.real (eball p (ENNReal.ofReal R)) ^ ((1 : ℝ) / n) *
            ∫ x in eball p (ENNReal.ofReal R), |u x| ∂μ :=
  RicciGeometry.sobolev_ball_of_contMDiffOn hn hk hRic hμ p hR hu hui hgi

end GlobalSobolev

section SobolevExponent

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- Catalogue entry 15.5 (From the `L¹` to the `Lᵖ` Sobolev inequality). -/
theorem _root_.Challenge.L15.sobolev_p_of_sobolev_one [ConnectedSpace M] (hn : 2 ≤ n)
    {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h1 : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      (∫ x, |f x| ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ) ^ (((n : ℝ) - 1) / n) ≤
        A * ∫ x, ‖rgrad (E := 𝔼 n) f x‖ ∂μ + B * ∫ x, |f x| ∂μ)
    {p : ℝ} (hp : 1 < p) (hpn : p < n)
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ f) (hfs : HasCompactSupport f) :
    (∫ x, |f x| ^ (n * p / (n - p)) ∂μ) ^ ((n - p) / (n * p)) ≤
      A * (p * (n - 1) / (n - p)) * (∫ x, ‖rgrad (E := 𝔼 n) f x‖ ^ p ∂μ) ^ (1 / p) +
        B * (∫ x, |f x| ^ p ∂μ) ^ (1 / p) :=
  RicciGeometry.sobolev_p_of_sobolev_one hn hμ hA hB h1 hp hpn hf hfs

end SobolevExponent

section SobolevIsoperimetric

open Set MeasureTheory Manifold Bundle IntermediateCurvature
open scoped ENNReal NNReal Manifold ContDiff Topology

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- Catalogue entry 15.9 (Isoperimetric and Sobolev inequalities). -/
theorem _root_.Challenge.L15.sobolev_iff_isoperimetric [ConnectedSpace M] (hn : 2 ≤ n)
    {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {C : ℝ} (hC : 0 < C) :
    (∀ f : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
        (∫ x, |f x| ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ) ^ (((n : ℝ) - 1) / n) ≤
          C * ∫ x, ‖rgrad (E := 𝔼 n) f x‖ ∂μ) ↔
      (∀ E : Set M, HasFinitePerimeter n μ E → IsCompact (closure E) →
        C⁻¹ * μ.real E ^ (((n : ℝ) - 1) / n) ≤ (perimeter n μ E).toReal) :=
  RicciGeometry.sobolev_iff_isoperimetric hn hμ hC

end SobolevIsoperimetric

section Moser

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff RealInnerProductSpace Topology
open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- Catalogue entry 15.11 (Moser iteration: sup bound for subsolutions). -/
theorem _root_.Challenge.L15.le_moser_W12 [CompleteSpace M] [ConnectedSpace M] (hn : 1 ≤ n)
    {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {p : M} {R : ℝ} (hR : 0 < R) {A B : ℝ} (hA : -A ≤ k * R ^ 2) {u : M → ℝ}
    (hu : MemW12On (n := n) μ (eball p (ENNReal.ofReal R)) u)
    (hu0 : ∀ᵐ x ∂(μ.restrict (eball p (ENNReal.ofReal R))), 0 ≤ u x)
    {lam : ℝ} (hlam : 0 ≤ lam) (hB : lam * R ^ 2 ≤ B)
    (hsub : IsWeakSubsolution (n := n) μ (eball p (ENNReal.ofReal R)) u lam)
    {θ : ℝ} (hθ : 0 < θ) :
    eLpNorm u ∞ (μ.restrict (eball p (ENNReal.ofReal (R / 2)))) ≤
      ENNReal.ofReal (moserThetaGlobalConst n θ A B) *
        (μ (eball p (ENNReal.ofReal R)))⁻¹ ^ (1 / θ) *
          eLpNorm u (ENNReal.ofReal θ) (μ.restrict (eball p (ENNReal.ofReal R))) :=
  RicciGeometry.le_moser_W12 hn hk hRic hμ hR hA hu hu0 hlam hB hsub hθ

end Moser

end RicciGeometry
