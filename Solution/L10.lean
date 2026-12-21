import RicciGeometry.Analysis.ChengYauReadingA
import RicciGeometry.Analysis.Liouville
import RicciGeometry.Heat.LiYau
import RicciGeometry.Heat.LiYauHarnack
import RicciGeometry.Heat.GaussianLower
import RicciGeometry.HeatMinimal.Assembly
import RicciGeometry.HeatMinimal.Gaussian

/-!
# Solution, Lecture 10: Cheng–Yau gradient estimates, Harnack inequalities and the heat kernel

The theorems of `Challenge/L10.lean`, stated identically and proved from the library.
-/

set_option autoImplicit false

namespace RicciGeometry

section ChengYauAndLiouville

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal
open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- Catalogue entry 10.1 (General Cheng–Yau gradient estimate). -/
theorem _root_.Challenge.L10.chengYau_general_of_isComplete [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    (hn : 1 ≤ n) {k : ℝ} (hk : 0 ≤ k) {p : M} {R : ℝ} (hR : 0 < R)
    (hcpl : IsComplete (closedEBall p (ENNReal.ofReal (2 * R))))
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) (-(((n : ℝ) - 1) * k)))
    {K : ℝ → ℝ} (hK : ContDiffOn ℝ 1 K (Ici 0)) {u : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = K (u y))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y) {A B : ℝ}
    (hA : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), max (K (u y) / u y) 0 ≤ A)
    (hB : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), max (K (u y) / u y - deriv K (u y)) 0 ≤ B) :
    ∀ y ∈ eball p (ENNReal.ofReal R),
      ‖rgrad (E := 𝔼 n) (fun z ↦ Real.log (u z)) y‖ ≤ cyGenConst n * (1 / R + √k + √A + √B) :=
  RicciGeometry.chengYau_general_of_isComplete hn hk hR hcpl hRic hK hu hΔ hpos hA hB

/-- Catalogue entry 10.2 (Gradient estimate for positive eigenfunctions). -/
theorem _root_.Challenge.L10.gradient_estimate_eigen_general_of_isComplete
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    (hn : 1 ≤ n) {k : ℝ} (hk : 0 ≤ k) {p : M} {R : ℝ} (hR : 0 < R)
    (hcpl : IsComplete (closedEBall p (ENNReal.ofReal (2 * R))))
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) (-(((n : ℝ) - 1) * k)))
    {lam : ℝ} {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball p (ENNReal.ofReal (2 * R))))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = lam * u y) :
    ∀ y ∈ eball p (ENNReal.ofReal R),
      ‖rgrad (E := 𝔼 n) (fun z ↦ Real.log (u z)) y‖ ≤
        cyGenConst n * (1 / R + √k + √(max lam 0)) :=
  RicciGeometry.gradient_estimate_eigen_general_of_isComplete hn hk hR hcpl hRic hu hpos hΔ

/-- Catalogue entry 10.3 (Harnack inequality for positive harmonic functions). -/
theorem _root_.Challenge.L10.harnack_of_isComplete [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    (hn : 1 ≤ n) {k : ℝ} (hk : 0 ≤ k) {p : M} {R : ℝ} (hR : 0 < R)
    (hcpl : IsComplete (closedEBall p (ENNReal.ofReal (2 * R))))
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) (-(((n : ℝ) - 1) * k)))
    {u : M → ℝ} (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball p (ENNReal.ofReal (2 * R))))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y)
    (hharm : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = 0) :
    ∀ x ∈ closedEBall p (ENNReal.ofReal R), ∀ y ∈ closedEBall p (ENNReal.ofReal R),
      u x ≤ Real.exp (harnackConst n * (1 + R * √k)) * u y :=
  RicciGeometry.harnack_of_isComplete hn hk hR hcpl hRic hu hpos hharm

/-- Catalogue entry 10.4(Liouville theorem for positive eigenfunctions). -/
theorem _root_.Challenge.L10.liouville_eigen
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M] [CompleteSpace M]
    (hRic : RicciGE n M 0) {lam : ℝ} (hlam : 0 ≤ lam) {u : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x)
    (hΔ : ∀ x, rlap (𝔼 n) u x = -lam * u x) : ∃ c, ∀ x, u x = c :=
  RicciGeometry.liouville_eigen hRic hlam hu hpos hΔ

/-- Catalogue entry 10.5(Liouville theorem for harmonic functions with sublinear negative part). -/
theorem _root_.Challenge.L10.liouville_sublinear [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    [ConnectedSpace M]
    [CompleteSpace M] (hRic : RicciGE n M 0) {u : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u) (hharm : ∀ x, rlap (𝔼 n) u x = 0) {p : M}
    (hgrowth : Tendsto (fun R : ℝ ↦
      sSup ((fun x ↦ max (-u x) 0) '' closedEBall p (ENNReal.ofReal R)) / R) atTop (𝓝 0)) :
    ∃ c, ∀ x, u x = c :=
  RicciGeometry.liouville_sublinear hRic hu hharm hgrowth

end ChengYauAndLiouville

section LiYau

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal
open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [hRB : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- Catalogue entry 10.8 (Li–Yau gradient estimate, parabolic Harnack inequality and Gaussian heat
kernel bounds): the Li–Yau gradient estimate. -/
theorem _root_.Challenge.L10.li_yau [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
    (hRic : RicciGE n M 0)
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry u) (Ioi 0 ×ˢ univ))
    (hpos : ∀ t x, 0 < t → 0 < u t x)
    (hheat : ∀ t x, 0 < t → HasDerivAt (fun s ↦ u s x) (rlap (𝔼 n) (u t) x) t)
    {t : ℝ} (ht : 0 < t) (x : M) :
    ‖rgrad (E := 𝔼 n) (fun y ↦ Real.log (u t y)) x‖ ^ 2 -
        deriv (fun s ↦ Real.log (u s x)) t ≤ n / (2 * t) :=
  RicciGeometry.li_yau hRic hu hpos hheat ht x

/-- Catalogue entry 10.8 (Li–Yau gradient estimate, parabolic Harnack inequality and Gaussian heat
kernel bounds): the parabolic Harnack inequality. -/
theorem _root_.Challenge.L10.li_yau_harnack
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
    (hRic : RicciGE n M 0) {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry u) (Ioi 0 ×ˢ univ))
    (hpos : ∀ t x, 0 < t → 0 < u t x)
    (hheat : ∀ t x, 0 < t → HasDerivAt (fun s ↦ u s x) (rlap (𝔼 n) (u t) x) t)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (x y : M) :
    u s x ≤ u t y * (t / s) ^ ((n : ℝ) / 2) *
      Real.exp ((edist x y).toReal ^ 2 / (4 * (t - s))) :=
  RicciGeometry.li_yau_harnack hRic hu hpos hheat hs hst x y

end LiYau

section HeatMinimalGaussian

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M] {μ : Measure M}

/-- Catalogue entry 10.8 (Li–Yau gradient estimate, parabolic Harnack inequality and Gaussian heat
kernel bounds): the minimal heat kernel and its Gaussian bounds. -/
theorem _root_.Challenge.L10.li_yau_gaussian_minimal_holds (hn : 1 ≤ n) (hRic : RicciGE n M 0)
    (hμ : IsRiemannianVolume n M μ) :
    ∃ H : M → M → ℝ → ℝ, IsHeatKernel n μ H ∧
      (∀ H' : M → M → ℝ → ℝ, IsFundamentalSolution n μ H' → ∀ x y t, 0 < t → H x y t ≤ H' x y t) ∧
      ∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ (x y : M) {t : ℝ}, 0 < t →
        (lyGaussConst n ε)⁻¹ / √(ballVolume μ x (√t) * ballVolume μ y (√t)) *
            Real.exp (-(edist x y).toReal ^ 2 / ((4 - ε) * t)) ≤ H x y t ∧
          H x y t ≤ lyGaussConst n ε / √(ballVolume μ x (√t) * ballVolume μ y (√t)) *
            Real.exp (-(edist x y).toReal ^ 2 / ((4 + ε) * t)) :=
  RicciGeometry.li_yau_gaussian_minimal_holds hn hRic hμ

end HeatMinimalGaussian

section GaussianLower

set_option linter.unusedSectionVars false

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace Nat
open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

/-- Catalogue entry 10.8 (Li–Yau gradient estimate, parabolic Harnack inequality and Gaussian heat
kernel bounds): the Gaussian constant exceeds one. -/
theorem _root_.Challenge.L10.one_lt_lyGaussConst (n : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 < lyGaussConst n ε :=
  RicciGeometry.one_lt_lyGaussConst n hε0 hε1

/-- Catalogue entry 10.8 (Li–Yau gradient estimate, parabolic Harnack inequality and Gaussian heat
kernel bounds): the diagonal constant is positive. -/
theorem _root_.Challenge.L10.lyDiagConst_pos (n : ℕ) : 0 < lyDiagConst n :=
  RicciGeometry.lyDiagConst_pos n

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M] {μ : Measure M} {H : M → M → ℝ → ℝ}

/-- Catalogue entry 10.8 (Li–Yau gradient estimate, parabolic Harnack inequality and Gaussian heat
kernel bounds): two-sided Gaussian bounds for a heat kernel of unit mass. -/
theorem _root_.Challenge.L10.li_yau_gaussian (hn : 1 ≤ n) (hRic : RicciGE n M 0)
    (hμ : IsRiemannianVolume n M μ)
    (hH : IsHeatKernel n μ H) (hmass : ∀ y t, 0 < t → ∫ x, H x y t ∂μ = 1) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) (x y : M) {t : ℝ} (ht : 0 < t) :
    (lyGaussConst n ε)⁻¹ / √(ballVolume μ x (√t) * ballVolume μ y (√t)) *
        Real.exp (-(edist x y).toReal ^ 2 / ((4 - ε) * t)) ≤ H x y t ∧
      H x y t ≤ lyGaussConst n ε / √(ballVolume μ x (√t) * ballVolume μ y (√t)) *
        Real.exp (-(edist x y).toReal ^ 2 / ((4 + ε) * t)) :=
  RicciGeometry.li_yau_gaussian hn hRic hμ hH hmass hε0 hε1 x y ht

/-- Catalogue entry 10.8 (Li–Yau gradient estimate, parabolic Harnack inequality and Gaussian heat
kernel bounds): two-sided diagonal bounds for a heat kernel of unit mass. -/
theorem _root_.Challenge.L10.li_yau_diag (hn : 1 ≤ n) (hRic : RicciGE n M 0)
    (hμ : IsRiemannianVolume n M μ)
    (hH : IsHeatKernel n μ H) (hmass : ∀ y t, 0 < t → ∫ x, H x y t ∂μ = 1) (x : M) {t : ℝ}
    (ht : 0 < t) :
    (lyDiagConst n)⁻¹ / ballVolume μ x (√t) ≤ H x x t ∧
      H x x t ≤ lyDiagConst n / ballVolume μ x (√t) :=
  RicciGeometry.li_yau_diag hn hRic hμ hH hmass x ht

end GaussianLower

section HeatKernelExistence

open Set MeasureTheory Manifold Bundle Filter Metric Function
open scoped ENNReal Manifold ContDiff Topology
open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

/-- Catalogue entry 10.7 (Existence of the minimal heat kernel and stochastic completeness). -/
theorem _root_.Challenge.L10.heatKernelInput_holds : HeatKernelInput.{u} :=
  RicciGeometry.heatKernelInput_holds

end HeatKernelExistence

end RicciGeometry
