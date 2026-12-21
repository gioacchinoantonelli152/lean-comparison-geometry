import RicciGeometry.Forms.Lemma43
import RicciGeometry.Forms.Adjoint
import RicciGeometry.Forms.AdjointAux
import RicciGeometry.Forms.AdjointSmooth
import RicciGeometry.Forms.Lemma44
import RicciGeometry.Forms.Weitzenbock
import RicciGeometry.Forms.HodgeLapBasic
import RicciGeometry.CurvatureOperator.Frames
import RicciGeometry.CurvatureOperator.WeitzenbockConstant
import RicciGeometry.CurvatureOperator.ConstantCurvature
import RicciGeometry.Forms.WeitzAlgebra
import RicciGeometry.Forms.Prop47
import RicciGeometry.Bochner.Lichnerowicz

set_option autoImplicit false

section
namespace RicciGeometry
open Bundle Manifold Set Function Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace
/-- Catalogue entry 3.1 (Frame formulas for d and \delta): `RicciGeometry.formD_eq_sum_wedge_formCov`. -/
theorem _root_.Challenge.L03.formD_eq_sum_wedge_formCov
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {p : ℕ} {om : Form E M p} (_h : IsSmoothForm om) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) x)) :
    formD om x = ∑ j, wedge1 (innerSL ℝ (b j)) (formCov om x (b j)) :=
  RicciGeometry.formD_eq_sum_wedge_formCov _h x b
end RicciGeometry
end

section
namespace RicciGeometry
open Bundle Manifold Set Function Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace
/-- Catalogue entry 3.1 (Frame formulas for d and \delta): `RicciGeometry.codiff_eq_sum`. -/
theorem _root_.Challenge.L03.codiff_eq_sum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {p : ℕ} (om : Form E M (p + 1)) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) x)) :
    codiff om x = -∑ i, interior (b i) (formCov om x (b i)) :=
  RicciGeometry.codiff_eq_sum om x b
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Function Filter MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace
open IntermediateCurvature (IsRiemannianVolume rdiv)
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 3.1 (Frame formulas for d and \delta): `RicciGeometry.integral_formInner_formD`. -/
theorem _root_.Challenge.L03.integral_formInner_formD
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {p : ℕ}
    (om : Form (𝔼 n) M (p + 1)) (eta : Form (𝔼 n) M p) (hom : IsSmoothForm om)
    (heta : IsSmoothForm eta) (hc : HasCompactSupportForm eta) :
    ∫ x, formInner (formD eta x) (om x) ∂μ = ∫ x, formInner (eta x) (codiff om x) ∂μ :=
  RicciGeometry.integral_formInner_formD hμ om eta hom heta hc
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Function Filter MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace
open IntermediateCurvature (IsRiemannianVolume)
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 3.1 (Frame formulas for d and \delta): `RicciGeometry.codiff_unique`. -/
theorem _root_.Challenge.L03.codiff_unique
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {p : ℕ}
    (δ' : Form (𝔼 n) M (p + 1) → Form (𝔼 n) M p) (om : Form (𝔼 n) M (p + 1))
    (hom : IsSmoothForm om) (hδ' : IsSmoothForm (δ' om))
    (hadj : ∀ eta : Form (𝔼 n) M p, IsSmoothForm eta → HasCompactSupportForm eta →
      ∫ x, formInner (formD eta x) (om x) ∂μ = ∫ x, formInner (eta x) (δ' om x) ∂μ) :
    δ' om = codiff om :=
  RicciGeometry.codiff_unique hμ δ' om hom hδ' hadj
end RicciGeometry
end

section
namespace RicciGeometry
open Bundle Manifold Set Function Filter FiberBundle
open scoped Manifold ContDiff Topology RealInnerProductSpace
open IntermediateCurvature (frameF dualFrame frameTriv coordVF chartFrame)
/-- Catalogue entry 3.1 (Frame formulas for d and \delta): `RicciGeometry.isSmoothForm_codiff`. -/
-- binder order from source; verify
theorem _root_.Challenge.L03.isSmoothForm_codiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {p : ℕ} {om : Form E M (p + 1)} (h : IsSmoothForm om) :
    IsSmoothForm (codiff om) :=
  RicciGeometry.isSmoothForm_codiff h
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Function Filter MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace
open IntermediateCurvature (IsRiemannianVolume rdiv)
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entries 3.1, 3.2 (Frame formulas for d and \delta): `RicciGeometry.adjoint_aux`. -/
-- binder order from source; verify
theorem _root_.Challenge.L03.adjoint_aux
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {p : ℕ} (om : Form (𝔼 n) M (p + 1))
    (eta : Form (𝔼 n) M p) (hom : IsSmoothForm om) (heta : IsSmoothForm eta)
    (hc : HasCompactSupportForm eta) :
    Integrable (fun x ↦ formInner (formD eta x) (om x)) μ ∧
      Integrable (fun x ↦ formInner (eta x) (codiff om x)) μ ∧
      ∫ x, formInner (formD eta x) (om x) ∂μ = ∫ x, formInner (eta x) (codiff om x) ∂μ :=
  RicciGeometry.adjoint_aux hμ om eta hom heta hc
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Function Filter FiberBundle MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace
open IntermediateCurvature (IsRiemannianVolume rdiv)
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 3.2 (Formal adjoint of the covariant derivative): `RicciGeometry.integral_covPair`. -/
theorem _root_.Challenge.L03.integral_covPair
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {p : ℕ} (om : Form (𝔼 n) M p)
    (T : TensorField (E := 𝔼 n) (M := M) p) (hom : IsSmoothForm om) (hT : IsSmoothTensor T)
    (hc : HasCompactSupportForm om) :
    ∫ x, covPair om T x ∂μ = ∫ x, formInner (om x) (nablaStar T x) ∂μ :=
  RicciGeometry.integral_covPair hμ om T hom hT hc
end RicciGeometry
end

section
namespace RicciGeometry
open Bundle Manifold Set Function Filter FiberBundle
open scoped Manifold ContDiff Topology RealInnerProductSpace
open IntermediateCurvature
/-- Catalogue entry 3.3 (Weitzenböck–Lichnerowicz formula): `RicciGeometry.hodgeLap_eq_roughLap_add_weitz`. -/
theorem _root_.Challenge.L03.hodgeLap_eq_roughLap_add_weitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {p : ℕ} (om : Form E M p) (h : IsSmoothForm om) (x : M) :
    hodgeLap p om x = roughLap om x + weitz p (om x) :=
  RicciGeometry.hodgeLap_eq_roughLap_add_weitz om h x
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Function Filter MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace
open IntermediateCurvature (IsRiemannianVolume rdiv)
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 3.4 (Integral identity and commutation for the Hodge Laplacian): `RicciGeometry.integral_hodgeLap_inner`. -/
theorem _root_.Challenge.L03.integral_hodgeLap_inner
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {p : ℕ}
    (om : Form (𝔼 n) M (p + 1)) (h : IsSmoothForm om) (hc : HasCompactSupportForm om) :
    ∫ x, formInner (hodgeLap (p + 1) om x) (om x) ∂μ =
      ∫ x, (formInner (formD om x) (formD om x) + formInner (codiff om x) (codiff om x)) ∂μ :=
  RicciGeometry.integral_hodgeLap_inner hμ om h hc
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Function Filter MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace
open IntermediateCurvature (IsRiemannianVolume rdiv)
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 3.4 (Integral identity and commutation for the Hodge Laplacian): `RicciGeometry.integral_hodgeLap_inner_zero`. -/
theorem _root_.Challenge.L03.integral_hodgeLap_inner_zero
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (om : Form (𝔼 n) M 0)
    (h : IsSmoothForm om) (hc : HasCompactSupportForm om) :
    ∫ x, formInner (hodgeLap 0 om x) (om x) ∂μ =
      ∫ x, formInner (formD om x) (formD om x) ∂μ :=
  RicciGeometry.integral_hodgeLap_inner_zero hμ om h hc
end RicciGeometry
end

section
namespace RicciGeometry
open Bundle Manifold Set Function Filter FiberBundle
open scoped Manifold ContDiff Topology RealInnerProductSpace
open IntermediateCurvature
/-- Catalogue entry 3.4 (Integral identity and commutation for the Hodge Laplacian): `RicciGeometry.hodgeLap_zero_apply`. -/
theorem _root_.Challenge.L03.hodgeLap_zero_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (x : M) :
    hodgeLap 0 (fun z ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace 𝓘(ℝ, E) z) (Fin 0) (f z)) x Fin.elim0 = -rlap E f x :=
  RicciGeometry.hodgeLap_zero_apply f hf x
end RicciGeometry
end

section
namespace RicciGeometry
open Bundle Manifold Set Function Filter FiberBundle
open scoped Manifold ContDiff Topology RealInnerProductSpace
open IntermediateCurvature
/-- Catalogue entry 3.4 (Integral identity and commutation for the Hodge Laplacian): `RicciGeometry.formD_hodgeLap`. -/
theorem _root_.Challenge.L03.formD_hodgeLap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {p : ℕ}
    {om : Form E M p} (h : IsSmoothForm om) :
    formD (hodgeLap p om) = hodgeLap (p + 1) (formD om) :=
  RicciGeometry.formD_hodgeLap h
end RicciGeometry
end

section
namespace RicciGeometry
open Bundle Manifold Set Function Filter FiberBundle
open scoped Manifold ContDiff Topology RealInnerProductSpace
open IntermediateCurvature
/-- Catalogue entry 3.4 (Integral identity and commutation for the Hodge Laplacian): `RicciGeometry.codiff_hodgeLap`. -/
theorem _root_.Challenge.L03.codiff_hodgeLap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {p : ℕ}
    (om : Form E M (p + 1)) (h : IsSmoothForm om) :
    codiff (hodgeLap (p + 1) om) = hodgeLap p (codiff om) :=
  RicciGeometry.codiff_hodgeLap om h
end RicciGeometry
end

section
namespace RicciGeometry
open Module exteriorPower
open scoped RealInnerProductSpace
open IntermediateCurvature
/-- Catalogue entry 3.5 (The curvature term \mathcal R_p on a frame): `RicciGeometry.exercise_4_6_one`. -/
theorem _root_.Challenge.L03.exercise_4_6_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : AlgCurvatureTensor E) {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : OrthonormalBasis ι ℝ E) (s : Finset ι) {p : ℕ} (hs : s.card = p) :
    ⟪weitzenbockCurvature p R (ιMulti ℝ p (frame b s hs)), ιMulti ℝ p (frame b s hs)⟫ =
      ∑ a ∈ s, ∑ c ∈ sᶜ, R.sect (b a) (b c) :=
  RicciGeometry.exercise_4_6_one R b s hs
end RicciGeometry
end

section
namespace RicciGeometry
open Module exteriorPower
open scoped RealInnerProductSpace
open IntermediateCurvature
/-- Catalogue entry 3.5 (The curvature term \mathcal R_p on a frame): `RicciGeometry.exercise_4_6_two`. -/
theorem _root_.Challenge.L03.exercise_4_6_two
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : AlgCurvatureTensor E) {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : OrthonormalBasis ι ℝ E) (s t : Finset ι) {p : ℕ} (hs : s.card = p) (ht : t.card = p)
    (hst : 2 < (s \ t).card) :
    ⟪weitzenbockCurvature p R (ιMulti ℝ p (frame b s hs)), ιMulti ℝ p (frame b t ht)⟫ = 0 :=
  RicciGeometry.exercise_4_6_two R b s t hs ht hst
end RicciGeometry
end

section
namespace RicciGeometry
open Bundle Manifold Module exteriorPower
open scoped Manifold ContDiff RealInnerProductSpace
open IntermediateCurvature
/-- Catalogue entry 3.5 (The curvature term \mathcal R_p on a frame): `RicciGeometry.exercise_4_6_three`. -/
theorem _root_.Challenge.L03.exercise_4_6_three
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : AlgCurvatureTensor E) (k : ℝ)
    (hk : ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫ = 0 → R.sect u v = k) (p : ℕ) :
    weitzenbockCurvature p R =
      (k * p * ((finrank ℝ E : ℝ) - p)) • (LinearMap.id : ⋀[ℝ]^p E →ₗ[ℝ] ⋀[ℝ]^p E) :=
  RicciGeometry.exercise_4_6_three R k hk p
end RicciGeometry
end

section
namespace RicciGeometry
open scoped RealInnerProductSpace
open IntermediateCurvature
/-- Catalogue entry 3.5 (The curvature term \mathcal R_p on a frame): `RicciGeometry.constCurv_of_sect`. -/
theorem _root_.Challenge.L03.constCurv_of_sect
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : AlgCurvatureTensor E) (k : ℝ)
    (hk : ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫ = 0 → R.sect u v = k) (u v w : E) :
    R u v w = k • (⟪v, w⟫ • u - ⟪u, w⟫ • v) :=
  RicciGeometry.constCurv_of_sect R k hk u v w
end RicciGeometry
end

section
namespace RicciGeometry
open Bundle Manifold Set Function
open scoped Manifold ContDiff RealInnerProductSpace
open IntermediateCurvature
/-- Catalogue entry 3.5 (The curvature term \mathcal R_p on a frame): `RicciGeometry.formToVec_weitz`. -/
theorem _root_.Challenge.L03.formToVec_weitz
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
open Bundle Manifold Module exteriorPower
open scoped Manifold ContDiff RealInnerProductSpace
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 3.5 (The curvature term \mathcal R_p on a frame): `RicciGeometry.exercise_4_6_three_manifold`. -/
-- binder order from source; verify
theorem _root_.Challenge.L03.exercise_4_6_three_manifold
    {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (EuclideanSpace ℝ (Fin n)) (fun x : M ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
    (k : ℝ)
    (hk : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, 𝔼 n) x), ‖v‖ = 1 → ‖w‖ = 1 →
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v w = 0 → sect x v w = k) (x : M) (p : ℕ) :
    weitzenbockCurvature p (curvTensor (E := 𝔼 n) x) =
      (k * p * ((n : ℝ) - p)) •
        (LinearMap.id : ⋀[ℝ]^p (TangentSpace 𝓘(ℝ, 𝔼 n) x) →ₗ[ℝ]
          ⋀[ℝ]^p (TangentSpace 𝓘(ℝ, 𝔼 n) x)) :=
  RicciGeometry.exercise_4_6_three_manifold k hk x p
end RicciGeometry
end

section
namespace RicciGeometry
open Bundle Manifold Set Function Filter FiberBundle
open scoped Manifold ContDiff Topology RealInnerProductSpace
open IntermediateCurvature
/-- Catalogue entry 3.6 (Bochner formula for forms): `RicciGeometry.half_rlap_formInner_self`. -/
theorem _root_.Challenge.L03.half_rlap_formInner_self
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {p : ℕ} (om : Form E M p) (h : IsSmoothForm om) (x : M) :
    (1 / 2 : ℝ) * rlap E (fun z ↦ formInner (om z) (om z)) x =
      covNormSq om x - formInner (hodgeLap p om x) (om x) + formInner (weitz p (om x)) (om x) :=
  RicciGeometry.half_rlap_formInner_self om h x
end RicciGeometry
end

section
namespace RicciGeometry
universe u
open Bundle Manifold Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace
open IntermediateCurvature
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
/-- Catalogue entry 3.7 (Bochner formula for functions and for 1-forms): `RicciGeometry.bochner_formula`. -/
theorem _root_.Challenge.L03.bochner_formula
    {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    {f : M → ℝ} (hf : CMDiff ∞ f) (p : M) :
    (1 / 2 : ℝ) * rlap (𝔼 n) (fun z ↦ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _
        (rgrad (E := 𝔼 n) f z) (rgrad (E := 𝔼 n) f z)) p =
      hsNormSq (rhess (𝔼 n) f p) +
        @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (rgrad (E := 𝔼 n) f p)
          (rgrad (E := 𝔼 n) (rlap (𝔼 n) f) p) +
        (curvTensor (E := 𝔼 n) p).ricci (rgrad (E := 𝔼 n) f p) (rgrad (E := 𝔼 n) f p) :=
  RicciGeometry.bochner_formula hf p
end RicciGeometry
end

section
namespace RicciGeometry
open Bundle Manifold Set Function Filter FiberBundle
open scoped Manifold ContDiff Topology RealInnerProductSpace
open IntermediateCurvature
/-- Catalogue entry 3.7 (Bochner formula for functions and for 1-forms): `RicciGeometry.half_rlap_formInner_self_one`. -/
theorem _root_.Challenge.L03.half_rlap_formInner_self_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (om : Form E M 1) (h : IsSmoothForm om) (x : M)
    (u : TangentSpace 𝓘(ℝ, E) x) (hu : ∀ v, om x ![v] = ⟪u, v⟫) :
    (1 / 2 : ℝ) * rlap E (fun z ↦ formInner (om z) (om z)) x =
      covNormSq om x - formInner (hodgeLap 1 om x) (om x) + (curvTensor x).ricci u u :=
  RicciGeometry.half_rlap_formInner_self_one om h x u hu
end RicciGeometry
end

