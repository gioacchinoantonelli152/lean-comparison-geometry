import RicciGeometry.Manifold.NormalChartAux
import RicciGeometry.Manifold.NormalChart

set_option autoImplicit false

section
namespace RicciGeometry
open Bundle Manifold Set Filter Function Metric IntermediateCurvature
open scoped Manifold ContDiff Topology ENNReal
/-- Catalogue entry 2.2 (Exponential normal charts): `RicciGeometry.norm_normalRadial`. -/
theorem _root_.Challenge.L02.norm_normalRadial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M] {ι : Type*} [Fintype ι] {p : M} {r : ℝ}
    {e : OpenPartialHomeomorph E M}
    (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) {q : M} (hq : q ∈ e.target) (hqp : q ≠ p) :
    ‖normalRadial b e q‖ = 1 :=
  RicciGeometry.norm_normalRadial b h hq hqp
end RicciGeometry
end

section
namespace RicciGeometry
open Bundle FiberBundle Manifold Set Filter Function Metric IntermediateCurvature Asymptotics
open scoped Manifold ContDiff Topology ENNReal
/-- Catalogue entry 2.2 (Exponential normal charts): `RicciGeometry.normalRadius_sq_eq_sum_sq`. -/
theorem _root_.Challenge.L02.normalRadius_sq_eq_sum_sq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M] {ι : Type*} [Fintype ι] [DecidableEq ι] {p : M} {r : ℝ}
    {e : OpenPartialHomeomorph E M}
    (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) {q : M} (hq : q ∈ e.target) :
    normalRadius p q ^ 2 = ∑ i, normalCoord b e i q ^ 2 :=
  RicciGeometry.normalRadius_sq_eq_sum_sq b h hq
end RicciGeometry
end

section
namespace RicciGeometry
open Bundle FiberBundle Manifold Set Filter Function Metric IntermediateCurvature Asymptotics
open scoped Manifold ContDiff Topology ENNReal
/-- Catalogue entry 2.2 (Exponential normal charts): `RicciGeometry.normalPartial_self`. -/
theorem _root_.Challenge.L02.normalPartial_self
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M] {ι : Type*} [Fintype ι] [DecidableEq ι] {p : M} {r : ℝ}
    {e : OpenPartialHomeomorph E M}
    (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) (i : ι) :
    normalPartial b e i p = b i :=
  RicciGeometry.normalPartial_self b h i
end RicciGeometry
end

section
namespace RicciGeometry
open Bundle FiberBundle Manifold Set Filter Function Metric IntermediateCurvature Asymptotics
open scoped Manifold ContDiff Topology ENNReal
/-- Catalogue entry 2.2 (Exponential normal charts): `RicciGeometry.hasMFDerivAt_expMap_smul_normalRadial`. -/
-- binder order from source; verify
theorem _root_.Challenge.L02.hasMFDerivAt_expMap_smul_normalRadial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M] {ι : Type*} [Fintype ι] [DecidableEq ι] {p : M} {r : ℝ}
    {e : OpenPartialHomeomorph E M}
    (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) {v : E} (hv : @norm (TangentSpace 𝓘(ℝ, E) p) _ v = 1) {t : ℝ}
    (ht0 : 0 < t) (htr : t < r) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ ↦ expMap (E := E) p (s • v : E)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (normalRadial b e (expMap (E := E) p (t • v : E)))) :=
  RicciGeometry.hasMFDerivAt_expMap_smul_normalRadial b h hv ht0 htr
end RicciGeometry
end

section
namespace RicciGeometry
open Bundle Manifold Set Filter Function Metric IntermediateCurvature
open scoped Manifold ContDiff Topology ENNReal
/-- Catalogue entry 2.2 (Exponential normal charts): `RicciGeometry.leviCivita_normalRadial_self`. -/
-- binder order from source; verify
theorem _root_.Challenge.L02.leviCivita_normalRadial_self
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M] {ι : Type*} [Fintype ι] {p : M} {r : ℝ}
    {e : OpenPartialHomeomorph E M}
    (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) {q : M} (hq : q ∈ e.target) (hqp : q ≠ p) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M) (normalRadial b e) q (normalRadial b e q) = 0 :=
  RicciGeometry.leviCivita_normalRadial_self b h hq hqp
end RicciGeometry
end

section
namespace RicciGeometry
open Bundle Manifold Set Filter Function Metric IntermediateCurvature
open scoped Manifold ContDiff Topology ENNReal
/-- Catalogue entry 2.2 (Exponential normal charts): `RicciGeometry.normalRadial_expMap_smul`. -/
-- binder order from source; verify
theorem _root_.Challenge.L02.normalRadial_expMap_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M] {ι : Type*} [Fintype ι] {p : M} {r : ℝ}
    {e : OpenPartialHomeomorph E M}
    (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) {v : E} (hv : @norm (TangentSpace 𝓘(ℝ, E) p) _ v = 1) {t : ℝ}
    (ht0 : 0 < t) (htr : t < r) :
    (normalRadial b e (expMap (E := E) p (t • v : E)) : E) = (dExp p (t • v) v : E) :=
  RicciGeometry.normalRadial_expMap_smul b h hv ht0 htr
end RicciGeometry
end

section
namespace RicciGeometry
open Bundle Manifold Set Filter Function Metric IntermediateCurvature
open scoped Manifold ContDiff Topology ENNReal
/-- Catalogue entry 2.2 (Exponential normal charts): `RicciGeometry.contMDiffOn_normalRadius`. -/
-- binder order from source; verify
theorem _root_.Challenge.L02.contMDiffOn_normalRadius
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M] {p : M} {r : ℝ} {e : OpenPartialHomeomorph E M}
    (h : IsNormalBall E p r e) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (normalRadius p) (e.target \ {p}) :=
  RicciGeometry.contMDiffOn_normalRadius h
end RicciGeometry
end

section
namespace RicciGeometry
open Bundle Manifold Set Filter Function Metric IntermediateCurvature
open scoped Manifold ContDiff Topology ENNReal
/-- Catalogue entry 2.2 (Exponential normal charts): `RicciGeometry.rgrad_normalRadius`. -/
-- binder order from source; verify
theorem _root_.Challenge.L02.rgrad_normalRadius
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M] {ι : Type*} [Fintype ι] {p : M} {r : ℝ}
    {e : OpenPartialHomeomorph E M}
    (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) {q : M} (hq : q ∈ e.target) (hqp : q ≠ p) :
    rgrad (E := E) (normalRadius p) q = normalRadial b e q :=
  RicciGeometry.rgrad_normalRadius b h hq hqp
end RicciGeometry
end

section
namespace RicciGeometry
open Bundle FiberBundle Manifold Set Filter Function Metric IntermediateCurvature Asymptotics
open scoped Manifold ContDiff Topology ENNReal
/-- Catalogue entry 2.2 (Exponential normal charts): `RicciGeometry.norm_rgrad_normalRadius`. -/
-- binder order from source; verify
theorem _root_.Challenge.L02.norm_rgrad_normalRadius
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M] {ι : Type*} [Fintype ι] [DecidableEq ι] {p : M} {r : ℝ}
    {e : OpenPartialHomeomorph E M}
    (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) {q : M} (hq : q ∈ e.target) (hqp : q ≠ p) :
    ‖rgrad (E := E) (normalRadius p) q‖ = 1 :=
  RicciGeometry.norm_rgrad_normalRadius b h hq hqp
end RicciGeometry
end

section
namespace RicciGeometry
open Bundle FiberBundle Manifold Set Filter Function Metric IntermediateCurvature Asymptotics
open scoped Manifold ContDiff Topology ENNReal
/-- Catalogue entry 2.2 (Exponential normal charts): `RicciGeometry.hessian_normalRadius_rgrad`. -/
-- binder order from source; verify
theorem _root_.Challenge.L02.hessian_normalRadius_rgrad
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M] {ι : Type*} [Fintype ι] [DecidableEq ι] {p : M} {r : ℝ}
    {e : OpenPartialHomeomorph E M}
    (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) {q : M} (hq : q ∈ e.target) (hqp : q ≠ p)
    (X : TangentSpace 𝓘(ℝ, E) q) :
    inner ℝ (rhess E (normalRadius p) q (rgrad (E := E) (normalRadius p) q)) X = 0 ∧
      inner ℝ (rhess E (normalRadius p) q X) (rgrad (E := E) (normalRadius p) q) = 0 :=
  RicciGeometry.hessian_normalRadius_rgrad b h hq hqp X
end RicciGeometry
end

section
namespace RicciGeometry
open Bundle FiberBundle Manifold Set Filter Function Metric IntermediateCurvature Asymptotics
open scoped Manifold ContDiff Topology ENNReal
/-- Catalogue entry 2.2 (Exponential normal charts): `RicciGeometry.normalChristoffelCenter_eq_zero`. -/
-- binder order from source; verify
theorem _root_.Challenge.L02.normalChristoffelCenter_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M] {ι : Type*} [Fintype ι] [DecidableEq ι] {p : M} {r : ℝ}
    {e : OpenPartialHomeomorph E M}
    (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) (i j k : ι) :
    normalChristoffelCenter b e i j k = 0 :=
  RicciGeometry.normalChristoffelCenter_eq_zero b h i j k
end RicciGeometry
end

section
namespace RicciGeometry
open Bundle FiberBundle Manifold Set Filter Function Metric IntermediateCurvature Asymptotics
open scoped Manifold ContDiff Topology ENNReal
/-- Catalogue entry 2.2 (Exponential normal charts): `RicciGeometry.fderiv_normalMetricCoeff_param`. -/
-- binder order from source; verify
theorem _root_.Challenge.L02.fderiv_normalMetricCoeff_param
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M] {ι : Type*} [Fintype ι] [DecidableEq ι] {p : M} {r : ℝ}
    {e : OpenPartialHomeomorph E M}
    (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) (i j k : ι) :
    fderiv ℝ (fun x : EuclideanSpace ℝ ι ↦ normalMetricCoeff b e i j (normalParam b e x)) 0
      (EuclideanSpace.single k 1) = 0 :=
  RicciGeometry.fderiv_normalMetricCoeff_param b h i j k
end RicciGeometry
end

section
namespace RicciGeometry
open Bundle FiberBundle Manifold Set Filter Function Metric IntermediateCurvature Asymptotics
open scoped Manifold ContDiff Topology ENNReal
/-- Catalogue entry 2.2 (Exponential normal charts): `RicciGeometry.normalMetricCoeff_isLittleO`. -/
-- binder order from source; verify
theorem _root_.Challenge.L02.normalMetricCoeff_isLittleO
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M] {ι : Type*} [Fintype ι] [DecidableEq ι] {p : M} {r : ℝ}
    {e : OpenPartialHomeomorph E M}
    (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) (i j : ι) :
    (fun q ↦ normalMetricCoeff b e i j q - if i = j then 1 else 0) =o[𝓝 p] normalRadius p :=
  RicciGeometry.normalMetricCoeff_isLittleO b h i j
end RicciGeometry
end

section
namespace RicciGeometry
open Bundle FiberBundle Manifold Set Filter Function Metric IntermediateCurvature Asymptotics
open scoped Manifold ContDiff Topology ENNReal
/-- Catalogue entry 2.2 (Exponential normal charts): `RicciGeometry.hessian_normalFrame`. -/
-- binder order from source; verify
theorem _root_.Challenge.L02.hessian_normalFrame
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M] {ι : Type*} [Fintype ι] [DecidableEq ι] {p : M} {r : ℝ}
    {e : OpenPartialHomeomorph E M}
    (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) {f : M → ℝ} (hf : CMDiffAt 2 f p) (i j : ι) :
    inner ℝ (rhess E f p (b i)) (b j) =
      fderiv ℝ (fderiv ℝ (fun x : EuclideanSpace ℝ ι ↦ f (normalParam b e x))) 0
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
  RicciGeometry.hessian_normalFrame b h hf i j
end RicciGeometry
end

section
namespace RicciGeometry
open Bundle FiberBundle Manifold Set Filter Function Metric IntermediateCurvature Asymptotics
open scoped Manifold ContDiff Topology ENNReal
/-- Catalogue entry 2.2 (Exponential normal charts): `RicciGeometry.rlap_eq_sum_normalFrame`. -/
-- binder order from source; verify
theorem _root_.Challenge.L02.rlap_eq_sum_normalFrame
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M] {ι : Type*} [Fintype ι] [DecidableEq ι] {p : M} {r : ℝ}
    {e : OpenPartialHomeomorph E M}
    (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) {f : M → ℝ} (hf : CMDiffAt 2 f p) :
    rlap E f p = ∑ i, fderiv ℝ (fderiv ℝ (fun x : EuclideanSpace ℝ ι ↦ f (normalParam b e x))) 0
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) :=
  RicciGeometry.rlap_eq_sum_normalFrame b h hf
end RicciGeometry
end

section
namespace RicciGeometry
open Bundle FiberBundle Manifold Set Filter Function Metric IntermediateCurvature Asymptotics
open scoped Manifold ContDiff Topology ENNReal
/-- Catalogue entry 2.2 (Exponential normal charts): `RicciGeometry.leviCivita_normalPartial_self`. -/
-- binder order from source; verify
theorem _root_.Challenge.L02.leviCivita_normalPartial_self
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M] {ι : Type*} [Fintype ι] [DecidableEq ι] {p : M} {r : ℝ}
    {e : OpenPartialHomeomorph E M}
    (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) (i j : ι) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M) (normalPartial b e j) p (b i) = 0 :=
  RicciGeometry.leviCivita_normalPartial_self b h i j
end RicciGeometry
end

