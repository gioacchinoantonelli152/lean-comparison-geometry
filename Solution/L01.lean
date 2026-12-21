import RicciGeometry.Manifold.LeviCivitaNotes
import RicciGeometry.Manifold.HopfRinowNotes
import RicciGeometry.Metric.Proper
import IntermediateCurvature.Metric.LengthSpaceRiemannian

set_option autoImplicit false

section
namespace RicciGeometry
open Bundle FiberBundle VectorField
open scoped Manifold ContDiff RealInnerProductSpace
/-- Catalogue entry 1.1 (Levi-Civita connection): `RicciGeometry.leviCivita_exists_unique`. -/
theorem _root_.Challenge.L01.leviCivita_exists_unique
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] :
    ∃ cov : CovariantDerivative I E (TangentSpace I : M → Type _),
      IsSymmetricConnection I cov ∧ IsMetricCompatibleConnection I cov ∧
      ∀ cov' : CovariantDerivative I E (TangentSpace I : M → Type _),
        IsSymmetricConnection I cov' → IsMetricCompatibleConnection I cov' →
        ∀ {Y : Π x : M, TangentSpace I x} {x : M}, MDiffAt (T% Y) x →
          ∀ X₀ : TangentSpace I x, cov' Y x X₀ = cov Y x X₀ :=
  RicciGeometry.leviCivita_exists_unique I
end RicciGeometry
end

section
namespace RicciGeometry
open Bundle FiberBundle VectorField
open scoped Manifold ContDiff RealInnerProductSpace
/-- Catalogue entry 1.1 (Levi-Civita connection): `RicciGeometry.leviCivita_koszul`. -/
theorem _root_.Challenge.L01.leviCivita_koszul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hs : IsSymmetricConnection I cov) (hc : IsMetricCompatibleConnection I cov)
    {X Y Z : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    inner ℝ (cov Y x (X x)) (Z x) =
      (mvfderiv I (fun y ↦ inner ℝ (Y y) (Z y)) x (X x) +
        mvfderiv I (fun y ↦ inner ℝ (Z y) (X y)) x (Y x) -
        mvfderiv I (fun y ↦ inner ℝ (X y) (Y y)) x (Z x) -
        inner ℝ (X x) (mlieBracket I Y Z x) + inner ℝ (Y x) (mlieBracket I Z X x) +
        inner ℝ (Z x) (mlieBracket I X Y x)) / 2 :=
  RicciGeometry.leviCivita_koszul I hs hc hX hY hZ
end RicciGeometry
end

section
namespace RicciGeometry
open Bundle Manifold Set Filter Function Metric IntermediateCurvature
open scoped Manifold ContDiff Topology ENNReal
/-- Catalogue entry 1.4 (Hopf–Rinow): `RicciGeometry.geodesicDomain_eq_univ_of_completeSpace`. -/
theorem _root_.Challenge.L01.geodesicDomain_eq_univ_of_completeSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M]
    [CompleteSpace M] (p : M) (v : E) :
    geodesicDomain p v = univ :=
  RicciGeometry.geodesicDomain_eq_univ_of_completeSpace p v
end RicciGeometry
end

section
namespace RicciGeometry
open Bundle Manifold Set Filter Function Metric IntermediateCurvature
open scoped Manifold ContDiff Topology ENNReal
/-- Catalogue entry 1.4 (Hopf–Rinow): `RicciGeometry.exists_expMap_eq_edist_of_completeSpace`. -/
theorem _root_.Challenge.L01.exists_expMap_eq_edist_of_completeSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M]
    [CompleteSpace M] [ConnectedSpace M] (p q : M) :
    ∃ v : E, expMap (E := E) p v = q ∧
      edist p q = ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, E) p) _ v) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, edist p (expMap (E := E) p (t • v : E)) =
        ENNReal.ofReal (t * @norm (TangentSpace 𝓘(ℝ, E) p) _ v) :=
  RicciGeometry.exists_expMap_eq_edist_of_completeSpace p q
end RicciGeometry
end

section
namespace IntermediateCurvature
open Set Manifold Bundle
open scoped ENNReal Manifold ContDiff
/-- Catalogue entry 1.4 (Hopf–Rinow): `RicciGeometry.isCompact_closedEBall`. -/
theorem _root_.Challenge.L01.isCompact_closedEBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [LocallyCompactSpace H]
    [IsRiemannianManifold I M] [ConnectedSpace M] [CompleteSpace M] (x : M) {r : ℝ≥0∞}
    (hr : r ≠ ⊤) :
    IsCompact (Metric.closedEBall x r) :=
  RicciGeometry.isCompact_closedEBall I x hr
end IntermediateCurvature
end

section
namespace IntermediateCurvature
open Set Manifold Bundle
open scoped ENNReal Manifold ContDiff
/-- Catalogue entry 1.4 (Hopf–Rinow): `IntermediateCurvature.isCompact_closedEBall_of_isRiemannianManifold`. -/
theorem _root_.Challenge.L01.isCompact_closedEBall_of_isRiemannianManifold
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [LocallyCompactSpace H]
    [IsRiemannianManifold I M] [ConnectedSpace M] [CompleteSpace M] (x : M) {r : ℝ≥0∞}
    (hr : r ≠ ⊤) :
    IsCompact (Metric.closedEBall x r) :=
  IntermediateCurvature.isCompact_closedEBall_of_isRiemannianManifold I x hr
end IntermediateCurvature
end

section
namespace RicciGeometry
open Bundle Manifold Set Filter Function Metric IntermediateCurvature
open scoped Manifold ContDiff Topology ENNReal
/-- Catalogue entry 1.5 (Properties of the exponential map): `RicciGeometry.contMDiff_expMap_of_completeSpace`. -/
theorem _root_.Challenge.L01.contMDiff_expMap_of_completeSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M]
    [CompleteSpace M] :
    ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞
      (fun q : TangentBundle 𝓘(ℝ, E) M ↦ expMap q.1 q.2) :=
  RicciGeometry.contMDiff_expMap_of_completeSpace
end RicciGeometry
end

section
namespace RicciGeometry
open Bundle Manifold Set Filter Function Metric IntermediateCurvature
open scoped Manifold ContDiff Topology ENNReal
/-- Catalogue entry 1.5 (Properties of the exponential map): `RicciGeometry.mfderiv_expMap_zero_eq_id`. -/
theorem _root_.Challenge.L01.mfderiv_expMap_zero_eq_id
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (p : M) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun v : E ↦ expMap (E := E) p v) 0 =
      ContinuousLinearMap.id ℝ E :=
  RicciGeometry.mfderiv_expMap_zero_eq_id p
end RicciGeometry
end

section
namespace RicciGeometry
open Bundle Manifold Set Filter Function Metric IntermediateCurvature
open scoped Manifold ContDiff Topology ENNReal
/-- Catalogue entry 1.5 (Properties of the exponential map): `RicciGeometry.geodesic_eq_expMap_smul_and_dExp_self`. -/
theorem _root_.Challenge.L01.geodesic_eq_expMap_smul_and_dExp_self
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M]
    [CompleteSpace M] (p : M) (v : E) :
    (∀ t : ℝ, geodesic p v t = expMap (E := E) p (t • v : E)) ∧
      ∀ t : ℝ, (dExp p (t • v) v : E) = (curveVel E (geodesic p v) t : E) :=
  RicciGeometry.geodesic_eq_expMap_smul_and_dExp_self p v
end RicciGeometry
end

section
namespace RicciGeometry
open Bundle Manifold Set Filter Function Metric IntermediateCurvature
open scoped Manifold ContDiff Topology ENNReal
/-- Catalogue entry 1.5 (Properties of the exponential map): `RicciGeometry.inner_dExp_eq_inner_of_completeSpace`. -/
theorem _root_.Challenge.L01.inner_dExp_eq_inner_of_completeSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M]
    [CompleteSpace M] (p : M) (v w : E) :
    @inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p v)) _ (dExp p v v) (dExp p v w) =
      @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ v w :=
  RicciGeometry.inner_dExp_eq_inner_of_completeSpace p v w
end RicciGeometry
end

