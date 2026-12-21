module

public import IntermediateCurvature.Statement.RiemannCurvature
public import IntermediateCurvature.Foundations.CurvatureLC

/-!
# Provider for `IntermediateCurvature.Statement.RiemannCurvatureEqOfIsLeviCivita`
-/

@[expose] public section

open Bundle Manifold FiberBundle VectorField MeasureTheory
open scoped RealInnerProductSpace ContDiff Manifold ENNReal

universe u

namespace IntermediateCurvature.Providers

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Provider: every Levi-Civita connection yields the same curvature. -/
theorem riemannCurvature_eq_of_isLeviCivitaConnection {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    (cov' : CovariantDerivative 𝓘(ℝ, 𝔼 n) (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n) : M → Type _))
    (hcov' :
      haveI : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
          (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      cov'.IsLeviCivitaConnection)
    (x : M) (u v w : TangentSpace 𝓘(ℝ, 𝔼 n) x) :
    riemannCurvature x u v w =
      (let X := FiberBundle.extend (𝔼 n) u
       let Y := FiberBundle.extend (𝔼 n) v
       let Z := FiberBundle.extend (𝔼 n) w
       cov' (fun y ↦ cov' Z y (Y y)) x u - cov' (fun y ↦ cov' Z y (X y)) x v -
         cov' Z x (mlieBracket 𝓘(ℝ, 𝔼 n) X Y x)) := by
  classical
  haveI : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  set cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M
  have hLC : cov.IsLeviCivitaConnection :=
    CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection _
  obtain ⟨hu2, hue⟩ := extend_props (I := 𝓘(ℝ, 𝔼 n)) x u 2
  obtain ⟨hv2, hve⟩ := extend_props (I := 𝓘(ℝ, 𝔼 n)) x v 2
  obtain ⟨hw2, hwe⟩ := extend_props (I := 𝓘(ℝ, 𝔼 n)) x w 2
  have hw1 : MDiffAt (T% (FiberBundle.extend (𝔼 n) w)) x := hwe.self_of_nhds
  unfold riemannCurvature
  simp only
  rw [cov_comp_eq_of_isLeviCivita cov' hcov' (by exact_mod_cast hv2) (by exact_mod_cast hw2) hwe u,
    cov_comp_eq_of_isLeviCivita cov' hcov' (by exact_mod_cast hu2) (by exact_mod_cast hw2) hwe v,
    hcov'.uniqueness _ hLC hw1]

end IntermediateCurvature.Providers
