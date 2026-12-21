module

public import IntermediateCurvature.Foundations.LeviCivitaSmooth

/-!
# The curvature formula does not depend on the choice of Levi-Civita connection

Mathlib's `leviCivitaConnection` is a choice, unique only on differentiable fields. Evaluated on
the canonical extensions `FiberBundle.extend`, the curvature formula
`∇_X∇_Y Z - ∇_Y∇_X Z - ∇_[X,Y] Z` at `x` is the same for every Levi-Civita connection: the inner
derivatives agree near `x`, and are differentiable at `x` by `contMDiffAt_leviCivitaConnection`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter VectorField FiberBundle
open scoped Manifold ContDiff Topology

namespace IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The canonical extension of a tangent vector is `C^k` at its base point and differentiable
near it. -/
lemma extend_props (x : M) (v : TangentSpace I x) (k : ℕ∞) :
    CMDiffAt k (T% (extend E v)) x ∧ ∀ᶠ y in 𝓝 x, MDiffAt (T% (extend E v)) y := by
  refine ⟨contMDiffAt_extend I E v, ?_⟩
  obtain ⟨s, hs, hsmooth⟩ := exists_mdifferentiableOn_extend I E v
  have hso : ∀ᶠ y in 𝓝 x, s ∈ 𝓝 y := eventually_mem_nhds_iff.mpr hs
  filter_upwards [hso] with y hy
  exact (hsmooth y (mem_of_mem_nhds hy)).mdifferentiableAt hy

/-- Two Levi-Civita connections agree on `y ↦ ∇_{Y y} Z` near `x` when `Z` is differentiable
near `x`, and the result is differentiable at `x` when `Y, Z` are `C²` at `x`. -/
lemma cov_comp_eq_of_isLeviCivita
    (cov' : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov' : cov'.IsLeviCivitaConnection) {x : M} {Y Z : Π y : M, TangentSpace I y}
    (hY : CMDiffAt 2 (T% Y) x) (hZ : CMDiffAt 2 (T% Z) x)
    (hZe : ∀ᶠ y in 𝓝 x, MDiffAt (T% Z) y) (u : TangentSpace I x) :
    cov' (fun y ↦ cov' Z y (Y y)) x u =
      CovariantDerivative.leviCivitaConnection I M (fun y ↦
        CovariantDerivative.leviCivitaConnection I M Z y (Y y)) x u := by
  set cov := CovariantDerivative.leviCivitaConnection I M
  have hLC : cov.IsLeviCivitaConnection := CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I
  set S : Π y : M, TangentSpace I y := fun y ↦ cov Z y (Y y)
  set S' : Π y : M, TangentSpace I y := fun y ↦ cov' Z y (Y y)
  have hSS' : ∀ᶠ y in 𝓝 x, S' y = S y := by
    filter_upwards [hZe] with y hy
    exact hcov'.uniqueness I hLC hy (Y y)
  have hS : MDiffAt (T% S) x := by
    have h := contMDiffAt_leviCivitaConnection (I := I) (k := 1)
      (hY.of_le (by norm_num)) (hZ.of_le (by norm_num))
    exact h.mdifferentiableAt one_ne_zero
  have hS' : MDiffAt (T% S') x := by
    refine hS.congr_of_eventuallyEq ?_
    filter_upwards [hSS'] with y hy
    simp [hy]
  calc cov' S' x u = cov' S x u := by
        rw [cov'.isCovariantDerivativeOn.congr_of_eventuallyEq hS' hS Filter.univ_mem hSS']
    _ = cov S x u := by rw [hcov'.uniqueness I hLC hS u]

end IntermediateCurvature
