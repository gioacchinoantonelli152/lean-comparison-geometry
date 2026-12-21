module

public import IntermediateCurvature.Geometry.ChristoffelLC
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Riemannian gradient, divergence and Laplacian

For a Riemannian manifold `M` modelled on a finite-dimensional space `E`:

* `rgrad f x : T_xM` — the Riemannian gradient, the Riesz representative of the differential
  `mvfderiv f x`; characterized by `⟪rgrad f x, v⟫ = df_x(v)` (`inner_rgrad`,
  `eq_rgrad_iff`).
* `rdiv X x : ℝ` — the divergence of a vector field: the trace of `v ↦ ∇_v X` for Mathlib's
  Levi-Civita connection `CovariantDerivative.leviCivitaConnection`
  (`rdiv_eq_sum_inner`: `div X = Σ ⟪e_i, ∇_{e_i} X⟫` for any orthonormal basis of `T_xM`).
* Additivity `rdiv_add` and the Leibniz rule `rdiv_smul`:
  `div (g X) = g div X + dg(X) = g div X + ⟪grad g, X⟫`.
* `rlap f := rdiv (rgrad f)` — the Laplace–Beltrami operator `Δ = div ∇` (analyst's sign:
  nonpositive spectrum).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

instance instFiniteDimensionalTangentSpace (x : M) :
    FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) := ‹FiniteDimensional ℝ E›

/-! ### Gradient -/

/-- The **Riemannian gradient** of `f : M → ℝ` at `x`: the vector representing the differential
`mfderiv f x` through the metric `g_x`. -/
def rgrad (f : M → ℝ) (x : M) : TangentSpace 𝓘(ℝ, E) x :=
  (InnerProductSpace.toDual ℝ (TangentSpace 𝓘(ℝ, E) x)).symm
    (mvfderiv 𝓘(ℝ, E) f x)

/-- Characterization of the gradient: `g(grad f, v) = df(v)`. -/
theorem inner_rgrad (f : M → ℝ) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    ⟪rgrad f x, v⟫ = mvfderiv 𝓘(ℝ, E) f x v :=
  InnerProductSpace.toDual_symm_apply

theorem inner_rgrad_right (f : M → ℝ) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    ⟪v, rgrad f x⟫ = mvfderiv 𝓘(ℝ, E) f x v := by
  rw [real_inner_comm]; exact inner_rgrad f x v

/-- The gradient is the unique vector representing the differential. -/
theorem eq_rgrad_iff {f : M → ℝ} {x : M} {w : TangentSpace 𝓘(ℝ, E) x} :
    w = rgrad f x ↔ ∀ v, ⟪w, v⟫ = mvfderiv 𝓘(ℝ, E) f x v := by
  refine ⟨fun h v ↦ h ▸ inner_rgrad f x v, fun h ↦ ?_⟩
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [h v, inner_rgrad]

/-! ### Divergence -/

local notation "cov" => CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- The **divergence** of a vector field `X` at `x`: the trace of the endomorphism
`v ↦ ∇_v X` of `T_xM`, for the Levi-Civita connection. -/
def rdiv (X : Π x : M, TangentSpace 𝓘(ℝ, E) x) (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x) (cov X x).toLinearMap

/-- The divergence in an orthonormal basis: `div X = Σ_i ⟪e_i, ∇_{e_i} X⟫`. -/
theorem rdiv_eq_sum_inner (X : Π x : M, TangentSpace 𝓘(ℝ, E) x) (x : M) {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) x)) :
    rdiv X x = ∑ i, ⟪b i, cov X x (b i)⟫ :=
  LinearMap.trace_eq_sum_inner _ b

theorem rdiv_add {X Y : Π x : M, TangentSpace 𝓘(ℝ, E) x} {x : M} (hX : MDiffAt (T% X) x)
    (hY : MDiffAt (T% Y) x) : rdiv (X + Y) x = rdiv X x + rdiv Y x := by
  simp only [rdiv, ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M).isCovariantDerivativeOn
    (s := univ)).add hX hY, ContinuousLinearMap.toLinearMap_add, map_add]

/-- **Leibniz rule** for the divergence: `div (g X) = g div X + dg(X)`. -/
theorem rdiv_smul {X : Π x : M, TangentSpace 𝓘(ℝ, E) x} {g : M → ℝ} {x : M}
    (hX : MDiffAt (T% X) x) (hg : MDiffAt g x) :
    rdiv (g • X) x = g x * rdiv X x + mvfderiv 𝓘(ℝ, E) g x (X x) := by
  simp only [rdiv, ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M).isCovariantDerivativeOn
    (s := univ)).leibniz hX hg, ContinuousLinearMap.toLinearMap_add, map_add,
    ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]
  congr 1
  exact LinearMap.trace_smulRight _ _

/-- Leibniz rule with the gradient: `div (g X) = g div X + ⟪grad g, X⟫`. -/
theorem rdiv_smul' {X : Π x : M, TangentSpace 𝓘(ℝ, E) x} {g : M → ℝ} {x : M}
    (hX : MDiffAt (T% X) x) (hg : MDiffAt g x) :
    rdiv (g • X) x = g x * rdiv X x + ⟪rgrad g x, X x⟫ := by
  rw [rdiv_smul hX hg, inner_rgrad]

/-! ### Laplacian -/

variable (E) in
/-- The **Laplace–Beltrami operator** `Δ f = div (grad f)`. -/
def rlap (f : M → ℝ) (x : M) : ℝ := rdiv (rgrad (E := E) f) x

theorem rlap_eq (f : M → ℝ) (x : M) : rlap E f x = rdiv (rgrad (E := E) f) x := rfl

end IntermediateCurvature
