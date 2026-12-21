module

public import RicciGeometry.Forms.Metric

/-!
# The Weitzenböck term `R_p` on covectors (pointwise algebra)

`curvAct u v α = (R_{u,v} α)` with `(R_{X,Y}ω)(Z₁…Z_p) = −Σᵢ ω(Z₁,…,R(X,Y)Zᵢ,…,Z_p)` (p. 20),
`weitz p α = R_p α = Σ_{i,j} eⁱ ∧ ι_{e_j}(R_{e_j,e_i} α)` (`R_0 = 0`), and `formToVec_weitz`
identifies it with the `weitzenbockCurvature` of `IntermediateCurvature` under the metric isomorphism `formToVec`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function
open scoped Manifold ContDiff RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- Orthonormal basis used in frame formulas (basis independence is a lemma). -/
abbrev onb (x : M) := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)

/-- Curvature acting on forms: `(R_{u,v} α)(Z) = -Σ α(…, R(u,v)Zᵢ, …)`. -/
def curvAct {p : ℕ} {x : M} (u v : TangentSpace 𝓘(ℝ, E) x)
    (α : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ :=
  -derivAct (LinearMap.toContinuousLinearMap ((curvTensor x).op u v)) α

/-- The printed Weitzenböck term `R_p ω = Σ_{i,j} eⁱ ∧ ι_{e_j}(R_{e_j,e_i} ω)`, `p ≥ 1`. -/
def weitzSucc {p : ℕ} {x : M} (α : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    TangentSpace 𝓘(ℝ, E) x [⋀^Fin (p + 1)]→L[ℝ] ℝ :=
  ∑ i, ∑ j, wedge1 (innerSL ℝ (onb x i)) (interior (onb x j) (curvAct (onb x j) (onb x i) α))

/-- `R_p` in every degree (`R_0 = 0`). -/
def weitz : (p : ℕ) → {x : M} → (TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) →
    (TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ)
  | 0, _, _ => 0
  | _ + 1, _, α => weitzSucc α

/-! ### `curvAct` and the metric -/

theorem formToVec_curvAct {p : ℕ} {x : M} (u v : TangentSpace 𝓘(ℝ, E) x)
    (α : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) :
    formToVec (curvAct u v α) = wedgeDeriv p ((curvTensor x).op u v) (formToVec α) := by
  have hskew : ∀ a w : TangentSpace 𝓘(ℝ, E) x,
      ⟪((-LinearMap.toContinuousLinearMap ((curvTensor x).op u v) :
        TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)) a, w⟫ =
        ⟪a, LinearMap.toContinuousLinearMap ((curvTensor x).op u v) w⟫ := fun a w ↦ by
    rw [ContinuousLinearMap.neg_apply, inner_neg_left]
    show -⟪(curvTensor x) u v a, w⟫ = ⟪a, (curvTensor x) u v w⟫
    rw [(curvTensor x).skew u v a w, neg_neg, real_inner_comm]
  rw [curvAct, formToVec_neg,
    formToVec_derivAct _ (-LinearMap.toContinuousLinearMap ((curvTensor x).op u v)) hskew]
  have : (((-LinearMap.toContinuousLinearMap ((curvTensor x).op u v) :
      TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)) :
      TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x) = -(curvTensor x).op u v := by
    ext w; simp
  have h2 : wedgeDeriv p (-(curvTensor x).op u v) = -wedgeDeriv p ((curvTensor x).op u v) :=
    (wedgeDerivₗ p).map_neg ((curvTensor x).op u v)
  rw [this, h2, LinearMap.neg_apply, neg_neg]

/-- `curvAct u v` is skew-adjoint for the pointwise inner product of forms. -/
theorem formInner_curvAct {p : ℕ} {x : M} (u v : TangentSpace 𝓘(ℝ, E) x)
    (α β : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) :
    formInner (curvAct u v α) β = -formInner α (curvAct u v β) := by
  rw [formInner, formInner, formToVec_curvAct, formToVec_curvAct]
  have := inner_wedgeDeriv_skew ((curvTensor x).op u v)
    (fun a w ↦ by
      show ⟪(curvTensor x) u v a, w⟫ = -⟪a, (curvTensor x) u v w⟫
      rw [(curvTensor x).skew u v a w, real_inner_comm]) (formToVec α) (formToVec β)
  exact this

/-! ### Identification with IC's `weitzenbockCurvature` (S9) -/

theorem wedgeDeriv_zero_degree {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : V →ₗ[ℝ] V) : wedgeDeriv 0 A = 0 := by
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
  simp [wedgeDeriv_ιMulti]

/-- `eⁱ ∧ ι_{e_j}` corresponds to the derivation extension of `rankOne e_j e_i`. -/
theorem formToVec_wedge1_interior {p : ℕ} {x : M} (u v : TangentSpace 𝓘(ℝ, E) x)
    (γ : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    formToVec (wedge1 (V := TangentSpace 𝓘(ℝ, E) x) (innerSL ℝ u) (interior v γ)) =
      wedgeDeriv (p + 1) (rankOne v u) (formToVec γ) := by
  rw [wedge1_interior_eq_derivAct]
  have hAB : ∀ a w : TangentSpace 𝓘(ℝ, E) x,
      ⟪((innerSL ℝ v).smulRight u : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) a, w⟫ =
        ⟪a, ((innerSL ℝ u).smulRight v : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) w⟫ :=
    fun a w ↦ by
      simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_left,
        inner_smul_right, conj_trivial]
      rw [real_inner_comm a v, real_inner_comm w u]; ring
  rw [formToVec_derivAct _ _ hAB]
  congr 1

/-- The frame sum of `R_p` in any orthonormal basis `b`, seen through `formToVec`. -/
theorem formToVec_weitz_frame {p : ℕ} {x : M} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) x))
    (a : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    formToVec (∑ i, ∑ j, wedge1 (V := TangentSpace 𝓘(ℝ, E) x) (innerSL ℝ (b i))
      (interior (b j) (curvAct (b j) (b i) a))) =
      weitzenbockSum (p + 1) (curvTensor x) b (formToVec a) := by
  rw [formToVec_sum, weitzenbockSum]
  simp only [LinearMap.sum_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [formToVec_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [formToVec_wedge1_interior, formToVec_curvAct, LinearMap.comp_apply]

/-- Under the metric isomorphism `formToVec`, the printed `R_p` is the
`weitzenbockCurvature p (curvTensor x)` of `IntermediateCurvature`. -/
theorem formToVec_weitz {p : ℕ} {x : M} (a : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) :
    formToVec (weitz p a) = weitzenbockCurvature p (curvTensor x) (formToVec a) := by
  cases p with
  | zero =>
    rw [weitz, formToVec_zero, weitzenbockCurvature, weitzenbockSum]
    simp [wedgeDeriv_zero_degree]
  | succ p => exact formToVec_weitz_frame (onb x) a

/-- Basis independence of `R_p`: every orthonormal basis gives the same frame sum. -/
theorem weitzSucc_eq_sum {p : ℕ} {x : M} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) x))
    (a : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    weitzSucc a = ∑ i, ∑ j, wedge1 (V := TangentSpace 𝓘(ℝ, E) x) (innerSL ℝ (b i))
      (interior (b j) (curvAct (b j) (b i) a)) := by
  refine formToVec_injective ?_
  rw [formToVec_weitz_frame, ← weitzenbockCurvature_eq_sum]
  exact formToVec_weitz a

end RicciGeometry
