module

public import IntermediateCurvature.Analysis.Green
public import IntermediateCurvature.Foundations.Curvature
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Riemannian Hessian and Hilbert–Schmidt norms

* `hsNormSq A = tr (A† A)`: the squared Hilbert–Schmidt (Frobenius) norm of an endomorphism of a
  finite-dimensional real inner product space; `hsNormSq_eq_sum`: `= Σ ‖A e_i‖²` for every
  orthonormal basis; `abs_trace_comp_le`: `|tr (A B)| ≤ ‖A‖_HS ‖B‖_HS`; `sq_trace_le`:
  `(tr A)² ≤ dim · ‖A‖²_HS`; `abs_trace_le`: `|tr A| ≤ dim · ‖A‖` (operator norm).
* `rhess f x = ∇(grad f)(x)`: the Riemannian Hessian, as an endomorphism of `T_xM`, for the
  Levi-Civita connection; `rhess_symm` (self-adjointness, for `f` of class `C²`),
  `rlap_eq_trace_rhess` (`Δ f = tr Hess f`), `mvfderiv_inner_rgrad`
  (`d⟪∇f, ∇g⟫(v) = ⟪Hess f (v), ∇g⟫ + ⟪∇f, Hess g (v)⟫`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter VectorField FiberBundle
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace IntermediateCurvature

/-! ### Hilbert–Schmidt norms -/

section HS

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The squared **Hilbert–Schmidt norm** `tr (A† A)` of an endomorphism `A`. -/
def hsNormSq (A : V →L[ℝ] V) : ℝ :=
  LinearMap.trace ℝ V ((ContinuousLinearMap.adjoint A ∘L A) : V →ₗ[ℝ] V)

/-- The Hilbert–Schmidt norm in an orthonormal basis: `‖A‖²_HS = Σ ‖A e_i‖²`. -/
theorem hsNormSq_eq_sum (A : V →L[ℝ] V) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) : hsNormSq A = ∑ i, ‖A (b i)‖ ^ 2 := by
  rw [hsNormSq, LinearMap.trace_eq_sum_inner _ b]
  refine Fintype.sum_congr _ _ fun i ↦ ?_
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

theorem hsNormSq_nonneg (A : V →L[ℝ] V) : 0 ≤ hsNormSq A := by
  rw [hsNormSq_eq_sum A (stdOrthonormalBasis ℝ V)]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

theorem hsNormSq_adjoint (A : V →L[ℝ] V) :
    hsNormSq (ContinuousLinearMap.adjoint A) = hsNormSq A := by
  rw [hsNormSq, hsNormSq, ContinuousLinearMap.adjoint_adjoint]
  exact (LinearMap.trace_comp_comm' (A : V →ₗ[ℝ] V)
    (ContinuousLinearMap.adjoint A : V →ₗ[ℝ] V)).symm

omit [FiniteDimensional ℝ V] in
/-- The trace in an orthonormal basis. -/
theorem trace_eq_sum_inner' (A : V →L[ℝ] V) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) :
    LinearMap.trace ℝ V (A : V →ₗ[ℝ] V) = ∑ i, ⟪b i, A (b i)⟫ :=
  LinearMap.trace_eq_sum_inner _ b

/-- **Cauchy–Schwarz for the trace pairing**: `|tr (A ∘ B)| ≤ ‖A‖_HS ‖B‖_HS`. -/
theorem abs_trace_comp_le (A B : V →L[ℝ] V) :
    |LinearMap.trace ℝ V ((A ∘L B : V →L[ℝ] V) : V →ₗ[ℝ] V)| ≤
      √(hsNormSq A) * √(hsNormSq B) := by
  set b := stdOrthonormalBasis ℝ V
  have h1 : LinearMap.trace ℝ V ((A ∘L B : V →L[ℝ] V) : V →ₗ[ℝ] V) =
      ∑ i, ⟪ContinuousLinearMap.adjoint A (b i), B (b i)⟫ := by
    rw [trace_eq_sum_inner' _ b]
    refine Fintype.sum_congr _ _ fun i ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [h1, ← hsNormSq_adjoint A, hsNormSq_eq_sum _ b, hsNormSq_eq_sum _ b]
  calc |∑ i, ⟪ContinuousLinearMap.adjoint A (b i), B (b i)⟫|
      ≤ ∑ i, ‖ContinuousLinearMap.adjoint A (b i)‖ * ‖B (b i)‖ :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm _ _)
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- `(tr A)² ≤ dim V · ‖A‖²_HS`. -/
theorem sq_trace_le (A : V →L[ℝ] V) :
    (LinearMap.trace ℝ V (A : V →ₗ[ℝ] V)) ^ 2 ≤ Module.finrank ℝ V * hsNormSq A := by
  set b := stdOrthonormalBasis ℝ V
  rw [trace_eq_sum_inner' _ b, hsNormSq_eq_sum _ b]
  have h1 : (∑ i, ⟪b i, A (b i)⟫) ^ 2 ≤ (∑ i, ‖A (b i)‖) ^ 2 := by
    refine sq_le_sq' ?_ ?_
    · rw [neg_le]
      calc -∑ i, ⟪b i, A (b i)⟫ = ∑ i, -⟪b i, A (b i)⟫ := by rw [Finset.sum_neg_distrib]
        _ ≤ ∑ i, ‖A (b i)‖ := Finset.sum_le_sum fun i _ ↦ by
          have := abs_real_inner_le_norm (b i) (A (b i))
          rw [b.orthonormal.1 i, one_mul] at this
          exact (neg_le_abs _).trans this
    · exact Finset.sum_le_sum fun i _ ↦ by
        have := real_inner_le_norm (b i) (A (b i))
        rwa [b.orthonormal.1 i, one_mul] at this
  refine h1.trans ?_
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ ‖A (b i)‖)
  simpa [Finset.card_univ, Fintype.card_fin] using h2

/-- `|tr A| ≤ dim V · ‖A‖` (operator norm). -/
theorem abs_trace_le (A : V →L[ℝ] V) :
    |LinearMap.trace ℝ V (A : V →ₗ[ℝ] V)| ≤ Module.finrank ℝ V * ‖A‖ := by
  set b := stdOrthonormalBasis ℝ V
  rw [trace_eq_sum_inner' _ b]
  calc |∑ i, ⟪b i, A (b i)⟫| ≤ ∑ i, |⟪b i, A (b i)⟫| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ V), ‖A‖ := Finset.sum_le_sum fun i _ ↦ by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [b.orthonormal.1 i, one_mul]
        simpa [b.orthonormal.1 i] using A.le_opNorm (b i)
    _ = _ := by simp

end HS

/-! ### The Riemannian Hessian -/

section Hessian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local notation "cov" => CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M

variable (E) in
/-- The **Riemannian Hessian** of `f` at `x`: the endomorphism `v ↦ ∇_v (grad f)` of `T_xM`
for the Levi-Civita connection. -/
def rhess (f : M → ℝ) (x : M) : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  cov (rgrad (E := E) f) x

theorem rhess_apply (f : M → ℝ) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    rhess E f x v = cov (rgrad (E := E) f) x v := rfl

/-- `Δ f = tr Hess f`. -/
theorem rlap_eq_trace_rhess (f : M → ℝ) (x : M) :
    rlap E f x = LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x) (rhess E f x).toLinearMap := rfl

/-- `d⟪∇f, ∇g⟫(v) = ⟪Hess f (v), ∇g⟫ + ⟪∇f, Hess g (v)⟫` for `f g` of class `C²`. -/
theorem mvfderiv_inner_rgrad {f g : M → ℝ} (hf : CMDiff 2 f) (hg : CMDiff 2 g) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (fun y ↦ ⟪rgrad (E := E) f y, rgrad (E := E) g y⟫) x v =
      ⟪rhess E f x v, rgrad (E := E) g x⟫ + ⟪rgrad (E := E) f x, rhess E g x v⟫ := by
  have h := mvfderiv_inner_eq_cov (extend E v)
    ((contMDiff_rgrad hf x).mdifferentiableAt one_ne_zero)
    ((contMDiff_rgrad hg x).mdifferentiableAt one_ne_zero)
  simpa only [extend_apply_self, rhess_apply] using h

/-- **Symmetry of the Hessian**: `⟪Hess f (v), w⟫ = ⟪v, Hess f (w)⟫` for `f` of class `C²`. -/
theorem rhess_symm {f : M → ℝ} (hf : CMDiff 2 f) (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    ⟪rhess E f x v, w⟫ = ⟪v, rhess E f x w⟫ := by
  set V := extend E v
  set W := extend E w
  have hV : MDiffAt (T% V) x := (contMDiffAt_extend_two x v).mdifferentiableAt two_ne_zero
  have hW : MDiffAt (T% W) x := (contMDiffAt_extend_two x w).mdifferentiableAt two_ne_zero
  have hG : MDiffAt (T% (rgrad (E := E) f)) x :=
    (contMDiff_rgrad hf x).mdifferentiableAt one_ne_zero
  -- `V ⟪∇f, W⟫ = ⟪∇_V ∇f, W⟫ + ⟪∇f, ∇_V W⟫` and `⟪∇f, W⟫ = W f`
  have hfun : ∀ U : Π y : M, TangentSpace 𝓘(ℝ, E) y,
      (fun y ↦ ⟪rgrad (E := E) f y, U y⟫) = fun y ↦ mvfderiv 𝓘(ℝ, E) f y (U y) :=
    fun U ↦ funext fun y ↦ inner_rgrad f y (U y)
  have h1 := mvfderiv_inner_eq_cov V hG hW
  have h2 := mvfderiv_inner_eq_cov W hG hV
  rw [hfun] at h1 h2
  have hL := mvfderiv_mvfderiv_sub_eq_mlieBracket (hf x) hV hW
  have hT := cov_sub_cov_eq_mlieBracket hV hW
  have hgr := inner_rgrad f x (mlieBracket 𝓘(ℝ, E) V W x)
  simp only [V, W, extend_apply_self] at h1 h2 hL hT hgr
  have hT' : ⟪rgrad (E := E) f x, cov (extend E w) x v⟫ -
      ⟪rgrad (E := E) f x, cov (extend E v) x w⟫ =
      ⟪rgrad (E := E) f x, mlieBracket 𝓘(ℝ, E) (extend E v) (extend E w) x⟫ := by
    rw [← inner_sub_right, hT]
  rw [rhess_apply, rhess_apply, real_inner_comm (cov (rgrad (E := E) f) x w) v]
  linarith

end Hessian

end IntermediateCurvature
