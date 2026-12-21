module

public import IntermediateCurvature.Analysis.MaxPrinciple
public import IntermediateCurvature.Geometry.ChristoffelLC

/-!
# The Riemannian Hessian in the preferred chart; traces in a non-orthonormal basis

* `inner_rhess_self_eq_chart`: for `f` of class `C²` at `x`, with `F = f ∘ φ⁻¹` and `a = φ x`
  (`φ` the preferred chart at `x`, whose differential at `x` is the identity),
  `⟪Hess f(v), v⟫ = D²F(a)(v, v) - DF(a)(Γ(a)(v, v))`;
* `inner_rhess_eq_chart`: the polarized form `⟪Hess f(u), v⟫ = D²F(a)(u, v) - DF(a)(Γ(a)(u, v))`;
* `trace_eq_sum_gram_inv`: `tr A = Σᵢⱼ (G⁻¹)ᵢⱼ ⟪A bᵢ, bⱼ⟫` for a basis `b` with Gram matrix `G`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter VectorField FiberBundle Function Matrix
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace IntermediateCurvature

/-! ### Traces in a non-orthonormal basis -/

section Trace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [FiniteDimensional ℝ V] in
/-- Coordinates in a basis through the inverse Gram matrix:
`b.repr v i = Σₖ (G⁻¹)ᵢₖ ⟪bₖ, v⟫`. -/
theorem basis_repr_eq_sum_gram_inv (b : Module.Basis ι ℝ V) (v : V) (i : ι) :
    b.repr v i = ∑ k, (gram ℝ ⇑b)⁻¹ i k * ⟪b k, v⟫ := by
  have hdet : (gram ℝ ⇑b).det ≠ 0 :=
    (det_gram_ne_zero_iff_linearIndependent).mpr b.linearIndependent
  set c : ι → ℝ := fun l ↦ b.repr v l with hc
  have hv : v = ∑ l, c l • b l := (b.sum_repr v).symm
  have hinner : (fun k ↦ ⟪b k, v⟫) = gram ℝ ⇑b *ᵥ c := by
    funext k
    conv_lhs => rw [hv]
    rw [inner_sum]
    simp only [inner_smul_right, mulVec, dotProduct, gram_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [mul_comm]
  have hc' : c = (gram ℝ ⇑b)⁻¹ *ᵥ (fun k ↦ ⟪b k, v⟫) := by
    rw [hinner, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec]
  have := congrFun hc' i
  simpa [mulVec, dotProduct] using this

omit [FiniteDimensional ℝ V] in
/-- **Trace in a basis with Gram matrix `G`**: `tr A = Σᵢ Σⱼ (G⁻¹)ᵢⱼ ⟪A bᵢ, bⱼ⟫`. -/
theorem trace_eq_sum_gram_inv (b : Module.Basis ι ℝ V) (A : V →L[ℝ] V) :
    LinearMap.trace ℝ V (A : V →ₗ[ℝ] V) =
      ∑ i, ∑ j, (gram ℝ ⇑b)⁻¹ i j * ⟪A (b i), b j⟫ := by
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, basis_repr_eq_sum_gram_inv]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm]
  rfl

end Trace

/-! ### The Hessian in the chart -/

section Hessian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [T2Space M]

local notation "cov" => CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M

/-- The chart expression `F = f ∘ φ⁻¹` of `f` in the preferred chart at `x`. -/
abbrev chartFun (f : M → ℝ) (x : M) : E → ℝ := f ∘ (extChartAt 𝓘(ℝ, E) x).symm

/-- The **chart Hessian** `H(u, v) = D²F(a)(u, v) - DF(a)(Γ(a)(u, v))`, `a = φ x`. -/
def chartHess (f : M → ℝ) (x : M) (u v : E) : ℝ :=
  fderiv ℝ (fderiv ℝ (chartFun (E := E) f x)) (extChartAt 𝓘(ℝ, E) x x) u v -
    fderiv ℝ (chartFun (E := E) f x) (extChartAt 𝓘(ℝ, E) x x)
      (christoffelBilin x (extChartAt 𝓘(ℝ, E) x x) u v)

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] [T2Space M] in
lemma contDiffAt_chartFun {f : M → ℝ} {x : M} (hf : CMDiffAt 2 f x) :
    ContDiffAt ℝ 2 (chartFun (E := E) f x) (extChartAt 𝓘(ℝ, E) x x) := by
  have hx : x ∈ (extChartAt 𝓘(ℝ, E) x).source := mem_extChartAt_source x
  have h1 := (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := 2) x).contMDiffAt
    ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
  have h2 : CMDiffAt 2 (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) :=
    ContMDiffAt.comp_of_eq hf h1 ((extChartAt 𝓘(ℝ, E) x).left_inv hx)
  exact contMDiffAt_iff_contDiffAt.mp h2

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [T2Space M] in
set_option backward.isDefEq.respectTransparency false in
/-- `df_x(v) = DF(φ x)(v)` (the chart at `x` has the identity differential at `x`). -/
lemma mvfderiv_eq_chart {f : M → ℝ} {x : M} (hf : MDiffAt f x) (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) f x v = fderiv ℝ (chartFun (E := E) f x) (extChartAt 𝓘(ℝ, E) x x) v := by
  have hx : x ∈ (extChartAt 𝓘(ℝ, E) x).source := mem_extChartAt_source x
  have htgt : extChartAt 𝓘(ℝ, E) x x ∈ (extChartAt 𝓘(ℝ, E) x).target :=
    mem_extChartAt_target x
  have hsymm : MDiffAt (extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x x) := by
    have h1 := (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := 1) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds htgt)
    exact h1.mdifferentiableAt one_ne_zero
  have hf' : MDiffAt f ((extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x x)) := by
    rwa [(extChartAt 𝓘(ℝ, E) x).left_inv hx]
  have hF : DifferentiableAt ℝ (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) :=
    mdifferentiableAt_iff_differentiableAt.mp (hf'.comp _ hsymm)
  rw [mvfderiv_congr_of_eventuallyEq (eventuallyEq_comp_extChartAt (E := E) f x),
    mvfderiv_comp_extChartAt hx hF]
  congr 1
  have h := (hasMFDerivAt_extChartAt (I := 𝓘(ℝ, E)) (mem_chart_source E x)).mfderiv
  rw [h, mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source E x)]
  exact tangentCoordChange_self (mem_extChartAt_source x)

set_option backward.isDefEq.respectTransparency false in
/-- **The Hessian quadratic form in the chart**:
`⟪Hess f(v), v⟫ = D²F(a)(v, v) - DF(a)(Γ(a)(v, v))`. -/
theorem inner_rhess_self_eq_chart {f : M → ℝ} {x : M} (hf : CMDiffAt 2 f x)
    (v : TangentSpace 𝓘(ℝ, E) x) : ⟪rhess E f x v, v⟫ = chartHess (E := E) f x v v := by
  have hrange : range 𝓘(ℝ, E) = univ := ModelWithCorners.range_eq_univ _
  have hx : x ∈ (extChartAt 𝓘(ℝ, E) x).source := mem_extChartAt_source x
  set V := extend E v with hVdef
  have hV : MDiffAt (T% V) x := (contMDiffAt_extend_two x v).mdifferentiableAt two_ne_zero
  have hVx : V x = v := extend_apply_self _ _
  have hG := mdifferentiableAt_rgrad (E := E) hf
  have h1 := mvfderiv_inner_eq_cov V hG hV
  have hfun : (fun z ↦ ⟪rgrad (E := E) f z, V z⟫) = fun z ↦ mvfderiv 𝓘(ℝ, E) f z (V z) :=
    funext fun z ↦ inner_rgrad f z (V z)
  rw [hfun] at h1
  -- `V(Vf)(x)` in the chart
  set W := coordVF x V with hW
  have hF2 := contDiffAt_chartFun (E := E) hf
  have hdW : DifferentiableAt ℝ W (extChartAt 𝓘(ℝ, E) x x) := differentiableAt_coordVF hV
  have hWa : W (extChartAt 𝓘(ℝ, E) x x) = v := (coordVF_self (x₀ := x) V).trans hVx
  have hdF : DifferentiableAt ℝ (fderiv ℝ (chartFun (E := E) f x)) (extChartAt 𝓘(ℝ, E) x x) :=
    (hF2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hVV : mvfderiv 𝓘(ℝ, E) (fun z ↦ mvfderiv 𝓘(ℝ, E) f z (V z)) x (V x) =
      fderiv ℝ (fderiv ℝ (chartFun (E := E) f x)) (extChartAt 𝓘(ℝ, E) x x) v v +
        fderiv ℝ (chartFun (E := E) f x) (extChartAt 𝓘(ℝ, E) x x)
          (fderiv ℝ W (extChartAt 𝓘(ℝ, E) x x) v) := by
    have hinv := isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, E)) (x := x) hx
    have hVx' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) x (V x) =
        W (extChartAt 𝓘(ℝ, E) x x) := by
      have h := (eventuallyEq_mpullback_mpullbackWithin_extChartAt (s := univ) (x := x) V)
      rw [nhdsWithin_univ] at h
      rw [hW, coordVF, h.self_of_nhds, mpullback_apply, hinv.self_apply_inverse]
    rw [mvfderiv_congr_of_eventuallyEq (eventuallyEq_mvfderiv_chart hf V)]
    rw [show (fun z ↦ fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) z
        (mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm V (range 𝓘(ℝ, E)) z)) =
        fun z ↦ fderiv ℝ (chartFun (E := E) f x) z (W z) from rfl]
    rw [mvfderiv_comp_extChartAt hx (hdF.clm_apply hdW), hVx', fderiv_clm_apply hdF hdW, hWa]
    simp [add_comm]
  -- `∇_V V (x)` in the chart
  have hcov : cov V x (V x) = fderiv ℝ W (extChartAt 𝓘(ℝ, E) x x) v +
      christoffelBilin x (extChartAt 𝓘(ℝ, E) x x) v v := by
    rw [leviCivitaConnection_eq_coord hV hV, hVx]
  have hdf : ∀ Z : TangentSpace 𝓘(ℝ, E) x, ⟪rgrad (E := E) f x, Z⟫ =
      fderiv ℝ (chartFun (E := E) f x) (extChartAt 𝓘(ℝ, E) x x) Z := fun Z ↦ by
    rw [inner_rgrad]
    exact mvfderiv_eq_chart (hf.mdifferentiableAt two_ne_zero) Z
  rw [hVV, hcov, hdf, map_add, hVx] at h1
  rw [rhess_apply, chartHess]
  linarith

omit [T2Space M] in
lemma chartHess_symm {f : M → ℝ} {x : M} (hf : CMDiffAt 2 f x) (u v : E) :
    chartHess (E := E) f x u v = chartHess (E := E) f x v u := by
  have hsymm := (contDiffAt_chartFun (E := E) hf).isSymmSndFDerivAt (by simp)
  rw [chartHess, chartHess, hsymm u v,
    christoffelBilin_comm (mem_extChartAt_target x) u v]

omit [T2Space M] in
lemma chartHess_add_add {f : M → ℝ} {x : M} (u v : E) :
    chartHess (E := E) f x (u + v) (u + v) = chartHess (E := E) f x u u +
      chartHess (E := E) f x u v + chartHess (E := E) f x v u + chartHess (E := E) f x v v := by
  have hy := mem_extChartAt_target (I := 𝓘(ℝ, E)) x
  have hr : ∀ a b c : E, christoffelBilin x (extChartAt 𝓘(ℝ, E) x x) a (b + c) =
      christoffelBilin x (extChartAt 𝓘(ℝ, E) x x) a b +
        christoffelBilin x (extChartAt 𝓘(ℝ, E) x x) a c := fun a b c ↦ by
    rw [christoffelBilin_comm hy, christoffelBilin_add_left hy, christoffelBilin_comm hy b,
      christoffelBilin_comm hy c]
  simp only [chartHess, map_add, add_apply, christoffelBilin_add_left hy, hr]
  ring

/-- **The polarized Hessian in the chart**: `⟪Hess f(u), v⟫ = H(u, v)`. -/
theorem inner_rhess_eq_chart {f : M → ℝ} {x : M} (hf : CMDiffAt 2 f x)
    (u v : TangentSpace 𝓘(ℝ, E) x) : ⟪rhess E f x u, v⟫ = chartHess (E := E) f x u v := by
  obtain ⟨g, hg, hgf⟩ := exists_contMDiff_eventuallyEq (k := 2) hf
  have hcongr : rhess E f x = rhess E g x := rhess_congr (hg x) hgf.symm
  have hsym := rhess_symm (E := E) hg x v u
  have h1 := inner_rhess_self_eq_chart hf (u + v)
  have h2 := inner_rhess_self_eq_chart hf u
  have h3 := inner_rhess_self_eq_chart hf v
  rw [hcongr] at h1 h2 h3 ⊢
  have h4 : chartHess (E := E) f x (u + v) (u + v) = _ := chartHess_add_add (E := E) u v
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, h4] at h1
  have h5 : ⟪v, rhess E g x u⟫ = ⟪rhess E g x u, v⟫ := real_inner_comm _ _
  have hs := chartHess_symm hf u v
  linarith

end Hessian

end IntermediateCurvature
