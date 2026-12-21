module

public import IntermediateCurvature.Analysis.BochnerPointwise
public import IntermediateCurvature.Geometry.CutLocus2

/-!
# The elementary interior maximum principle (P4)

At an interior local maximum `x` of a function `f : M → ℝ`:

* `mvfderiv_eq_zero_of_isLocalMax`, `rgrad_eq_zero_of_isLocalMax`: `df_x = 0`, `∇f(x) = 0`
  (`f` differentiable at `x`);
* `inner_rhess_self_nonpos_of_isLocalMax`: `⟪Hess f(v), v⟫ ≤ 0` for every `v ∈ T_xM`;
* **`rlap_nonpos_of_isLocalMax`**: `Δf(x) ≤ 0`
  (`f` of class `C²` at `x`).

Route: in the chart at `x`, with `F = f ∘ φ⁻¹` (local maximum at `a = φ x`) and `V = extend v`,
`⟪Hess f(v), v⟫ = V(Vf)(x)` (metric compatibility and `∇f(x) = 0`), and
`V(Vf)(x) = D²F(a)(V̂, V̂) + DF(a)(DV̂ V̂) = D²F(a)(V̂, V̂) ≤ 0` (one-variable second-order condition
along `t ↦ a + t V̂(a)`). Then `Δf = tr Hess f = Σ ⟪Hess f(e_i), e_i⟫ ≤ 0`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter VectorField FiberBundle Function
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace IntermediateCurvature

/-! ### Euclidean second-order condition -/

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Second-order necessary condition** at a local maximum of a `C²` function on a normed space:
`D²F(a)(w, w) ≤ 0`. -/
theorem fderiv_fderiv_self_nonpos_of_isLocalMax {F : E → ℝ} {a : E} (hF : ContDiffAt ℝ 2 F a)
    (hmax : IsLocalMax F a) (w : E) : fderiv ℝ (fderiv ℝ F) a w w ≤ 0 := by
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ a + s • w) w s := fun s ↦ by
    simpa using ((hasDerivAt_id s).smul_const w).const_add a
  have hcont : Continuous fun s : ℝ ↦ a + s • w := by fun_prop
  have htend : Tendsto (fun s : ℝ ↦ a + s • w) (𝓝 0) (𝓝 a) := by
    simpa using hcont.tendsto 0
  have hFd : ∀ᶠ y in 𝓝 a, DifferentiableAt ℝ F y :=
    (hF.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt two_ne_zero
  have hd : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s ↦ -F (a + s • w))
      (-fderiv ℝ F (a + s • w) w) s := by
    filter_upwards [htend.eventually hFd] with s hs
    exact (hs.hasFDerivAt.comp_hasDerivAt s (hline s)).neg
  have hdF : DifferentiableAt ℝ (fderiv ℝ F) a :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hL : HasDerivAt (fun s : ℝ ↦ fderiv ℝ F (a + s • w)) (fderiv ℝ (fderiv ℝ F) a w) 0 := by
    have hD : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) a) (a + (0 : ℝ) • w) := by
      simpa using hdF.hasFDerivAt
    exact hD.comp_hasDerivAt 0 (hline 0)
  have hd2 : HasDerivAt (fun s : ℝ ↦ -fderiv ℝ F (a + s • w) w)
      (-fderiv ℝ (fderiv ℝ F) a w w) 0 := by
    have h0 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ F (a + s • w) w)
        (fderiv ℝ (fderiv ℝ F) a w w) 0 := by
      simpa using hL.clm_apply (hasDerivAt_const (0 : ℝ) w)
    exact h0.neg
  have hmin : ∀ᶠ s in 𝓝 (0 : ℝ), -F (a + (0 : ℝ) • w) ≤ -F (a + s • w) := by
    filter_upwards [htend.eventually hmax] with s hs
    simpa using hs
  have := (hasDerivAt_eq_zero_and_nonneg_of_localMin hd hd2 hmin).2
  linarith

end Euclidean

/-! ### First and second order conditions on a manifold -/

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
lemma isLocalMax_chart {f : M → ℝ} {x : M} (hmax : IsLocalMax f x) :
    IsLocalMax (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) := by
  have hx : (extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x x) = x :=
    (extChartAt 𝓘(ℝ, E) x).left_inv (mem_extChartAt_source x)
  have hmax' : IsLocalMax f ((extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x x)) := by
    rwa [hx]
  exact hmax'.comp_continuous (continuousAt_extChartAt_symm x)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
lemma eventuallyEq_comp_extChartAt (f : M → ℝ) (x : M) :
    f =ᶠ[𝓝 x] (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) ∘ extChartAt 𝓘(ℝ, E) x := by
  filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E)) x).mem_nhds
    (mem_extChartAt_source x)] with z hz
  show f z = f ((extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x z))
  rw [(extChartAt 𝓘(ℝ, E) x).left_inv hz]

omit [FiniteDimensional ℝ E] in
set_option backward.isDefEq.respectTransparency false in
/-- **First-order condition**: `df_x = 0` at a local maximum. -/
theorem mvfderiv_eq_zero_of_isLocalMax {f : M → ℝ} {x : M} (hf : MDiffAt f x)
    (hmax : IsLocalMax f x) (v : TangentSpace 𝓘(ℝ, E) x) : mvfderiv 𝓘(ℝ, E) f x v = 0 := by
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
    mvfderiv_comp_extChartAt hx hF, (isLocalMax_chart (E := E) hmax).fderiv_eq_zero]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- At a local maximum of a `C²` function, `V(Vf)(x) ≤ 0` for every vector field `V`
differentiable at `x`. -/
theorem mvfderiv_mvfderiv_nonpos_of_isLocalMax {f : M → ℝ} {x : M} (hf : CMDiffAt 2 f x)
    (hmax : IsLocalMax f x) {V : Π y : M, TangentSpace 𝓘(ℝ, E) y} (hV : MDiffAt (T% V) x) :
    mvfderiv 𝓘(ℝ, E) (fun y ↦ mvfderiv 𝓘(ℝ, E) f y (V y)) x (V x) ≤ 0 := by
  have hrange : range 𝓘(ℝ, E) = univ := ModelWithCorners.range_eq_univ _
  have hx : x ∈ (extChartAt 𝓘(ℝ, E) x).source := mem_extChartAt_source x
  have htgt : extChartAt 𝓘(ℝ, E) x x ∈ (extChartAt 𝓘(ℝ, E) x).target := mem_extChartAt_target x
  have hinv := isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, E)) (x := x) hx
  have hrn : range 𝓘(ℝ, E) ∈ 𝓝 (extChartAt 𝓘(ℝ, E) x x) := by rw [hrange]; exact univ_mem
  have hF2 : ContDiffAt ℝ 2 (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) := by
    have h1 := (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := 2) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds htgt)
    have h2 : CMDiffAt 2 (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) :=
      ContMDiffAt.comp_of_eq hf h1 ((extChartAt 𝓘(ℝ, E) x).left_inv hx)
    exact contMDiffAt_iff_contDiffAt.mp h2
  have hdW : DifferentiableAt ℝ
      (mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm V (range 𝓘(ℝ, E)))
      (extChartAt 𝓘(ℝ, E) x x) := by
    have := (hV.mdifferentiableWithinAt (s := univ)).differentiableWithinAt_mpullbackWithin_vectorField
    simp only [preimage_univ, univ_inter] at this
    exact this.differentiableAt hrn
  have hVx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) x (V x) =
      mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm V (range 𝓘(ℝ, E))
        (extChartAt 𝓘(ℝ, E) x x) := by
    have h := (eventuallyEq_mpullback_mpullbackWithin_extChartAt (s := univ) (x := x) V)
    rw [nhdsWithin_univ] at h
    rw [h.self_of_nhds, mpullback_apply, hinv.self_apply_inverse]
  have hdF : DifferentiableAt ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) x).symm))
      (extChartAt 𝓘(ℝ, E) x x) :=
    (hF2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hmaxF := isLocalMax_chart (E := E) hmax
  rw [mvfderiv_congr_of_eventuallyEq (eventuallyEq_mvfderiv_chart hf V),
    mvfderiv_comp_extChartAt hx (hdF.clm_apply hdW), hVx, fderiv_clm_apply hdF hdW,
    hmaxF.fderiv_eq_zero]
  simpa using fderiv_fderiv_self_nonpos_of_isLocalMax hF2 hmaxF _

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- **First-order condition**: `∇f(x) = 0` at a local maximum. -/
theorem rgrad_eq_zero_of_isLocalMax {f : M → ℝ} {x : M} (hf : MDiffAt f x)
    (hmax : IsLocalMax f x) : rgrad (E := E) f x = 0 := by
  refine (eq_rgrad_iff.2 fun v ↦ ?_).symm
  rw [inner_zero_left, mvfderiv_eq_zero_of_isLocalMax hf hmax]

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [T2Space M]

local notation "cov" => CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M

/-- **Second-order condition**: `⟪Hess f(v), v⟫ ≤ 0` at a local maximum of a `C²` function. -/
theorem inner_rhess_self_nonpos_of_isLocalMax {f : M → ℝ} {x : M} (hf : CMDiffAt 2 f x)
    (hmax : IsLocalMax f x) (v : TangentSpace 𝓘(ℝ, E) x) : ⟪rhess E f x v, v⟫ ≤ 0 := by
  have hV : MDiffAt (T% (extend E v)) x :=
    (contMDiffAt_extend_two x v).mdifferentiableAt two_ne_zero
  have hG := mdifferentiableAt_rgrad (E := E) hf
  have h0 := rgrad_eq_zero_of_isLocalMax (E := E) (hf.mdifferentiableAt two_ne_zero) hmax
  have h1 := mvfderiv_inner_eq_cov (extend E v) hG hV
  have hfun : (fun z ↦ ⟪rgrad (E := E) f z, extend E v z⟫) =
      fun z ↦ mvfderiv 𝓘(ℝ, E) f z (extend E v z) :=
    funext fun z ↦ inner_rgrad f z (extend E v z)
  rw [hfun, h0, inner_zero_left, add_zero] at h1
  have h2 := mvfderiv_mvfderiv_nonpos_of_isLocalMax hf hmax hV
  rw [h1] at h2
  simpa only [extend_apply_self, rhess_apply] using h2

/-- **Elementary maximum principle**: `Δf(x) ≤ 0` at a local maximum of a `C²` function. -/
theorem rlap_nonpos_of_isLocalMax {f : M → ℝ} {x : M} (hf : CMDiffAt 2 f x)
    (hmax : IsLocalMax f x) : rlap E f x ≤ 0 := by
  set b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)
  rw [rlap_eq_trace_rhess, trace_eq_sum_inner' _ b]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  rw [real_inner_comm]
  exact inner_rhess_self_nonpos_of_isLocalMax hf hmax (b i)

end Manifold

end IntermediateCurvature
