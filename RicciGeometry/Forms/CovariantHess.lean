module

public import RicciGeometry.Forms.CovariantAux

/-!
# The second covariant derivative of forms: `tensorCov` and `formHess`

`tensorCov T x v w = (∇_v T)(w) = ∇_v (T(W)) − T(∇_v W)` for `W = extend w`, and
`formHess om x u v = ∇²_{u,v} ω = ∇_u(∇_V ω) − ∇_{∇_u V} ω`, `V = extend v` (`= tensorCov (∇ω)`).
We prove that `formHess` is bilinear in `(u, v)`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter FiberBundle
open scoped Manifold ContDiff Topology

namespace RicciGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local notation "cov" => CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M

/-- `(∇_v T)(w) = ∇_v (T(W)) − T(∇_v W)`, `W = extend w`. -/
def tensorCov {p : ℕ} (T : TensorField (M := M) (E := E) p) (x : M)
    (v w : TangentSpace 𝓘(ℝ, E) x) : FormAt E p x :=
  formCov (fun z ↦ T z (extend E w z)) x v - T x (cov (extend E w) x v)

/-- Second covariant derivative `∇²_{u,v} ω = ∇_u(∇_V ω) − ∇_{∇_u V} ω`, `V = extend v`. -/
def formHess {p : ℕ} (om : Form E M p) (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) : FormAt E p x :=
  formCov (fun z ↦ formCov om z (extend E v z)) x u - formCov om x (cov (extend E v) x u)

theorem formHess_eq_tensorCov {p : ℕ} (om : Form E M p) (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    formHess om x u v = tensorCov (covTensor om) x u v := rfl

/-! ### `extend` is linear near its base point -/

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
theorem extend_eq_symmL (x : M) (v : TangentSpace 𝓘(ℝ, E) x) {z : M}
    (hz : z ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet) :
    extend E v z = (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL ℝ z
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).continuousLinearMapAt ℝ x v) := by
  rw [Trivialization.symmL_apply (R := ℝ) _ hz]
  have hx : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x
  rw [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply]
  simp only [hx, ↓reduceIte]
  rfl

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
theorem eventually_extend_add (x : M) (v v' : TangentSpace 𝓘(ℝ, E) x) :
    ∀ᶠ z in 𝓝 x, extend E (v + v') z = (extend E v + extend E v') z := by
  filter_upwards [(trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' x)] with z hz
  show extend E (v + v') z = extend E v z + extend E v' z
  rw [extend_eq_symmL x _ hz, extend_eq_symmL x _ hz, extend_eq_symmL x _ hz, map_add, map_add]

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
theorem eventually_extend_smul (x : M) (c : ℝ) (v : TangentSpace 𝓘(ℝ, E) x) :
    ∀ᶠ z in 𝓝 x, extend E (c • v) z = (c • extend E v) z := by
  filter_upwards [(trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' x)] with z hz
  show extend E (c • v) z = c • extend E v z
  rw [extend_eq_symmL x _ hz, extend_eq_symmL x _ hz, map_smul, map_smul]

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
theorem mdifferentiableAt_extend_tangent (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    MDiffAt (T% (extend E v)) x :=
  (IntermediateCurvature.contMDiffAt_extend_two (x := x) v).mdifferentiableAt two_ne_zero

/-! ### Linearity of `formCov` -/

theorem formCov_add_dir {p : ℕ} (om : Form E M p) (x : M) (v v' : TangentSpace 𝓘(ℝ, E) x) :
    formCov om x (v + v') = formCov om x v + formCov om x v' :=
  (covTensor om x).map_add v v'

theorem formCov_smul_dir {p : ℕ} (om : Form E M p) (x : M) (c : ℝ) (v : TangentSpace 𝓘(ℝ, E) x) :
    formCov om x (c • v) = c • formCov om x v :=
  (covTensor om x).map_smul c v

theorem formCov_congr {p : ℕ} {η η' : Form E M p} (x : M) (h : ∀ᶠ z in 𝓝 x, η z = η' z)
    (v : TangentSpace 𝓘(ℝ, E) x) : formCov η x v = formCov η' x v := by
  have h' : ∀ᶠ z in 𝓝 ((extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x x)), η z = η' z := by
    rwa [extChartAt_to_inv x]
  have hcont : ContinuousAt (extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x x) :=
    (continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) x).continuousAt
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
  have hc : chartRep η x =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)] chartRep η' x := by
    filter_upwards [hcont.eventually h'] with y hy
    show (η ((extChartAt 𝓘(ℝ, E) x).symm y)).compContinuousLinearMap _ =
      (η' ((extChartAt 𝓘(ℝ, E) x).symm y)).compContinuousLinearMap _
    rw [hy]
  have hx : η x = η' x := h.self_of_nhds
  unfold formCov
  rw [hc.fderiv_eq, hx]

section ChartAlgebra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℕ}

theorem covChart_add (A A' : V →L[ℝ] (V [⋀^Fin p]→L[ℝ] ℝ)) (Γ : V →L[ℝ] V)
    (a b : V [⋀^Fin p]→L[ℝ] ℝ) (w : V) :
    (A + A') w - derivAct Γ (a + b) = (A w - derivAct Γ a) + (A' w - derivAct Γ b) := by
  rw [derivAct_add_right, add_apply, add_sub_add_comm]

theorem covChart_smul (c : ℝ) (A : V →L[ℝ] (V [⋀^Fin p]→L[ℝ] ℝ)) (Γ : V →L[ℝ] V)
    (a : V [⋀^Fin p]→L[ℝ] ℝ) (w : V) :
    (c • A) w - derivAct Γ (c • a) = c • (A w - derivAct Γ a) := by
  rw [derivAct_smul_right, smul_apply, smul_sub]

end ChartAlgebra

theorem formCov_add_form {p : ℕ} {η η' : Form E M p} (x : M)
    (hd : DifferentiableAt ℝ (chartRep η x) (extChartAt 𝓘(ℝ, E) x x))
    (hd' : DifferentiableAt ℝ (chartRep η' x) (extChartAt 𝓘(ℝ, E) x x))
    (v : TangentSpace 𝓘(ℝ, E) x) :
    formCov (η + η') x v = formCov η x v + formCov η' x v := by
  have hs : chartRep (η + η') x = chartRep η x + chartRep η' x :=
    funext (chartRep_add η η' x)
  have := covChart_add (V := E) (fderiv ℝ (chartRep η x) (extChartAt 𝓘(ℝ, E) x x))
    (fderiv ℝ (chartRep η' x) (extChartAt 𝓘(ℝ, E) x x)) (christoffelAt x v)
    (η x : E [⋀^Fin p]→L[ℝ] ℝ) (η' x : E [⋀^Fin p]→L[ℝ] ℝ) v
  rw [← fderiv_add hd hd', ← hs] at this
  exact this

theorem formCov_smul_form {p : ℕ} {η : Form E M p} (x : M) (c : ℝ)
    (hd : DifferentiableAt ℝ (chartRep η x) (extChartAt 𝓘(ℝ, E) x x))
    (v : TangentSpace 𝓘(ℝ, E) x) :
    formCov (c • η) x v = c • formCov η x v := by
  have hs : chartRep (c • η) x = c • chartRep η x := funext (chartRep_smul η x · c)
  have := covChart_smul (V := E) c (fderiv ℝ (chartRep η x) (extChartAt 𝓘(ℝ, E) x x))
    (christoffelAt x v) (η x : E [⋀^Fin p]→L[ℝ] ℝ) v
  rw [← fderiv_const_smul hd, ← hs] at this
  exact this

/-! ### Bilinearity of `formHess` -/

theorem differentiableAt_chartRep_formCov_extend {p : ℕ} {om : Form E M p} (h : IsSmoothForm om)
    (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    DifferentiableAt ℝ (chartRep (fun z ↦ formCov om z (extend E v z)) x)
      (extChartAt 𝓘(ℝ, E) x x) := by
  have hcd := contDiffAt_coordVF (m := 2) (by simp) (mem_chart_source E x)
    (IntermediateCurvature.contMDiffAt_extend_two (x := x) v)
  exact (contDiffAt_chartRep_formCov (k := 2) (by simp) (by simp) h x
    (mem_extChartAt_target x) hcd).differentiableAt (by simp)

theorem formHess_add_left {p : ℕ} (om : Form E M p) (x : M) (u u' v : TangentSpace 𝓘(ℝ, E) x) :
    formHess om x (u + u') v = formHess om x u v + formHess om x u' v := by
  unfold formHess
  rw [formCov_add_dir, map_add, formCov_add_dir]
  exact add_sub_add_comm _ _ _ _

theorem formHess_smul_left {p : ℕ} (om : Form E M p) (x : M) (c : ℝ)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    formHess om x (c • u) v = c • formHess om x u v := by
  unfold formHess
  rw [formCov_smul_dir, map_smul, formCov_smul_dir]
  exact (smul_sub _ _ _).symm

theorem formHess_add_right {p : ℕ} {om : Form E M p} (h : IsSmoothForm om) (x : M)
    (u v v' : TangentSpace 𝓘(ℝ, E) x) :
    formHess om x u (v + v') = formHess om x u v + formHess om x u v' := by
  unfold formHess
  have hev : ∀ᶠ z in 𝓝 x, formCov om z (extend E (v + v') z) =
      (formCov om z (extend E v z) + formCov om z (extend E v' z)) :=
    (eventually_extend_add x v v').mono fun z hz ↦ by
      rw [hz]; exact formCov_add_dir om z _ _
  have e1 : formCov (fun z ↦ formCov om z (extend E (v + v') z)) x u =
      formCov (fun z ↦ formCov om z (extend E v z)) x u +
        formCov (fun z ↦ formCov om z (extend E v' z)) x u := by
    rw [formCov_congr (η' := (fun z ↦ formCov om z (extend E v z)) +
      (fun z ↦ formCov om z (extend E v' z))) x hev u]
    exact formCov_add_form x (differentiableAt_chartRep_formCov_extend h x v)
      (differentiableAt_chartRep_formCov_extend h x v') u
  have hcov := (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M).isCovariantDerivativeOn
    (s := Set.univ)
  have hW := mdifferentiableAt_extend_tangent x v
  have hW' := mdifferentiableAt_extend_tangent x v'
  have e2 : cov (extend E (v + v')) x u = cov (extend E v) x u + cov (extend E v') x u := by
    have h1 := hcov.congr_of_eventuallyEq (mdifferentiableAt_extend_tangent x (v + v'))
      (mdifferentiableAt_add_section hW hW') Filter.univ_mem (eventually_extend_add x v v')
    have h2 := hcov.add hW hW'
    rw [h1, h2]
    rfl
  rw [e1, e2, formCov_add_dir]
  exact add_sub_add_comm _ _ _ _

theorem formHess_smul_right {p : ℕ} {om : Form E M p} (h : IsSmoothForm om) (x : M) (c : ℝ)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    formHess om x u (c • v) = c • formHess om x u v := by
  unfold formHess
  have hev : ∀ᶠ z in 𝓝 x, formCov om z (extend E (c • v) z) =
      c • formCov om z (extend E v z) :=
    (eventually_extend_smul x c v).mono fun z hz ↦ by
      rw [hz]; exact formCov_smul_dir om z c _
  have e1 : formCov (fun z ↦ formCov om z (extend E (c • v) z)) x u =
      c • formCov (fun z ↦ formCov om z (extend E v z)) x u := by
    rw [formCov_congr (η' := c • (fun z ↦ formCov om z (extend E v z))) x hev u]
    exact formCov_smul_form x c (differentiableAt_chartRep_formCov_extend h x v) u
  have hcov := (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M).isCovariantDerivativeOn
    (s := Set.univ)
  have hW := mdifferentiableAt_extend_tangent x v
  have e2 : cov (extend E (c • v)) x u = c • cov (extend E v) x u := by
    have h1 := hcov.congr_of_eventuallyEq (mdifferentiableAt_extend_tangent x (c • v))
      (MDifferentiableAt.smul_const_section hW) Filter.univ_mem (eventually_extend_smul x c v)
    have h2 := hcov.smul_const c hW
    rw [h1, h2]
    rfl
  rw [e1, e2, formCov_smul_dir]
  exact (smul_sub _ _ _).symm

end RicciGeometry
