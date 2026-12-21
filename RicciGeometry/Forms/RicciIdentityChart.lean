module

public import RicciGeometry.Forms.CovariantHess
public import RicciGeometry.Forms.RicciIdentityAlg

/-!
# The second covariant derivative of a form in a chart

`covChartOp om x y = D ω̂(y) - Γ(y)·ω̂(y)` is the chart expression of `∇ω` (as a map `E → (E →L Λ^p)`)
in the preferred chart at `x`. `formHess_eq_covChartOp` shows that `formHess om x u v` equals
`(D covChartOp)(u) v - Γ(u)·covChartOp(v) - covChartOp(Γ(u,v))`, an expression that does not depend
on the extension used in the definition of `formHess`.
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

open IntermediateCurvature (coordVF)

-- Instance shortcuts for nested continuous-linear-map spaces.
local instance instNACGChartH8 {p : ℕ} :
    NormedAddCommGroup ((E →L[ℝ] E) →L[ℝ] (E [⋀^Fin p]→L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- Chart expression of `∇ω` in the preferred chart at `x`:
`y ↦ (u ↦ D ω̂(y) u - Σᵢ ω̂(y)(…, Γ(y)(wᵢ, u), …))`. -/
def covChartOp {p : ℕ} (om : Form E M p) (x : M) (y : E) :
    E →L[ℝ] (E [⋀^Fin p]→L[ℝ] ℝ) :=
  fderiv ℝ (chartRep om x) y -
    ((derivActL (V := E) (p := p)).flip (chartRep om x y)).comp (christoffelCLM x y)

theorem covChartOp_apply {p : ℕ} (om : Form E M p) (x : M) (y u : E) :
    covChartOp om x y u =
      fderiv ℝ (chartRep om x) y u - derivAct (christoffelCLM x y u) (chartRep om x y) := rfl

theorem formCov_eq_covChartOp {p : ℕ} (om : Form E M p) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    formCov om x v = covChartOp om x (extChartAt 𝓘(ℝ, E) x x) (v : E) := by
  refine Eq.trans ?_ (covChartOp_apply om x _ v).symm
  rw [chartRep_center]
  rfl

theorem chartRep_formCov_eq_covChartOp {p : ℕ} {om : Form E M p} (h : IsSmoothForm om)
    (V : Π z : M, TangentSpace 𝓘(ℝ, E) z) (x : M) {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).target) :
    chartRep (fun z ↦ formCov om z (V z)) x y = covChartOp om x y (coordVF x V y) := by
  rw [chartRep_formCov h V x hy]
  rfl

theorem differentiableAt_covChartOp {p : ℕ} {om : Form E M p} (h : IsSmoothForm om) (x : M) :
    DifferentiableAt ℝ (covChartOp om x) (extChartAt 𝓘(ℝ, E) x x) := by
  have hy := mem_extChartAt_target (I := 𝓘(ℝ, E)) x
  have ho := (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x)
  have hc : ContDiffAt ℝ ∞ (chartRep om x) (extChartAt 𝓘(ℝ, E) x x) :=
    (h x _ hy).contDiffAt (ho.mem_nhds hy)
  have h1 : DifferentiableAt ℝ (fderiv ℝ (chartRep om x)) (extChartAt 𝓘(ℝ, E) x x) :=
    (hc.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hG : DifferentiableAt ℝ (christoffelCLM (E := E) x) (extChartAt 𝓘(ℝ, E) x x) :=
    ((contDiffOn_christoffelCLM x).contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun y ↦ (derivActL (V := E) (p := p)).flip (chartRep om x y))
      (extChartAt 𝓘(ℝ, E) x x) :=
    ((derivActL (V := E) (p := p)).flip.differentiableAt).comp _ (hc.differentiableAt (by simp))
  exact h1.sub (h2.clm_comp hG)

/-- **`formHess` in a chart.** `∇²_{u,v} ω = D(∇ω)(u)(v) - Γ(u)·(∇ω)(v) - (∇ω)(Γ(u,v))` in the
preferred chart at `x`; in particular `formHess om x u v` does not depend on the extension of `v`. -/
theorem formHess_eq_covChartOp {p : ℕ} {om : Form E M p} (h : IsSmoothForm om) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    formHess om x u v =
      fderiv ℝ (covChartOp om x) (extChartAt 𝓘(ℝ, E) x x) (u : E) (v : E) -
        derivAct (V := E) (christoffelCLM x (extChartAt 𝓘(ℝ, E) x x) (u : E))
          (covChartOp om x (extChartAt 𝓘(ℝ, E) x x) (v : E)) -
        covChartOp om x (extChartAt 𝓘(ℝ, E) x x)
          (christoffelCLM x (extChartAt 𝓘(ℝ, E) x x) (u : E) (v : E)) := by
  set y₀ := extChartAt 𝓘(ℝ, E) x x with hy₀
  set V : Π z : M, TangentSpace 𝓘(ℝ, E) z := extend E v with hV
  set U : Π z : M, TangentSpace 𝓘(ℝ, E) z := extend E u with hU
  have hVd : MDiffAt (T% V) x := mdifferentiableAt_extend_tangent x v
  have hUd : MDiffAt (T% U) x := mdifferentiableAt_extend_tangent x u
  have hVc : DifferentiableAt ℝ (coordVF x V) y₀ := IntermediateCurvature.differentiableAt_coordVF hVd
  have hT := differentiableAt_covChartOp h x
  have hVx : V x = v := extend_apply_self E v
  have hUx : U x = u := extend_apply_self E u
  have hVy : coordVF x V y₀ = (v : E) := by
    rw [hy₀, IntermediateCurvature.coordVF_self]; exact hVx
  have hUy : coordVF x U y₀ = (u : E) := by
    rw [hy₀, IntermediateCurvature.coordVF_self]; exact hUx
  have hev : chartRep (fun z ↦ formCov om z (V z)) x =ᶠ[𝓝 y₀]
      fun y ↦ covChartOp om x y (coordVF x V y) := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x).mem_nhds
      (mem_extChartAt_target x)] with y hy
    exact chartRep_formCov_eq_covChartOp h V x hy
  have hfd : fderiv ℝ (chartRep (fun z ↦ formCov om z (V z)) x) y₀ (u : E) =
      covChartOp om x y₀ (fderiv ℝ (coordVF x V) y₀ (u : E)) +
        fderiv ℝ (covChartOp om x) y₀ (u : E) (v : E) := by
    rw [hev.fderiv_eq, fderiv_clm_apply hT hVc]
    exact congrArg (fun t ↦ covChartOp om x y₀ (fderiv ℝ (coordVF x V) y₀ (u : E)) +
      fderiv ℝ (covChartOp om x) y₀ (u : E) t) hVy
  have hΓ : ∀ a b : E, christoffelCLM x y₀ a b = IntermediateCurvature.christoffelBilin x y₀ a b :=
    fun a b ↦ by
    rw [christoffelCLM_apply, IntermediateCurvature.christoffelLin_apply (mem_extChartAt_target x),
      IntermediateCurvature.christoffelBilin_comm (mem_extChartAt_target x)]
  have hcv : ((cov V x u : TangentSpace 𝓘(ℝ, E) x) : E) =
      fderiv ℝ (coordVF x V) y₀ (u : E) + christoffelCLM x y₀ (u : E) (v : E) := by
    have := IntermediateCurvature.coordVF_leviCivitaConnection (x₀ := x) (z := x)
      (mem_chart_source E x) hUd hVd
    rw [hUx, hUy, hVy] at this
    exact ((tangentCoordChange_self (mem_extChartAt_source x)).symm.trans this).trans
      (congrArg (fun t ↦ fderiv ℝ (coordVF x V) y₀ (u : E) + t) (hΓ u v).symm)
  have e1 : formCov (fun z ↦ formCov om z (V z)) x u =
      fderiv ℝ (chartRep (fun z ↦ formCov om z (V z)) x) y₀ (u : E) -
        derivAct (V := E) (christoffelCLM x y₀ (u : E)) (covChartOp om x y₀ (v : E)) := by
    show _ - derivAct (V := E) (christoffelAt x u) (formCov om x (V x)) = _
    rw [hVx, formCov_eq_covChartOp]
    rfl
  unfold formHess
  rw [e1, formCov_eq_covChartOp om x (cov V x u), hcv, hfd, map_add]
  abel

end RicciGeometry
