module

public import RicciGeometry.Forms.RicciIdentityChart
public import RicciGeometry.Forms.WeitzAlgebra

/-!
# The Ricci identity on forms

`formHess_sub_formHess`: for a smooth `p`-form `ω`,
`∇²_{u,v} ω - ∇²_{v,u} ω = R_{u,v} ω`, where `R_{u,v} = curvAct u v` is the curvature acting on
forms as a derivation, `(R_{u,v} α)(Z) = -Σᵢ α(…, R(u,v)Zᵢ, …)` (printed p. 20).

Proof: `formHess_eq_covChartOp` writes `formHess` in the preferred chart at `x` with Christoffel
symbols; antisymmetrizing, the symmetric second derivative of `ω̂` and the symmetric Christoffel
terms cancel, leaving the coordinate curvature `chartRiemann` of `IntermediateCurvature` (`curvVec_eq_chartRiemann`).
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

open IntermediateCurvature (coordVF)

-- Instance shortcuts for nested continuous-linear-map spaces.
local instance instNACGChartH8b {p : ℕ} :
    NormedAddCommGroup ((E →L[ℝ] E) →L[ℝ] (E [⋀^Fin p]→L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedAddCommGroup

theorem fderiv_clm_apply_const {X W Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : X → (W →L[ℝ] Z)} {y : X} (hF : DifferentiableAt ℝ F y) (v : W) (u : X) :
    fderiv ℝ (fun y' ↦ F y' v) y u = fderiv ℝ F y u v := by
  rw [fderiv_clm_apply hF (differentiableAt_const v)]
  simp

/-- The derivative of `covChartOp` at the centre of the chart. -/
theorem fderiv_covChartOp_apply {p : ℕ} {om : Form E M p} (h : IsSmoothForm om) (x : M)
    (u v : E) :
    fderiv ℝ (covChartOp om x) (extChartAt 𝓘(ℝ, E) x x) u v =
      fderiv ℝ (fderiv ℝ (chartRep om x)) (extChartAt 𝓘(ℝ, E) x x) u v -
        derivAct (fderiv ℝ (christoffelCLM x) (extChartAt 𝓘(ℝ, E) x x) u v)
          (chartRep om x (extChartAt 𝓘(ℝ, E) x x)) -
        derivAct (christoffelCLM x (extChartAt 𝓘(ℝ, E) x x) v)
          (fderiv ℝ (chartRep om x) (extChartAt 𝓘(ℝ, E) x x) u) := by
  set y₀ := extChartAt 𝓘(ℝ, E) x x with hy₀
  have hy := mem_extChartAt_target (I := 𝓘(ℝ, E)) x
  have ho := (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x)
  have hT := differentiableAt_covChartOp h x
  have hc : ContDiffAt ℝ ∞ (chartRep om x) y₀ := (h x _ hy).contDiffAt (ho.mem_nhds hy)
  have hω1 : DifferentiableAt ℝ (chartRep om x) y₀ := hc.differentiableAt (by simp)
  have h1 : DifferentiableAt ℝ (fderiv ℝ (chartRep om x)) y₀ :=
    (hc.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hG : DifferentiableAt ℝ (christoffelCLM (E := E) x) y₀ :=
    ((contDiffOn_christoffelCLM x).contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)
  have hc : HasFDerivAt (fun y ↦ (derivActL (V := E) (p := p)).flip (chartRep om x y))
      ((derivActL (V := E) (p := p)).flip.comp (fderiv ℝ (chartRep om x) y₀)) y₀ :=
    (derivActL (V := E) (p := p)).flip.hasFDerivAt.comp y₀ hω1.hasFDerivAt
  have hA : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (chartRep om x) y v) y₀ :=
    h1.clm_apply (differentiableAt_const v)
  have hg := hG.hasFDerivAt.clm_apply (hasFDerivAt_const v y₀)
  have hcu := hc.clm_apply hg
  have e : (fun y ↦ covChartOp om x y v) = fun y ↦ fderiv ℝ (chartRep om x) y v -
      (derivActL (V := E) (p := p)).flip (chartRep om x y) (christoffelCLM x y v) :=
    funext fun y ↦ covChartOp_apply om x y v
  have hsub := hA.hasFDerivAt.sub hcu
  have key : fderiv ℝ (fun y ↦ fderiv ℝ (chartRep om x) y v -
      (derivActL (V := E) (p := p)).flip (chartRep om x y) (christoffelCLM x y v)) y₀ = _ :=
    hsub.fderiv
  rw [← fderiv_clm_apply_const hT v u, e, key]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_zero,
    ContinuousLinearMap.zero_apply, derivActL_apply, zero_add, sub_sub]
  rw [fderiv_clm_apply_const h1 v u]

theorem christoffelCLM_comm {x : M} (u v : E) :
    christoffelCLM x (extChartAt 𝓘(ℝ, E) x x) u v = christoffelCLM x (extChartAt 𝓘(ℝ, E) x x) v u := by
  rw [christoffelCLM_apply, christoffelCLM_apply,
    IntermediateCurvature.christoffelLin_apply (mem_extChartAt_target x),
    IntermediateCurvature.christoffelLin_apply (mem_extChartAt_target x),
    IntermediateCurvature.christoffelBilin_comm (mem_extChartAt_target x)]

theorem christoffelCLM_eq_bilin (x : M) (a b : E) :
    christoffelCLM x (extChartAt 𝓘(ℝ, E) x x) a b =
      IntermediateCurvature.christoffelBilin x (extChartAt 𝓘(ℝ, E) x x) a b := by
  rw [christoffelCLM_apply, IntermediateCurvature.christoffelLin_apply (mem_extChartAt_target x),
    IntermediateCurvature.christoffelBilin_comm (mem_extChartAt_target x)]

theorem fderiv_christoffelCLM_apply (x : M) (a u w : E) :
    fderiv ℝ (christoffelCLM (E := E) x) (extChartAt 𝓘(ℝ, E) x x) a u w =
      IntermediateCurvature.christoffelDeriv x (extChartAt 𝓘(ℝ, E) x x) a u w := by
  have ho := isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x
  have hy := mem_extChartAt_target (I := 𝓘(ℝ, E)) x
  have hG : DifferentiableAt ℝ (christoffelCLM (E := E) x) (extChartAt 𝓘(ℝ, E) x x) :=
    ((contDiffOn_christoffelCLM x).contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)
  have hGu : DifferentiableAt ℝ (fun y ↦ christoffelCLM x y u) (extChartAt 𝓘(ℝ, E) x x) :=
    hG.clm_apply (differentiableAt_const u)
  rw [← fderiv_clm_apply_const hG u a, ← fderiv_clm_apply_const hGu w a]
  have hev : (fun y ↦ christoffelCLM x y u w) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)]
      fun y ↦ IntermediateCurvature.christoffelBilin x y u w := by
    filter_upwards [ho.mem_nhds hy] with y hy'
    rw [christoffelCLM_apply, IntermediateCurvature.christoffelLin_apply hy',
      IntermediateCurvature.christoffelBilin_comm hy']
  rw [hev.fderiv_eq]
  rfl

/-- The curvature endomorphism `R(u,v)` in the preferred chart at `x`. -/
theorem curvTensor_op_eq_chart (x : M) (u v : E) :
    (fderiv ℝ (christoffelCLM x) (extChartAt 𝓘(ℝ, E) x x) u v -
        fderiv ℝ (christoffelCLM x) (extChartAt 𝓘(ℝ, E) x x) v u +
        (christoffelCLM x (extChartAt 𝓘(ℝ, E) x x) u).comp
          (christoffelCLM x (extChartAt 𝓘(ℝ, E) x x) v) -
        (christoffelCLM x (extChartAt 𝓘(ℝ, E) x x) v).comp
          (christoffelCLM x (extChartAt 𝓘(ℝ, E) x x) u) : E →L[ℝ] E) =
      LinearMap.toContinuousLinearMap ((IntermediateCurvature.curvTensor (E := E) x).op u v) := by
  refine ContinuousLinearMap.ext fun (w : E) ↦ ?_
  show @Eq E _ (IntermediateCurvature.curvVec x u v w)
  have h := IntermediateCurvature.curvVec_eq_chartRiemann (x₀ := x) u v w
  rw [h]
  unfold IntermediateCurvature.chartRiemann
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, fderiv_christoffelCLM_apply, christoffelCLM_eq_bilin]

/-- The chart expression of `formHess` (all in the model space `E`). -/
def hessChart {p : ℕ} (om : Form E M p) (x : M) (a b : E) : E [⋀^Fin p]→L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (chartRep om x)) (extChartAt 𝓘(ℝ, E) x x) a b -
        derivAct (fderiv ℝ (christoffelCLM x) (extChartAt 𝓘(ℝ, E) x x) a b)
          (chartRep om x (extChartAt 𝓘(ℝ, E) x x)) -
        derivAct (christoffelCLM x (extChartAt 𝓘(ℝ, E) x x) b)
          (fderiv ℝ (chartRep om x) (extChartAt 𝓘(ℝ, E) x x) a) -
        derivAct (christoffelCLM x (extChartAt 𝓘(ℝ, E) x x) a)
          (fderiv ℝ (chartRep om x) (extChartAt 𝓘(ℝ, E) x x) b -
            derivAct (christoffelCLM x (extChartAt 𝓘(ℝ, E) x x) b)
              (chartRep om x (extChartAt 𝓘(ℝ, E) x x))) -
        (fderiv ℝ (chartRep om x) (extChartAt 𝓘(ℝ, E) x x)
            (christoffelCLM x (extChartAt 𝓘(ℝ, E) x x) a b) -
          derivAct (christoffelCLM x (extChartAt 𝓘(ℝ, E) x x)
              (christoffelCLM x (extChartAt 𝓘(ℝ, E) x x) a b))
            (chartRep om x (extChartAt 𝓘(ℝ, E) x x)))

theorem formHess_eq_hessChart {p : ℕ} {om : Form E M p} (h : IsSmoothForm om) (x : M)
    (a b : E) : formHess om x a b = hessChart om x a b := by
  refine (formHess_eq_covChartOp h x a b).trans ?_
  rw [fderiv_covChartOp_apply h]
  simp only [covChartOp_apply]
  rfl

theorem hessChart_antisymm {p : ℕ} {om : Form E M p} (h : IsSmoothForm om) (x : M) (u v : E) :
    hessChart om x u v - hessChart om x v u =
      -derivAct (fderiv ℝ (christoffelCLM x) (extChartAt 𝓘(ℝ, E) x x) u v -
        fderiv ℝ (christoffelCLM x) (extChartAt 𝓘(ℝ, E) x x) v u +
        (christoffelCLM x (extChartAt 𝓘(ℝ, E) x x) u).comp
          (christoffelCLM x (extChartAt 𝓘(ℝ, E) x x) v) -
        (christoffelCLM x (extChartAt 𝓘(ℝ, E) x x) v).comp
          (christoffelCLM x (extChartAt 𝓘(ℝ, E) x x) u))
        (chartRep om x (extChartAt 𝓘(ℝ, E) x x)) := by
  have hy := mem_extChartAt_target (I := 𝓘(ℝ, E)) x
  have ho := (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x)
  have hc : ContDiffAt ℝ ∞ (chartRep om x) (extChartAt 𝓘(ℝ, E) x x) :=
    (h x _ hy).contDiffAt (ho.mem_nhds hy)
  have hS := hc.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  exact ricciChartAlg (V := E) (chartRep om x (extChartAt 𝓘(ℝ, E) x x))
    (fderiv ℝ (chartRep om x) (extChartAt 𝓘(ℝ, E) x x))
    (fun a b ↦ fderiv ℝ (fderiv ℝ (chartRep om x)) (extChartAt 𝓘(ℝ, E) x x) a b)
    (fun a b ↦ hS.eq a b)
    (christoffelCLM x (extChartAt 𝓘(ℝ, E) x x)) (fun a b ↦ christoffelCLM_comm a b)
    (fun a b ↦ fderiv ℝ (christoffelCLM x) (extChartAt 𝓘(ℝ, E) x x) a b) u v

/-- `curvAct` computed with the model-space norm structure on `T_xM = E`. -/
theorem curvAct_eq_derivAct_E {p : ℕ} {x : M} (u v : TangentSpace 𝓘(ℝ, E) x)
    (α : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) :
    curvAct u v α = -(derivAct (V := E)
      (LinearMap.toContinuousLinearMap ((IntermediateCurvature.curvTensor (E := E) x).op u v) :
        E →L[ℝ] E) (α : E [⋀^Fin p]→L[ℝ] ℝ) : E [⋀^Fin p]→L[ℝ] ℝ) := by
  refine ContinuousAlternatingMap.ext fun m ↦ ?_
  simp only [curvAct, ContinuousAlternatingMap.neg_apply, derivAct_apply]
  erw [ContinuousAlternatingMap.neg_apply, derivAct_apply]
  rfl

/-- **The Ricci identity on forms.** For a smooth `p`-form `ω` and `u, v ∈ T_xM`,
`∇²_{u,v} ω - ∇²_{v,u} ω = R_{u,v} ω`, with `R_{u,v} = curvAct u v` (`(R_{u,v}α)(Z) =
-Σᵢ α(…, R(u,v)Zᵢ, …)`). -/
theorem formHess_sub_formHess {p : ℕ} {om : Form E M p} (h : IsSmoothForm om) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    formHess om x u v - formHess om x v u = curvAct u v (om x) := by
  have e1 : formHess om x u v - formHess om x v u =
      hessChart om x (u : E) (v : E) - hessChart om x (v : E) (u : E) := by
    rw [formHess_eq_hessChart h x (u : E) (v : E), formHess_eq_hessChart h x (v : E) (u : E)]
    rfl
  rw [e1, hessChart_antisymm h x (u : E) (v : E), curvAct_eq_derivAct_E]
  have hR := curvTensor_op_eq_chart (E := E) x (u : E) (v : E)
  have hom : (om x : E [⋀^Fin p]→L[ℝ] ℝ) = chartRep om x (extChartAt 𝓘(ℝ, E) x x) :=
    (chartRep_center om x).symm
  rw [hom, hR]
  rfl

end RicciGeometry
