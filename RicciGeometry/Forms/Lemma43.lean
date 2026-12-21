module

public import RicciGeometry.Forms.CovariantMetric
public import RicciGeometry.Forms.CovariantHess
public import RicciGeometry.Forms.WeitzAlgebra

/-!
# Lemma 4.3: `d` and `δ` through the covariant derivative

* `formD_eq_sum_wedge_formCov`: `dω = Σ_j e^j ∧ ∇_{e_j} ω` for every orthonormal basis of
  `T_xM`; the Christoffel terms cancel by the symmetry `Γ(u,w) = Γ(w,u)` (torsion freeness).
* `codiff` is the frame formula `δω = -Σ_i ι_{e_i} ∇_{e_i} ω`, and `codiff_eq_sum` is its
  basis independence.
* `hodgeLap` is the Hodge Laplacian `Δ_H = dδ + δd` (`δd` on `0`-forms).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace RicciGeometry

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p : ℕ}

theorem derivAct_eq_fderivComp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {p : ℕ}
    (A : W →L[ℝ] W) (α : W [⋀^Fin p]→L[ℝ] ℝ) :
    derivAct A α = α.fderivCompContinuousLinearMap (ContinuousLinearMap.id ℝ W) A := rfl

/-- Linear algebra of the frame expansion: `Σ_j e^j ∧ (D e_j - T e_j) = alt D - alt T`. -/
theorem sum_wedge1_innerSL_sub {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (D T : V →L[ℝ] V [⋀^Fin p]→L[ℝ] ℝ) :
    ∑ j, wedge1 (innerSL ℝ (b j)) (D (b j) - T (b j)) =
      ContinuousAlternatingMap.alternatizeUncurryFin D -
        ContinuousAlternatingMap.alternatizeUncurryFin T := by
  have h : ∀ L : V →L[ℝ] V [⋀^Fin p]→L[ℝ] ℝ,
      ∑ j, wedge1 (innerSL ℝ (b j)) (L (b j)) = ContinuousAlternatingMap.alternatizeUncurryFin L := by
    intro L
    conv_rhs => rw [← sum_innerSL_smulRight b L]
    exact (map_sum (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℝ) _ _).symm
  simp only [wedge1_sub_right, Finset.sum_sub_distrib, h]

/-- Frame expansion with a cancelling term. -/
theorem alternatizeUncurryFin_eq_sum_wedge1 {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (D T : V →L[ℝ] V [⋀^Fin p]→L[ℝ] ℝ) (hT : ContinuousAlternatingMap.alternatizeUncurryFin T = 0)
    (F : V → V [⋀^Fin p]→L[ℝ] ℝ) (hF : ∀ v, F v = D v - T v) :
    ContinuousAlternatingMap.alternatizeUncurryFin D = ∑ j, wedge1 (innerSL ℝ (b j)) (F (b j)) := by
  simp only [hF, sum_wedge1_innerSL_sub, hT, sub_zero]

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- The Christoffel endomorphisms at the centre of the chart at `x`, linear in the direction. -/
def christoffelDirCLM (x : M) : E →L[ℝ] E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ christoffelAt x v
      map_add' := fun v v' ↦ by
        ext w
        simp only [christoffelAt, LinearMap.coe_toContinuousLinearMap', add_apply]
        rw [IntermediateCurvature.christoffelLin_apply (mem_extChartAt_target x),
          IntermediateCurvature.christoffelLin_apply (mem_extChartAt_target x),
          IntermediateCurvature.christoffelLin_apply (mem_extChartAt_target x),
          IntermediateCurvature.christoffelBilin_comm (mem_extChartAt_target x) w (v + v'),
          IntermediateCurvature.christoffelBilin_comm (mem_extChartAt_target x) w v,
          IntermediateCurvature.christoffelBilin_comm (mem_extChartAt_target x) w v',
          IntermediateCurvature.christoffelBilin_add_left (mem_extChartAt_target x)]
      map_smul' := fun c v ↦ by
        ext w
        simp only [christoffelAt, LinearMap.coe_toContinuousLinearMap', smul_apply,
          RingHom.id_apply]
        rw [IntermediateCurvature.christoffelLin_apply (mem_extChartAt_target x),
          IntermediateCurvature.christoffelLin_apply (mem_extChartAt_target x),
          IntermediateCurvature.christoffelBilin_comm (mem_extChartAt_target x) w (c • v),
          IntermediateCurvature.christoffelBilin_comm (mem_extChartAt_target x) w v,
          IntermediateCurvature.christoffelBilin_smul_left (mem_extChartAt_target x)] }

theorem christoffelDirCLM_apply (x : M) (v : E) : christoffelDirCLM x v = christoffelAt x v := rfl

/-- Torsion freeness: `Γ(u, w) = Γ(w, u)`. -/
theorem christoffelAt_symm (x : M) (u w : E) : christoffelAt x u w = christoffelAt x w u := by
  simp only [christoffelAt, LinearMap.coe_toContinuousLinearMap']
  rw [IntermediateCurvature.christoffelLin_apply (mem_extChartAt_target x),
    IntermediateCurvature.christoffelLin_apply (mem_extChartAt_target x),
    IntermediateCurvature.christoffelBilin_comm (mem_extChartAt_target x)]

/-- The torsion-free cancellation: the alternation of `v ↦ D_{Γ(·, v)} α` vanishes. -/
theorem alternatizeUncurryFin_derivAct_christoffel_eq_zero {p : ℕ} (x : M)
    (α : E [⋀^Fin p]→L[ℝ] ℝ) :
    ContinuousAlternatingMap.alternatizeUncurryFin
      ((α.fderivCompContinuousLinearMap (ContinuousLinearMap.id ℝ E)) ∘L christoffelDirCLM x) = 0 :=
  ContinuousAlternatingMap.alternatizeUncurryFin_fderivCompContinuousLinearMap_eq_zero α
    (ContinuousLinearMap.id ℝ E) (h := christoffelDirCLM x) (fun u w ↦ by
      rw [christoffelDirCLM_apply, christoffelDirCLM_apply]
      exact christoffelAt_symm x u w)

theorem formD_eq_alt {p : ℕ} (om : Form E M p) (x : M) :
    formD om x = (ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv ℝ (chartRep om x) (extChartAt 𝓘(ℝ, E) x x)) : E [⋀^Fin (p + 1)]→L[ℝ] ℝ) := rfl

theorem formCov_eq_sub {p : ℕ} (om : Form E M p) (x : M) (v : E) :
    (formCov om x v : E [⋀^Fin p]→L[ℝ] ℝ) =
      fderiv ℝ (chartRep om x) (extChartAt 𝓘(ℝ, E) x x) v -
        derivAct (V := E) (christoffelDirCLM x v) (om x : E [⋀^Fin p]→L[ℝ] ℝ) := by
  rw [christoffelDirCLM_apply]
  unfold formCov
  rfl

/-- The alternation does not see the choice between the model norm of `T_xM = E` and the
Riemannian norm (only the underlying maps matter). -/
theorem alternatizeUncurryFin_tangent_eq {p : ℕ} (x : M) (f : E →L[ℝ] E [⋀^Fin p]→L[ℝ] ℝ) :
    (ContinuousAlternatingMap.alternatizeUncurryFin
      (E := TangentSpace 𝓘(ℝ, E) x) (F := ℝ) f : FormAt E (p + 1) x) =
      (ContinuousAlternatingMap.alternatizeUncurryFin f : E [⋀^Fin (p + 1)]→L[ℝ] ℝ) := by
  ext w
  exact (ContinuousAlternatingMap.alternatizeUncurryFin_apply
      (E := TangentSpace 𝓘(ℝ, E) x) (F := ℝ) f w).trans
    (ContinuousAlternatingMap.alternatizeUncurryFin_apply f w).symm

/-- `v ↦ D_{Γ(·, v)} α` as a continuous linear map. -/
def christoffelAct (x : M) {p : ℕ} (α : E [⋀^Fin p]→L[ℝ] ℝ) : E →L[ℝ] E [⋀^Fin p]→L[ℝ] ℝ :=
  (α.fderivCompContinuousLinearMap (ContinuousLinearMap.id ℝ E)) ∘L christoffelDirCLM x

theorem christoffelAct_apply (x : M) {p : ℕ} (α : E [⋀^Fin p]→L[ℝ] ℝ) (v : E) :
    christoffelAct x α v = derivAct (V := E) (christoffelAt x v) α := by
  simp only [christoffelAct, ContinuousLinearMap.comp_apply, christoffelDirCLM_apply,
    derivAct_eq_fderivComp]

theorem formD_eq_alt_tangent {p : ℕ} (om : Form E M p) (x : M) :
    formD om x = (ContinuousAlternatingMap.alternatizeUncurryFin
      (E := TangentSpace 𝓘(ℝ, E) x) (F := ℝ)
      (fderiv ℝ (chartRep om x) (extChartAt 𝓘(ℝ, E) x x) :
        E →L[ℝ] E [⋀^Fin p]→L[ℝ] ℝ) : FormAt E (p + 1) x) :=
  (formD_eq_alt om x).trans (alternatizeUncurryFin_tangent_eq x _).symm

theorem alt_christoffelAct_tangent {p : ℕ} (x : M) (α : E [⋀^Fin p]→L[ℝ] ℝ) :
    (ContinuousAlternatingMap.alternatizeUncurryFin
      (E := TangentSpace 𝓘(ℝ, E) x) (F := ℝ) (christoffelAct (E := E) (M := M) x α) : FormAt E (p + 1) x) = 0 :=
  (alternatizeUncurryFin_tangent_eq x _).trans
    (alternatizeUncurryFin_derivAct_christoffel_eq_zero x α)

theorem formCov_eq_sub_act {p : ℕ} (om : Form E M p) (x : M) (v : E) :
    (formCov om x v : E [⋀^Fin p]→L[ℝ] ℝ) =
      (fderiv ℝ (chartRep om x) (extChartAt 𝓘(ℝ, E) x x) : E →L[ℝ] E [⋀^Fin p]→L[ℝ] ℝ) v -
        christoffelAct (E := E) (M := M) x (om x : E [⋀^Fin p]→L[ℝ] ℝ) v :=
  (formCov_eq_sub om x v).trans (congrArg (fun z ↦ (fderiv ℝ (chartRep om x)
    (extChartAt 𝓘(ℝ, E) x x) : E →L[ℝ] E [⋀^Fin p]→L[ℝ] ℝ) v - z)
      (christoffelAct_apply (E := E) (M := M) x (om x : E [⋀^Fin p]→L[ℝ] ℝ) v).symm)

/-- **Lemma 4.3 (1)** (S3): `dω = Σ_j e^j ∧ ∇_{e_j} ω` for every orthonormal basis of `T_xM`. -/
theorem formD_eq_sum_wedge_formCov {p : ℕ} {om : Form E M p} (_h : IsSmoothForm om) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) x)) :
    formD om x = ∑ j, wedge1 (innerSL ℝ (b j)) (formCov om x (b j)) := by
  let D : E →L[ℝ] E [⋀^Fin p]→L[ℝ] ℝ := fderiv ℝ (chartRep om x) (extChartAt 𝓘(ℝ, E) x x)
  exact (formD_eq_alt_tangent om x).trans
    (alternatizeUncurryFin_eq_sum_wedge1 (V := TangentSpace 𝓘(ℝ, E) x) b D
      (christoffelAct (E := E) (M := M) x (om x : E [⋀^Fin p]→L[ℝ] ℝ)) (alt_christoffelAct_tangent x _)
      (formCov om x) (fun v ↦ formCov_eq_sub_act om x v))

/-- The codifferential, by the frame formula `δω = -Σ_i ι_{e_i} ∇_{e_i} ω`. -/
def codiff {p : ℕ} (om : Form E M (p + 1)) : Form E M p := fun x ↦
  -∑ i, interior (onb x i) (formCov om x (onb x i))

/-- The Hodge Laplacian `Δ_H = dδ + δd` (on `0`-forms `δd`). -/
def hodgeLap : (p : ℕ) → Form E M p → Form E M p
  | 0, om => codiff (formD om)
  | _ + 1, om => formD (codiff om) + codiff (formD om)

/-- **Lemma 4.3 (2)** (S4): the frame formula for `δ` holds in every orthonormal basis. -/
theorem codiff_eq_sum {p : ℕ} (om : Form E M (p + 1)) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) x)) :
    codiff om x = -∑ i, interior (b i) (formCov om x (b i)) := by
  have hΦ := IntermediateCurvature.sum_bilin_orthonormalBasis
    (LinearMap.mk₂ ℝ (fun u v : TangentSpace 𝓘(ℝ, E) x ↦
      (interior u (formCov om x v) : FormAt E p x))
      (fun u u' v ↦ interior_add_left u u' _) (fun c u v ↦ interior_smul_left c u _)
      (fun u v v' ↦ by rw [formCov_add_dir, interior_add])
      (fun c u v ↦ by rw [formCov_smul_dir, interior_smul])) (onb x) b
  have hΦ' : ∑ i, interior (onb x i) (formCov om x (onb x i)) =
      ∑ k, interior (b k) (formCov om x (b k)) := hΦ
  exact congrArg Neg.neg hΦ'

end RicciGeometry
