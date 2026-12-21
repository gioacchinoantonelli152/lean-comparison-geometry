module

public import RicciGeometry.Forms.Prop47Aux
public import RicciGeometry.Forms.Weitzenbock

/-!
# Proposition 4.7: the Bochner formula for forms

* `covNormSq ω x = |∇ω|²(x) = Σ_i ⟨∇_{e_i} ω, ∇_{e_i} ω⟩` for an orthonormal basis `(e_i)` of `T_xM`
  (basis independent; `formInner` is the Gram-determinant inner product);
* `inner_rhess_formInner_self`: `Hess(|ω|²)(v, w) = 2⟨∇²_{v,w} ω, ω⟩ + 2⟨∇_w ω, ∇_v ω⟩`
  (metric compatibility twice);
* `rlap_formInner_self_eq`: `Δ|ω|² = 2|∇ω|² − 2⟨∇*∇ω, ω⟩` with `Δ = rlap = div ∘ grad`;
* `half_rlap_formInner_self`: `½ Δ|ω|² = |∇ω|² − ⟨Δ_H ω, ω⟩ + ⟨R_p ω, ω⟩`, by the Weitzenböck formula;
* `half_rlap_formInner_self_one`: for `p = 1` the last term is `Ric(α♯, α♯)`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter FiberBundle
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local notation "cov" => CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M

/-- `|∇ω|²(x) = Σ_i ⟨∇_{e_i} ω, ∇_{e_i} ω⟩`, `(e_i)` an orthonormal basis of `T_xM`. -/
def covNormSq {p : ℕ} (om : Form E M p) (x : M) : ℝ :=
  ∑ i, formInner (formCov om x (onb x i)) (formCov om x (onb x i))

/-- `Hess(|ω|²)(v, w) = 2⟨∇²_{v,w} ω, ω⟩ + 2⟨∇_w ω, ∇_v ω⟩` (metric compatibility twice). -/
theorem inner_rhess_formInner_self {p : ℕ} {om : Form E M p} (h : IsSmoothForm om) (x : M)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    ⟪rhess E (fun z ↦ formInner (om z) (om z)) x v, w⟫ =
      2 * formInner (formHess om x v w) (om x) +
        2 * formInner (formCov om x w) (formCov om x v) := by
  set f : M → ℝ := fun z ↦ formInner (om z) (om z) with hf
  have hf2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f := contMDiff_two_formInner_self h
  have hW : MDiffAt (T% (extend E w)) x := mdifferentiableAt_extend_tangent x w
  have hG : MDiffAt (T% (rgrad (E := E) f)) x :=
    (contMDiff_rgrad hf2 x).mdifferentiableAt one_ne_zero
  have h1 := mvfderiv_inner_eq_cov (extend E v) hG hW
  simp only [extend_apply_self] at h1
  have hpt : ∀ (z : M) (u : TangentSpace 𝓘(ℝ, E) z),
      mvfderiv 𝓘(ℝ, E) f z u = 2 * formInner (formCov om z u) (om z) := by
    intro z u
    have e : mvfderiv 𝓘(ℝ, E) f z u = (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f z u) := rfl
    rw [e]
    refine (mfderiv_formInner h h z u).trans ?_
    rw [formInner_comm (om z) (formCov om z u)]
    ring
  have hLeq : ∀ z : M, ⟪rgrad (E := E) f z, extend E w z⟫ =
      2 * formInner (formCov om z (extend E w z)) (om z) := fun z ↦ by
    rw [inner_rgrad]; exact hpt z _
  have hF : (fun z ↦ formInner (formCov om z (extend E w z)) (om z)) =
      (1 / 2 : ℝ) • (fun z ↦ ⟪rgrad (E := E) f z, extend E w z⟫) := by
    funext z
    rw [Pi.smul_apply, hLeq z, smul_eq_mul]
    ring
  have hLd : MDiffAt (fun z ↦ ⟪rgrad (E := E) f z, extend E w z⟫) x :=
    MDifferentiableAt.inner_bundle hG hW
  have hm := const_smul_mfderiv hLd (1 / 2 : ℝ)
  have hFv : (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ)
      (fun z ↦ formInner (formCov om z (extend E w z)) (om z)) x v) =
      (1 / 2 : ℝ) * (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ)
        (fun z ↦ ⟪rgrad (E := E) f z, extend E w z⟫) x v) := by
    rw [hF, hm]
    rfl
  have hloc := mfderiv_formInner_loc (om := fun z ↦ formCov om z (extend E w z)) (eta := om) x
    (differentiableAt_chartRep_formCov_extend h x w)
    ((h.contDiffAt x (mem_extChartAt_target x)).differentiableAt (by simp)) v
  rw [hFv] at hloc
  have hHess : formCov (fun z ↦ formCov om z (extend E w z)) x v =
      formHess om x v w + formCov om x (cov (extend E w) x v) := by
    unfold formHess
    exact (sub_add_cancel _ _).symm
  rw [hHess, extend_apply_self, formInner_add_left] at hloc
  have hT2 : ⟪rgrad (E := E) f x, cov (extend E w) x v⟫ =
      2 * formInner (formCov om x (cov (extend E w) x v)) (om x) := by
    rw [inner_rgrad]; exact hpt x _
  have hL : (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ)
        (fun z ↦ ⟪rgrad (E := E) f z, extend E w z⟫) x v) =
      ⟪rhess E f x v, w⟫ + ⟪rgrad (E := E) f x, cov (extend E w) x v⟫ := h1
  have key : (1 / 2 : ℝ) * (⟪rhess E f x v, w⟫ + ⟪rgrad (E := E) f x, cov (extend E w) x v⟫) =
      formInner (formHess om x v w) (om x) +
        formInner (formCov om x (cov (extend E w) x v)) (om x) +
          formInner (formCov om x w) (formCov om x v) :=
    (congrArg (fun t : ℝ ↦ (1 / 2 : ℝ) * t) hL).symm.trans hloc
  linarith

/-- `Δ|ω|² = 2|∇ω|² − 2⟨∇*∇ω, ω⟩`, with `rlap = rdiv ∘ rgrad`. -/
theorem rlap_formInner_self_eq {p : ℕ} {om : Form E M p} (h : IsSmoothForm om) (x : M) :
    rlap E (fun z ↦ formInner (om z) (om z)) x =
      2 * covNormSq om x - 2 * formInner (roughLap om x) (om x) := by
  rw [rlap_eq, rdiv_eq_sum_inner _ x (onb x)]
  have hi : ∀ i, ⟪onb x i, cov (rgrad (E := E) (fun z ↦ formInner (om z) (om z))) x (onb x i)⟫ =
      2 * formInner (formHess om x (onb x i) (onb x i)) (om x) +
        2 * formInner (formCov om x (onb x i)) (formCov om x (onb x i)) := fun i ↦ by
    rw [real_inner_comm]
    exact inner_rhess_formInner_self h x _ _
  simp_rw [hi]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hr : formInner (roughLap om x) (om x) =
      -∑ i, formInner (formHess om x (onb x i) (onb x i)) (om x) := by
    unfold roughLap
    rw [formInner_neg_left, formInner_sum_left]
  rw [hr]
  unfold covNormSq
  ring

/-- **S10. Proposition 4.7** (p. 21): `½ Δ|ω|² = |∇ω|² − ⟨Δ_H ω, ω⟩ + ⟨R_p ω, ω⟩`. -/
theorem half_rlap_formInner_self {p : ℕ} (om : Form E M p) (h : IsSmoothForm om) (x : M) :
    (1 / 2 : ℝ) * rlap E (fun z ↦ formInner (om z) (om z)) x =
      covNormSq om x - formInner (hodgeLap p om x) (om x) + formInner (weitz p (om x)) (om x) := by
  rw [rlap_formInner_self_eq h x, hodgeLap_eq_roughLap_add_weitz om h x, formInner_add_left]
  ring

/-- The `1`-form `α` at `x` is `⟨u, ·⟩` iff `formToVec (α x) = u`, as a `1`-vector. -/
theorem formToVec_eq_ιMulti_one {x : M} (a : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ)
    (u : TangentSpace 𝓘(ℝ, E) x) (hu : ∀ v, a ![v] = ⟪u, v⟫) :
    formToVec a = exteriorPower.ιMulti ℝ 1 ![u] := by
  refine eq_of_inner_ιMulti fun v ↦ ?_
  have hv : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
  rw [inner_formToVec_ιMulti, hv]
  rw [IntermediateCurvature.inner_ιMulti_one, hu]

/-- **Proposition 4.7 for `p = 1`** (boxed, p. 22): with `α♯ = u` (`α(v) = ⟨u, v⟩`),
`½ Δ|α|² = |∇α|² − ⟨Δ_H α, α⟩ + Ric(α♯, α♯)`. -/
theorem half_rlap_formInner_self_one (om : Form E M 1) (h : IsSmoothForm om) (x : M)
    (u : TangentSpace 𝓘(ℝ, E) x) (hu : ∀ v, om x ![v] = ⟪u, v⟫) :
    (1 / 2 : ℝ) * rlap E (fun z ↦ formInner (om z) (om z)) x =
      covNormSq om x - formInner (hodgeLap 1 om x) (om x) + (curvTensor x).ricci u u := by
  rw [half_rlap_formInner_self om h x]
  congr 1
  have e := formToVec_eq_ιMulti_one (om x) u hu
  show ⟪formToVec (weitz 1 (om x)), formToVec (om x)⟫ = _
  rw [formToVec_weitz, e]
  exact IntermediateCurvature.inner_weitzenbockCurvature_one _ u u

end RicciGeometry
