module

public import RicciGeometry.Hodge.ParallelFormsAux
public import RicciGeometry.Forms.HodgeLapBasic
public import RicciGeometry.Forms.Prop47Aux
public import RicciGeometry.Forms.CovariantMetric
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Parallel forms

Lecture notes,
Section 5 (a parallel form is a smooth form with `∇ω = 0`).

* `IsParallelForm om`: `om` is smooth and `∇_v om = 0` for all `x`, `v`.
* `IsParallelForm.formD_eq_zero`, `.codiff_eq_zero`, `.hodgeLap_eq_zero`: parallel forms are harmonic
  (Lemma 4.3 (1), (2)).
* `IsParallelForm.formInner_self_const` (`M` connected): `|ω|²` is constant (metric compatibility).
* `parallelForms E M p`: the real vector space of parallel `p`-forms; on a connected nonempty `M`
  evaluation at a point is injective on it, so its dimension is at most `(n choose p)`
  (`finrank_parallelForms_le`).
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

/-- A *parallel* `p`-form: a smooth form with `∇ω = 0` (lecture notes, Section 5). -/
def IsParallelForm {p : ℕ} (om : Form E M p) : Prop :=
  IsSmoothForm om ∧ ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), formCov om x v = 0

variable {p : ℕ} {om : Form E M p}

theorem IsParallelForm.isSmoothForm (h : IsParallelForm om) : IsSmoothForm om := h.1

theorem IsParallelForm.formCov_eq_zero (h : IsParallelForm om) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) : formCov om x v = 0 := h.2 x v

/-- `dω = 0` for a parallel form (Lemma 4.3 (1)). -/
theorem IsParallelForm.formD_eq_zero (h : IsParallelForm om) : formD om = 0 := by
  funext x
  rw [formD_eq_sum_wedge_formCov h.1 x (onb x)]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [h.2 x (onb x j)]
  have := wedge1_smul_right (V := TangentSpace 𝓘(ℝ, E) x) (innerSL ℝ (onb x j)) 0
    (0 : FormAt E p x)
  simpa using this

/-- `δω = 0` for a parallel form of positive degree (Lemma 4.3 (2)). -/
theorem IsParallelForm.codiff_eq_zero {om : Form E M (p + 1)} (h : IsParallelForm om) :
    codiff om = 0 := by
  funext x
  show -∑ i, interior (onb x i) (formCov om x (onb x i)) = 0
  simp only [h.2 x]
  have hz : ∀ v : TangentSpace 𝓘(ℝ, E) x,
      (interior v (0 : FormAt E (p + 1) x) : FormAt E p x) = 0 := fun v ↦ by
    simpa using interior_smul (V := TangentSpace 𝓘(ℝ, E) x) v 0 (0 : FormAt E (p + 1) x)
  simp [hz]

/-- A parallel form is harmonic: `Δ_H ω = 0`. -/
theorem IsParallelForm.hodgeLap_eq_zero (h : IsParallelForm om) : hodgeLap p om = 0 := by
  cases p with
  | zero =>
    show codiff (formD om) = 0
    rw [h.formD_eq_zero]
    exact codiff_zero_form
  | succ q =>
    show formD (codiff om) + codiff (formD om) = 0
    rw [h.codiff_eq_zero, h.formD_eq_zero, formD_zero_form, codiff_zero_form, add_zero]

/-- On a connected manifold `|ω|²` is constant for a parallel form. -/
theorem IsParallelForm.formInner_self_const [ConnectedSpace M] (h : IsParallelForm om)
    (x y : M) : formInner (om x) (om x) = formInner (om y) (om y) := by
  have hf : IsLocallyConstant (fun z ↦ formInner (om z) (om z)) :=
    isLocallyConstant_of_mfderiv_eq_zero
      ((contMDiff_two_formInner_self h.1).of_le (by norm_num)) fun z v ↦ by
        rw [mfderiv_formInner h.1 h.1 z v, h.2 z v]
        simp [formInner, formToVec_zero]
  exact hf.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ x) (mem_univ y)

theorem IsParallelForm.zero : IsParallelForm (0 : Form E M p) :=
  ⟨isSmoothForm_zero, fun x v ↦ formCov_zero_form x v⟩

theorem IsParallelForm.add {eta : Form E M p} (h : IsParallelForm om) (h' : IsParallelForm eta) :
    IsParallelForm (om + eta) := by
  refine ⟨h.1.add h'.1, fun x v ↦ ?_⟩
  have hd : ∀ {z : Form E M p}, IsSmoothForm z →
      DifferentiableAt ℝ (chartRep z x) (extChartAt 𝓘(ℝ, E) x x) := fun {z} hz ↦
    ((hz x).contDiffAt ((isOpen_extChartAt_target x).mem_nhds
      (mem_extChartAt_target x))).differentiableAt (by simp)
  rw [formCov_add_form x (hd h.1) (hd h'.1) v, h.2 x v, h'.2 x v, add_zero]

theorem IsParallelForm.smul (c : ℝ) (h : IsParallelForm om) : IsParallelForm (c • om) := by
  refine ⟨h.1.smul c, fun x v ↦ ?_⟩
  have hd : DifferentiableAt ℝ (chartRep om x) (extChartAt 𝓘(ℝ, E) x x) :=
    ((h.1 x).contDiffAt ((isOpen_extChartAt_target x).mem_nhds
      (mem_extChartAt_target x))).differentiableAt (by simp)
  rw [formCov_smul_form x c hd v, h.2 x v, smul_zero]

variable (E M p) in
/-- The real vector space of parallel `p`-forms. -/
def parallelForms : Submodule ℝ (Form E M p) where
  carrier := {om | IsParallelForm om}
  add_mem' := fun ha hb ↦ IsParallelForm.add ha hb
  zero_mem' := IsParallelForm.zero
  smul_mem' := fun c _ h ↦ IsParallelForm.smul c h

theorem mem_parallelForms : om ∈ parallelForms E M p ↔ IsParallelForm om := Iff.rfl

/-- A parallel form on a connected manifold vanishing at one point vanishes identically. -/
theorem IsParallelForm.eq_zero_of_apply_eq_zero [ConnectedSpace M] (h : IsParallelForm om)
    {x : M} (hx : om x = 0) : om = 0 := by
  funext y
  have := h.formInner_self_const x y
  rw [hx] at this
  have h0 : formInner (om y) (om y) = 0 := by
    rw [← this]; simp [formInner, formToVec_zero]
  exact formInner_self_eq_zero.1 h0

/-- Evaluation at `x` as a linear map on parallel forms. -/
def parallelEval (x : M) : parallelForms E M p →ₗ[ℝ] FormAt E p x where
  toFun om := (om : Form E M p) x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem parallelEval_injective [ConnectedSpace M] (x : M) :
    Function.Injective (parallelEval (E := E) (M := M) (p := p) x) := by
  rw [injective_iff_map_eq_zero]
  intro om hom
  exact Subtype.ext (om.2.eq_zero_of_apply_eq_zero hom)

/-- On a connected nonempty manifold, the dimension of the space of parallel `p`-forms is at most
`(n choose p)`, `n = dim E`. -/
theorem finrank_parallelForms_le [ConnectedSpace M] [Nonempty M] :
    Module.finrank ℝ (parallelForms E M p) ≤ Nat.choose (Module.finrank ℝ E) p := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have hinj : Function.Injective ((formToVecₗ (E := E) (M := M) (p := p) (x := x)).comp
      (parallelEval (E := E) (M := M) (p := p) x)) :=
    formToVec_injective.comp (parallelEval_injective x)
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rw [exteriorPower.finrank_eq] at this
  exact this

/-- On a connected nonempty manifold, the space of parallel `p`-forms is finite-dimensional
(evaluation at a point is injective into a finite-dimensional space). -/
theorem finiteDimensional_parallelForms [ConnectedSpace M] [Nonempty M] :
    FiniteDimensional ℝ (parallelForms E M p) := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have hinj : Function.Injective ((formToVecₗ (E := E) (M := M) (p := p) (x := x)).comp
      (parallelEval (E := E) (M := M) (p := p) x)) :=
    formToVec_injective.comp (parallelEval_injective x)
  exact Module.Finite.of_injective _ hinj

end RicciGeometry
