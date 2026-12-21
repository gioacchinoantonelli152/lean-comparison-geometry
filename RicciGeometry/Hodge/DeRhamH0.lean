module

public import RicciGeometry.Hodge.DeRham
public import Mathlib.Topology.LocallyConstant.Algebra

/-!
# `H⁰_dR(M)` is the space of locally constant functions

Lecture notes, Section 5: `H⁰_dR(M)` consists of the closed
`0`-forms. A smooth `0`-form `f` has `d f = 0` iff `f` is locally constant.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter
open scoped Manifold ContDiff Topology

namespace RicciGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The `0`-form `x ↦ f x` of a function `f : M → ℝ`. -/
def constForm (f : M → ℝ) : Form E M 0 := fun z ↦
  ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, E) z) (Fin 0) (f z)

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Chart representative of a `0`-form. -/
theorem chartRep_zero_degree (om : Form E M 0) (x : M) (y : E) :
    chartRep om x y = ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0)
      (om ((extChartAt 𝓘(ℝ, E) x).symm y) Fin.elim0) := by
  ext m
  show om _ _ = om _ _
  congr 1
  exact Subsingleton.elim _ _

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Chart representative of `constForm f`. -/
theorem chartRep_constForm (f : M → ℝ) (x : M) (y : E) :
    chartRep (constForm (E := E) f) x y = ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0)
      (f ((extChartAt 𝓘(ℝ, E) x).symm y)) := by
  rw [chartRep_zero_degree]
  rfl

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A locally constant function is locally constant in every preferred chart. -/
theorem eventuallyEq_comp_symm {f : M → ℝ} (hf : IsLocallyConstant f) (x : M) {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).target) :
    (fun y' ↦ f ((extChartAt 𝓘(ℝ, E) x).symm y')) =ᶠ[𝓝 y]
      fun _ ↦ f ((extChartAt 𝓘(ℝ, E) x).symm y) := by
  have hc : ContinuousAt (extChartAt 𝓘(ℝ, E) x).symm y :=
    (continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) x).continuousAt
      ((isOpen_extChartAt_target x).mem_nhds hy)
  exact hc.eventually ((IsLocallyConstant.iff_eventually_eq f).1 hf _)

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The chart representative of `constForm f` is locally constant. -/
theorem chartRep_constForm_eventuallyEq {f : M → ℝ} (hf : IsLocallyConstant f) (x : M) {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).target) :
    chartRep (constForm (E := E) f) x =ᶠ[𝓝 y] fun _ ↦ chartRep (constForm (E := E) f) x y := by
  filter_upwards [eventuallyEq_comp_symm hf x hy] with y' h
  rw [chartRep_constForm, chartRep_constForm, h]

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The form of a locally constant function is smooth. -/
theorem isSmoothForm_constForm {f : M → ℝ} (hf : IsLocallyConstant f) :
    IsSmoothForm (constForm (E := E) f) := fun x y hy ↦
  ((contDiffAt_const (c := chartRep (constForm (E := E) f) x y)).congr_of_eventuallyEq
    (chartRep_constForm_eventuallyEq hf x hy)).contDiffWithinAt

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The form of a locally constant function is closed. -/
theorem formD_constForm {f : M → ℝ} (hf : IsLocallyConstant f) :
    formD (constForm (E := E) f) = 0 := by
  funext z
  have hy : extChartAt 𝓘(ℝ, E) z z ∈ (extChartAt 𝓘(ℝ, E) z).target :=
    mem_extChartAt_target z
  show ContinuousAlternatingMap.alternatizeUncurryFin
    (fderiv ℝ (chartRep (constForm (E := E) f) z) (extChartAt 𝓘(ℝ, E) z z)) = 0
  rw [(chartRep_constForm_eventuallyEq hf z hy).fderiv_eq]
  ext v
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]

/-- A smooth `0`-form with `d ω = 0` is (the form of) a locally constant function. -/
theorem isLocallyConstant_of_formD_eq_zero (om : Form E M 0) (hs : IsSmoothForm om)
    (hd : formD om = 0) : IsLocallyConstant (fun z ↦ om z Fin.elim0) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  set φ := extChartAt 𝓘(ℝ, E) x with hφ
  have hy0 : φ x ∈ φ.target := mem_extChartAt_target x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target x) _ hy0
  -- the function in the chart
  set g : E → ℝ := fun y ↦ (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).symm
    (chartRep om x y) with hg
  have hgy : ∀ y, g y = om (φ.symm y) Fin.elim0 := fun y ↦ by
    rw [hg]
    simp only
    rw [chartRep_zero_degree]
    exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).symm_apply_apply _
  have hgd : ContDiffOn ℝ ∞ g φ.target :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).symm.contDiff.comp_contDiffOn (hs x)
  have hder : ∀ y ∈ φ.target, fderiv ℝ g y = 0 := fun y hy ↦ by
    have h1 : extDeriv (chartRep om x) y = 0 := by
      have := chartRep_formD hs x hy
      rw [hd] at this
      rw [← this]
      exact chartRep_zero x y
    have h2 : (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (g y)) =
        chartRep om x := funext fun y' ↦ by rw [chartRep_zero_degree, hgy]
    rw [← h2, extDeriv_constOfIsEmpty] at h1
    ext v
    have h3 := DFunLike.congr_fun h1 (fun _ ↦ v)
    simpa using h3
  have hconst : ∀ y ∈ Metric.ball (φ x) r, g y = g (φ x) := fun y hy ↦
    (convex_ball (φ x) r).is_const_of_fderivWithin_eq_zero
      ((hgd.differentiableOn (by simp)).mono hball)
      (fun y' hy' ↦ by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hy']
        exact hder y' (hball hy')) hy (Metric.mem_ball_self hr)
  have hmem : ∀ᶠ z in 𝓝 x, φ z ∈ Metric.ball (φ x) r :=
    (continuousAt_extChartAt (I := 𝓘(ℝ, E)) x).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
  have hsrc : ∀ᶠ z in 𝓝 x, z ∈ φ.source := extChartAt_source_mem_nhds x
  filter_upwards [hmem, hsrc] with z hz hzs
  have h := hconst (φ z) hz
  rw [hgy, hgy, φ.left_inv hzs, φ.left_inv (mem_extChartAt_source x)] at h
  exact h

/-- A smooth `0`-form `ω` satisfies `d ω = 0` iff it is the form of a locally constant function. -/
theorem isSmoothForm_and_formD_eq_zero_iff (om : Form E M 0) :
    (IsSmoothForm om ∧ formD om = 0) ↔ ∃ f : M → ℝ, IsLocallyConstant f ∧ om = constForm f := by
  constructor
  · rintro ⟨hs, hd⟩
    refine ⟨fun z ↦ om z Fin.elim0, isLocallyConstant_of_formD_eq_zero om hs hd, ?_⟩
    funext z
    ext m
    show om z m = om z _
    congr 1
    exact Subsingleton.elim _ _
  · rintro ⟨f, hf, rfl⟩
    exact ⟨isSmoothForm_constForm hf, formD_constForm hf⟩

/-- `H⁰_dR(M) ≃ₗ[ℝ] C(M, ℝ)_{loc.const.}`: the closed smooth `0`-forms are exactly the locally
constant functions (lecture notes, Section 5: `H⁰_dR` consists of the closed `0`-forms). -/
def deRhamZeroEquivLocallyConstant (E M) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] :
    deRhamZero E M ≃ₗ[ℝ] LocallyConstant M ℝ where
  toFun om := ⟨fun z ↦ om.1.1 z Fin.elim0,
    isLocallyConstant_of_formD_eq_zero om.1.1 om.1.2 (mem_closedSmoothForms.1 om.2)⟩
  invFun f :=
    ⟨⟨constForm f, isSmoothForm_constForm f.isLocallyConstant⟩,
      mem_closedSmoothForms.2 (formD_constForm f.isLocallyConstant)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv om := by
    apply Subtype.ext
    apply Subtype.ext
    funext z
    ext m
    show om.1.1 z _ = om.1.1 z m
    congr 1
    exact Subsingleton.elim _ _
  right_inv f := by
    apply LocallyConstant.ext
    intro z
    rfl

end RicciGeometry
