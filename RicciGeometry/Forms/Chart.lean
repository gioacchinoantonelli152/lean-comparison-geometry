module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Differential forms on a manifold: carrier, chart representatives, smoothness
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter
open scoped Manifold ContDiff Topology

namespace RicciGeometry

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- A `p`-covector at `x`: a continuous alternating `p`-linear form on `T_xM`. -/
abbrev FormAt (p : ℕ) (x : M) : Type _ := TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ

variable (M) in
/-- A (rough) `p`-form on `M`. -/
abbrev Form (p : ℕ) : Type _ := Π x : M, FormAt E p x

variable {E}

/-- Local representative of `om` in the preferred chart at `x` (pull-back by `φ_x⁻¹`). -/
def chartRep {p : ℕ} (om : Form E M p) (x : M) (y : E) : E [⋀^Fin p]→L[ℝ] ℝ :=
  (om ((extChartAt 𝓘(ℝ, E) x).symm y)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm y)

/-- Smooth `p`-form: every preferred-chart representative is `C^∞` on the chart target. -/
def IsSmoothForm {p : ℕ} (om : Form E M p) : Prop :=
  ∀ x : M, ContDiffOn ℝ ∞ (chartRep om x) (extChartAt 𝓘(ℝ, E) x).target

/-- Compact support. -/
def HasCompactSupportForm {p : ℕ} (om : Form E M p) : Prop :=
  ∃ K : Set M, IsCompact K ∧ ∀ z ∉ K, om z = 0

/-- The chart transition `φ_z ∘ φ_x⁻¹` is `C^∞` at every point of its source. -/
theorem contDiffAt_chartTrans (x z : M) {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).target)
    (hz : (extChartAt 𝓘(ℝ, E) x).symm y ∈ (extChartAt 𝓘(ℝ, E) z).source) :
    ContDiffAt ℝ ∞ (extChartAt 𝓘(ℝ, E) z ∘ (extChartAt 𝓘(ℝ, E) x).symm) y := by
  have h := contDiffWithinAt_ext_coord_change (I := 𝓘(ℝ, E)) (n := ∞) z x
    (y := y) ⟨hy, hz⟩
  simpa [contDiffWithinAt_univ] using h

theorem mfderiv_symm_chartTrans (x z : M) {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).target)
    (hz : (extChartAt 𝓘(ℝ, E) x).symm y ∈ (extChartAt 𝓘(ℝ, E) z).source) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm y =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) z).symm
        (extChartAt 𝓘(ℝ, E) z ((extChartAt 𝓘(ℝ, E) x).symm y))).comp
      (fderiv ℝ (extChartAt 𝓘(ℝ, E) z ∘ (extChartAt 𝓘(ℝ, E) x).symm) y) := by
  have hT := contDiffAt_chartTrans x z hy hz
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm y :=
    (mdifferentiableOn_extChartAt_symm (I := 𝓘(ℝ, E)) (x := x)).mdifferentiableAt
      ((isOpen_extChartAt_target x).mem_nhds hy)
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) z).symm
      (extChartAt 𝓘(ℝ, E) z ((extChartAt 𝓘(ℝ, E) x).symm y)) :=
    (mdifferentiableOn_extChartAt_symm (I := 𝓘(ℝ, E)) (x := z)).mdifferentiableAt
      ((isOpen_extChartAt_target z).mem_nhds ((extChartAt 𝓘(ℝ, E) z).map_source hz))
  have h3 : (extChartAt 𝓘(ℝ, E) x).symm =ᶠ[𝓝 y]
      (extChartAt 𝓘(ℝ, E) z).symm ∘ (extChartAt 𝓘(ℝ, E) z ∘ (extChartAt 𝓘(ℝ, E) x).symm) := by
    have hc : ContinuousAt (extChartAt 𝓘(ℝ, E) x).symm y :=
      (continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) x).continuousAt
        ((isOpen_extChartAt_target x).mem_nhds hy)
    filter_upwards [hc.preimage_mem_nhds ((isOpen_extChartAt_source z).mem_nhds hz)] with y' hy'
    exact ((extChartAt 𝓘(ℝ, E) z).left_inv hy').symm
  have hT' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E)
      (extChartAt 𝓘(ℝ, E) z ∘ (extChartAt 𝓘(ℝ, E) x).symm) y :=
    (hT.differentiableAt (by simp)).mdifferentiableAt
  have h4 := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) y h2 hT'
  have hm := ((hT.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt).mfderiv
  rw [h3.mfderiv_eq, h4, hm]
  rfl

/-- Transition law of the chart representatives: `ω_x = (φ_z ∘ φ_x⁻¹)^* ω_z`. -/
theorem chartRep_transition {p : ℕ} (om : Form E M p) (x z : M) {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).target)
    (hz : (extChartAt 𝓘(ℝ, E) x).symm y ∈ (extChartAt 𝓘(ℝ, E) z).source) :
    chartRep om x y =
      (chartRep om z (extChartAt 𝓘(ℝ, E) z ((extChartAt 𝓘(ℝ, E) x).symm y))).compContinuousLinearMap
        (fderiv ℝ (extChartAt 𝓘(ℝ, E) z ∘ (extChartAt 𝓘(ℝ, E) x).symm) y) := by
  have hX := (extChartAt 𝓘(ℝ, E) z).left_inv hz
  unfold chartRep
  rw [mfderiv_symm_chartTrans x z hy hz]
  ext m
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [hX]
  rfl

section Linear

omit [IsManifold 𝓘(ℝ, E) ∞ M]

variable {p : ℕ} (om eta : Form E M p) (x : M) (y : E)

@[simp] theorem chartRep_zero : chartRep (0 : Form E M p) x y = 0 := by
  ext m; exact rfl

theorem chartRep_add : chartRep (om + eta) x y = chartRep om x y + chartRep eta x y := by
  ext m; exact rfl

theorem chartRep_smul (c : ℝ) : chartRep (c • om) x y = c • chartRep om x y := by
  ext m; exact rfl

theorem chartRep_neg : chartRep (-om) x y = -chartRep om x y := by
  ext m; exact rfl

theorem chartRep_sub : chartRep (om - eta) x y = chartRep om x y - chartRep eta x y := by
  ext m; exact rfl

variable {om eta}

theorem isSmoothForm_zero : IsSmoothForm (0 : Form E M p) := fun x ↦ by
  exact (contDiffOn_const (c := (0 : E [⋀^Fin p]→L[ℝ] ℝ))).congr
    (fun y _ ↦ chartRep_zero x y)

theorem IsSmoothForm.add (h : IsSmoothForm om) (h' : IsSmoothForm eta) :
    IsSmoothForm (om + eta) := fun x ↦ by
  have := (h x).add (h' x)
  convert this using 1
  ext y; simp [chartRep_add]

theorem IsSmoothForm.smul (c : ℝ) (h : IsSmoothForm om) : IsSmoothForm (c • om) := fun x ↦ by
  have := (h x).const_smul c
  convert this using 1
  ext y; simp [chartRep_smul]

theorem IsSmoothForm.neg (h : IsSmoothForm om) : IsSmoothForm (-om) := fun x ↦ by
  have := (h x).neg
  convert this using 1
  ext y; simp [chartRep_neg]

theorem IsSmoothForm.sub (h : IsSmoothForm om) (h' : IsSmoothForm eta) :
    IsSmoothForm (om - eta) := fun x ↦ by
  have := (h x).sub (h' x)
  convert this using 1
  ext y; simp [chartRep_sub]

end Linear

end RicciGeometry
