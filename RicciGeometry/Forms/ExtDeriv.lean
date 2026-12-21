module

public import RicciGeometry.Forms.Chart

/-!
# The exterior derivative on a manifold

`formD om x` is Mathlib's `extDeriv` of the preferred-chart representative at `x`, evaluated at
`φ_x x`. We prove chart independence, smoothness of `d ω`, linearity and `d² = 0`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter
open scoped Manifold ContDiff Topology

namespace RicciGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Exterior derivative: Mathlib's `extDeriv` of the chart representative at `x`. -/
def formD {p : ℕ} (om : Form E M p) : Form E M (p + 1) := fun x ↦
  (extDeriv (chartRep om x) (extChartAt 𝓘(ℝ, E) x x) : E [⋀^Fin (p + 1)]→L[ℝ] ℝ)

variable {p : ℕ} {om eta : Form E M p}

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem IsSmoothForm.contDiffAt (h : IsSmoothForm om) (x : M) {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).target) : ContDiffAt ℝ ∞ (chartRep om x) y :=
  (h x).contDiffAt ((isOpen_extChartAt_target x).mem_nhds hy)

/-- Chart independence of `d`. -/
theorem formD_eq_chart (h : IsSmoothForm om) {x z : M}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x).source) :
    formD om z = (extDeriv (chartRep om x) (extChartAt 𝓘(ℝ, E) x z)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) z) := by
  set y0 := extChartAt 𝓘(ℝ, E) z z with hy0
  set T : E → E := extChartAt 𝓘(ℝ, E) x ∘ (extChartAt 𝓘(ℝ, E) z).symm with hTdef
  have hy0t : y0 ∈ (extChartAt 𝓘(ℝ, E) z).target := (extChartAt 𝓘(ℝ, E) z).map_source
    (mem_extChartAt_source z)
  have hli : (extChartAt 𝓘(ℝ, E) z).symm y0 = z := (extChartAt 𝓘(ℝ, E) z).left_inv
    (mem_extChartAt_source z)
  have hz' : (extChartAt 𝓘(ℝ, E) z).symm y0 ∈ (extChartAt 𝓘(ℝ, E) x).source := by
    rw [hli]; exact hz
  have hT : ContDiffAt ℝ ∞ T y0 := contDiffAt_chartTrans z x hy0t hz'
  have hTy : T y0 = extChartAt 𝓘(ℝ, E) x z := by simp only [hTdef, Function.comp_apply, hli]
  -- the representative at `z` is the pull-back of the representative at `x`
  have hev : chartRep om z =ᶠ[𝓝 y0] fun y ↦ (chartRep om x (T y)).compContinuousLinearMap
      (fderiv ℝ T y) := by
    have hc : ContinuousAt (extChartAt 𝓘(ℝ, E) z).symm y0 :=
      (continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) z).continuousAt
        ((isOpen_extChartAt_target z).mem_nhds hy0t)
    filter_upwards [(isOpen_extChartAt_target z).mem_nhds hy0t,
      hc.preimage_mem_nhds ((isOpen_extChartAt_source x).mem_nhds hz')] with y hy hy'
    exact chartRep_transition om z x hy hy'
  have hmem : T y0 ∈ (extChartAt 𝓘(ℝ, E) x).target := by
    rw [hTy]; exact (extChartAt 𝓘(ℝ, E) x).map_source hz
  have hpb := extDeriv_pullback (f := T) (x := y0)
    ((h.contDiffAt x hmem).differentiableAt (by simp)) hT (by simp)
  -- the derivative of the transition is the derivative of the chart `φ_x` at `z`
  have hd : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) z = fderiv ℝ T y0 := by
    have h3 : extChartAt 𝓘(ℝ, E) x =ᶠ[𝓝 z] T ∘ extChartAt 𝓘(ℝ, E) z := by
      filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E)) z).mem_nhds (mem_extChartAt_source (I := 𝓘(ℝ, E)) z)] with w hw
      show extChartAt 𝓘(ℝ, E) x w =
        extChartAt 𝓘(ℝ, E) x ((extChartAt 𝓘(ℝ, E) z).symm (extChartAt 𝓘(ℝ, E) z w))
      rw [(extChartAt 𝓘(ℝ, E) z).left_inv hw]
    have hTm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) T (extChartAt 𝓘(ℝ, E) z z) :=
      (hT.differentiableAt (by simp)).mdifferentiableAt
    have hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) z) z :=
      mdifferentiableAt_extChartAt (mem_chart_source E z)
    have hm := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) z hTm hf
    have hmeq := ((hT.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt).mfderiv
    rw [h3.mfderiv_eq, hm, mfderiv_extChartAt_self, hmeq]
    rfl
  have key : (extDeriv (chartRep om z) y0 : E [⋀^Fin (p + 1)]→L[ℝ] ℝ) =
      (extDeriv (chartRep om x) (extChartAt 𝓘(ℝ, E) x z)).compContinuousLinearMap
        (fderiv ℝ T y0) := by
    rw [hev.extDeriv_eq, hpb, hTy]
  rw [hd]
  exact key

/-- In the preferred chart at `x`, the representative of `d ω` is `d` of the representative of
`ω`, on the whole chart target. -/
theorem chartRep_formD (h : IsSmoothForm om) (x : M) :
    EqOn (chartRep (formD om) x) (extDeriv (chartRep om x)) (extChartAt 𝓘(ℝ, E) x).target := by
  intro y hy
  have hz : (extChartAt 𝓘(ℝ, E) x).symm y ∈ (extChartAt 𝓘(ℝ, E) x).source :=
    (extChartAt 𝓘(ℝ, E) x).map_target hy
  have hid : ∀ v : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x)
      ((extChartAt 𝓘(ℝ, E) x).symm y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm y v) = v := fun v ↦ by
    have h1 := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, E)) (x := x) hy
    have e : mfderiv[range 𝓘(ℝ, E)] (extChartAt 𝓘(ℝ, E) x).symm y =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm y := by
      rw [show Set.range (𝓘(ℝ, E) : E → E) = univ by simp]
      rw [mfderivWithin_univ]
    rw [e] at h1
    exact congrArg (fun L ↦ L v) h1
  show (formD om ((extChartAt 𝓘(ℝ, E) x).symm y)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm y) = extDeriv (chartRep om x) y
  rw [formD_eq_chart h hz]
  ext m
  show extDeriv (chartRep om x) (extChartAt 𝓘(ℝ, E) x ((extChartAt 𝓘(ℝ, E) x).symm y))
    (fun i ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) ((extChartAt 𝓘(ℝ, E) x).symm y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm y (m i))) =
    extDeriv (chartRep om x) y m
  rw [(extChartAt 𝓘(ℝ, E) x).right_inv hy]
  congr 1
  funext i
  exact hid _

/-- `d ω` is smooth for smooth `ω`. -/
theorem isSmoothForm_formD (h : IsSmoothForm om) : IsSmoothForm (formD om) := fun x ↦ by
  have h1 : ContDiffOn ℝ ∞ (extDeriv (chartRep om x)) (extChartAt 𝓘(ℝ, E) x).target :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ (n := p)).contDiff.comp_contDiffOn
      ((h x).fderiv_of_isOpen (isOpen_extChartAt_target x) (by simp))
  exact h1.congr (chartRep_formD h x)

/-- `d² = 0`. -/
theorem formD_formD (h : IsSmoothForm om) : formD (formD om) = 0 := by
  funext x
  have hev : chartRep (formD om) x =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)] extDeriv (chartRep om x) :=
    Filter.eventuallyEq_of_mem ((isOpen_extChartAt_target x).mem_nhds
      ((extChartAt 𝓘(ℝ, E) x).map_source (mem_extChartAt_source x))) (chartRep_formD h x)
  show (extDeriv (chartRep (formD om) x) (extChartAt 𝓘(ℝ, E) x x) : E [⋀^Fin (p + 1 + 1)]→L[ℝ] ℝ) =
    0
  rw [hev.extDeriv_eq]
  exact extDeriv_extDeriv_apply
    (h.contDiffAt x ((extChartAt 𝓘(ℝ, E) x).map_source (mem_extChartAt_source x))) (by simp)

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem formD_smul (c : ℝ) (om : Form E M p) : formD (c • om) = c • formD om := by
  funext x
  have : chartRep (c • om) x = c • chartRep om x := funext (chartRep_smul om x · c)
  show (extDeriv (chartRep (c • om) x) (extChartAt 𝓘(ℝ, E) x x) : E [⋀^Fin (p + 1)]→L[ℝ] ℝ) =
    c • (extDeriv (chartRep om x) (extChartAt 𝓘(ℝ, E) x x) : E [⋀^Fin (p + 1)]→L[ℝ] ℝ)
  rw [this, extDeriv_smul]

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem formD_add (h : IsSmoothForm om) (h' : IsSmoothForm eta) :
    formD (om + eta) = formD om + formD eta := by
  funext x
  have : chartRep (om + eta) x = chartRep om x + chartRep eta x :=
    funext (chartRep_add om eta x)
  have hx : extChartAt 𝓘(ℝ, E) x x ∈ (extChartAt 𝓘(ℝ, E) x).target :=
    (extChartAt 𝓘(ℝ, E) x).map_source (mem_extChartAt_source x)
  show (extDeriv (chartRep (om + eta) x) (extChartAt 𝓘(ℝ, E) x x) : E [⋀^Fin (p + 1)]→L[ℝ] ℝ) =
    (extDeriv (chartRep om x) (extChartAt 𝓘(ℝ, E) x x) : E [⋀^Fin (p + 1)]→L[ℝ] ℝ) +
      (extDeriv (chartRep eta x) (extChartAt 𝓘(ℝ, E) x x) : E [⋀^Fin (p + 1)]→L[ℝ] ℝ)
  rw [this, extDeriv_add ((h.contDiffAt x hx).differentiableAt (by simp))
    ((h'.contDiffAt x hx).differentiableAt (by simp))]

end RicciGeometry
