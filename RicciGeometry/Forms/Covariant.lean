module

public import RicciGeometry.Forms.ExtDeriv
public import RicciGeometry.Forms.Algebra
public import IntermediateCurvature.Analysis.DivergenceChart
public import IntermediateCurvature.Geometry.ChristoffelLC
public import IntermediateCurvature.Foundations.Curvature
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap

/-!
# The Levi-Civita covariant derivative of forms

`formCov om x v = (∇_v om)(x)` is computed in the preferred chart at `x` from the Christoffel
form of `IntermediateCurvature`: `D_v ω̂ − Σᵢ ω̂(…, Γ(wᵢ, v), …)`. `formCov_apply_fields` is the invariant characterization:
for fields `W₁,…,W_p` differentiable at `x`,
`(∇_v ω)(W₁,…,W_p) = v(ω(W₁,…,W_p)) − Σᵢ ω(W₁,…,∇_v Wᵢ,…,W_p)`, with `∇` Mathlib's
`CovariantDerivative.leviCivitaConnection`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter
open scoped Manifold ContDiff Topology

namespace RicciGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local notation "cov" => CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M

/-- The Christoffel endomorphism `w ↦ Γ(w, v)` at the centre of the chart at `x`. -/
def christoffelAt (x : M) (v : E) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    (IntermediateCurvature.christoffelLin (E := E) x (extChartAt 𝓘(ℝ, E) x x) v)

/-- Levi-Civita covariant derivative of a form, `(∇_v ω)(x)`, computed in the chart at `x`:
`D_v ω_loc - Σ_i ω(…, Γ(wᵢ, v), …)`. -/
def formCov {p : ℕ} (om : Form E M p) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) : FormAt E p x :=
  (fderiv ℝ (chartRep om x) (extChartAt 𝓘(ℝ, E) x x) v -
    derivAct (V := E) (christoffelAt x v) (om x : E [⋀^Fin p]→L[ℝ] ℝ) : E [⋀^Fin p]→L[ℝ] ℝ)

section ChartLemmas

open IntermediateCurvature (chartFrame coordVF)

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
theorem mfderiv_symm_eq_chartFrame {x₀ z : M} (hz : z ∈ (chartAt E x₀).source) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ z) :
      E →L[ℝ] E) = chartFrame (E := E) x₀ z := by
  rw [← IntermediateCurvature.mfderivWithin_extChartAt_symm_eq_chartFrame hz,
    show Set.range (𝓘(ℝ, E) : E → E) = univ by simp, mfderivWithin_univ]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
theorem chartRep_apply_eq {p : ℕ} (om : Form E M p) (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (m : Fin p → E) :
    chartRep om x₀ y m = om ((extChartAt 𝓘(ℝ, E) x₀).symm y)
      (fun i ↦ chartFrame (E := E) x₀ ((extChartAt 𝓘(ℝ, E) x₀).symm y) (m i)) := by
  have h := mfderiv_symm_eq_chartFrame (E := E) (IntermediateCurvature.symm_mem_chart_source hy)
  rw [(extChartAt 𝓘(ℝ, E) x₀).right_inv hy] at h
  show om ((extChartAt 𝓘(ℝ, E) x₀).symm y)
    (fun i ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y (m i)) = _
  congr 1
  funext i
  exact congrArg (fun L : E →L[ℝ] E ↦ L (m i)) h

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
theorem chartRep_center {p : ℕ} (om : Form E M p) (x : M) :
    (chartRep om x (extChartAt 𝓘(ℝ, E) x x) : E [⋀^Fin p]→L[ℝ] ℝ) =
      (om x : E [⋀^Fin p]→L[ℝ] ℝ) := by
  ext m
  rw [chartRep_apply_eq om x (mem_extChartAt_target x)]
  suffices H : ∀ w : M, w = x →
      om w (fun i ↦ chartFrame (E := E) x w (m i)) = om x m from
    H _ (extChartAt_to_inv x)
  intro w hw
  subst hw
  have : (fun i ↦ chartFrame (E := E) w w (m i)) = m := by
    funext i; exact tangentCoordChange_self (mem_extChartAt_source w)
  rw [this]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- A vector field differentiable at `z` has a coordinate expression (in any chart whose domain
contains `z`) differentiable at `φ z`. -/
theorem differentiableAt_coordVF_of_mem {x₀ z : M} (hz : z ∈ (chartAt E x₀).source)
    {V : Π x : M, TangentSpace 𝓘(ℝ, E) x} (hV : MDiffAt (T% V) z) :
    DifferentiableAt ℝ (coordVF x₀ V) (extChartAt 𝓘(ℝ, E) x₀ z) := by
  set τ := IntermediateCurvature.chartTrans (E := E) z x₀ with hτdef
  set σ := IntermediateCurvature.chartTrans (E := E) x₀ z with hσdef
  set y₁ := extChartAt 𝓘(ℝ, E) z z with hy₁def
  set y₀ := extChartAt 𝓘(ℝ, E) x₀ z with hy₀def
  have hz' : z ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by rwa [extChartAt_source]
  have hy₁t : y₁ ∈ (extChartAt 𝓘(ℝ, E) z).target := mem_extChartAt_target z
  have hy₀t : y₀ ∈ (extChartAt 𝓘(ℝ, E) x₀).target := (extChartAt 𝓘(ℝ, E) x₀).map_source hz'
  have hsymm₁ : (extChartAt 𝓘(ℝ, E) z).symm y₁ = z := extChartAt_to_inv z
  have hsymm₀ : (extChartAt 𝓘(ℝ, E) x₀).symm y₀ = z := (extChartAt 𝓘(ℝ, E) x₀).left_inv hz'
  have hy₁s : y₁ ∈ IntermediateCurvature.chartTransSource (E := E) z x₀ :=
    IntermediateCurvature.mem_chartTransSource_iff.mpr ⟨hy₁t, by rw [hsymm₁]; exact hz⟩
  have hy₀s : y₀ ∈ IntermediateCurvature.chartTransSource (E := E) x₀ z :=
    IntermediateCurvature.mem_chartTransSource_iff.mpr ⟨hy₀t, by
      rw [hsymm₀]; exact mem_chart_source E z⟩
  have hσy₀ : σ y₀ = y₁ := by
    show extChartAt 𝓘(ℝ, E) z ((extChartAt 𝓘(ℝ, E) x₀).symm y₀) = y₁
    rw [hsymm₀]
  have hτs : ContDiffAt ℝ ∞ τ y₁ := IntermediateCurvature.contDiffAt_chartTrans hy₁s
  have hσs : ContDiffAt ℝ ∞ σ y₀ := IntermediateCurvature.contDiffAt_chartTrans hy₀s
  have hAd : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) y₁) y₁ :=
    ((hτs.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hŶ₁d : DifferentiableAt ℝ (coordVF z V) y₁ := IntermediateCurvature.differentiableAt_coordVF hV
  have hev₀ : coordVF x₀ V =ᶠ[𝓝 y₀] fun y ↦ fderiv ℝ τ (σ y) (coordVF z V (σ y)) := by
    filter_upwards [(IntermediateCurvature.isOpen_chartTransSource (E := E) x₀ z).mem_nhds hy₀s]
      with y hy
    obtain ⟨hyt, hyz⟩ := IntermediateCurvature.mem_chartTransSource_iff.mp hy
    have hw := IntermediateCurvature.symm_mem_chart_source hyt
    have h := IntermediateCurvature.coordVF_chartTrans (x₀ := z) (x₁ := x₀) V hyz hw
    rw [(extChartAt 𝓘(ℝ, E) x₀).right_inv hyt] at h
    exact h
  have hσd : DifferentiableAt ℝ σ y₀ := hσs.differentiableAt (by simp)
  have h1 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ τ (σ y)) y₀ := by
    have := hAd.differentiableAt
    rw [← hσy₀] at this
    exact this.comp y₀ hσd
  have h2 : DifferentiableAt ℝ (fun y ↦ coordVF z V (σ y)) y₀ := by
    have := hŶ₁d
    rw [← hσy₀] at this
    exact this.comp y₀ hσd
  exact (h1.clm_apply h2).congr_of_eventuallyEq hev₀

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
theorem mfderiv_extChartAt_eq_tcc {x₀ z : M} (hz : z ∈ (chartAt E x₀).source) (u : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) z u =
      tangentCoordChange 𝓘(ℝ, E) z x₀ z u := by
  have hz' : z ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by rwa [extChartAt_source]
  have h1 := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ, E)) (x := x₀) hz'
  rw [IntermediateCurvature.mfderivWithin_extChartAt_symm_eq_chartFrame hz] at h1
  have h2 : chartFrame (E := E) x₀ z (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) z u) = u :=
    congrArg (fun L : E →L[ℝ] E ↦ L u) h1
  refine IntermediateCurvature.chartFrame_injective hz ?_
  rw [h2]
  have := IntermediateCurvature.chartFrame_inverse_apply hz u
  rw [IntermediateCurvature.chartFrame_inverse_eq hz] at this
  exact this.symm

/-- **Chart form of the characterization of `∇` on forms.** In the preferred chart at `x₀`, at a
point `z` of its domain, `ω̂ := chartRep om x₀` and the coordinate expressions `Ŵᵢ` of fields
`Wᵢ` differentiable at `z`:
`(D_{v̂} ω̂ − Σᵢ ω̂(…, Γ(·, v̂), …))(Ŵ₁,…,Ŵ_p) = v(ω(W₁,…,W_p)) − Σᵢ ω(W₁,…,∇_v Wᵢ,…,W_p)`. -/
theorem chartCov_apply_fields {p : ℕ} (om : Form E M p) (h : IsSmoothForm om)
    {x₀ z : M} (hz : z ∈ (chartAt E x₀).source) (v : TangentSpace 𝓘(ℝ, E) z)
    (W : Fin p → Π z : M, TangentSpace 𝓘(ℝ, E) z) (hW : ∀ i, MDiffAt (T% (W i)) z) :
    (fderiv ℝ (chartRep om x₀) (extChartAt 𝓘(ℝ, E) x₀ z)
        (tangentCoordChange 𝓘(ℝ, E) z x₀ z v) -
      derivAct (V := E) (LinearMap.toContinuousLinearMap
        (IntermediateCurvature.christoffelLin (E := E) x₀ (extChartAt 𝓘(ℝ, E) x₀ z)
          (tangentCoordChange 𝓘(ℝ, E) z x₀ z v)))
        (chartRep om x₀ (extChartAt 𝓘(ℝ, E) x₀ z)) : E [⋀^Fin p]→L[ℝ] ℝ)
      (fun i ↦ coordVF x₀ (W i) (extChartAt 𝓘(ℝ, E) x₀ z)) =
    (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (fun w ↦ om w (fun i ↦ W i w)) z v) -
      ∑ i, om z (Function.update (fun j ↦ W j z) i (cov (W i) z v)) := by
  classical
  set φ₀ := extChartAt 𝓘(ℝ, E) x₀ with hφ
  set y := φ₀ z with hy
  set A : E →L[ℝ] E := tangentCoordChange 𝓘(ℝ, E) z x₀ z with hA
  set cfr : E →L[ℝ] E := chartFrame (E := E) x₀ z with hcfr
  have hz' : z ∈ φ₀.source := by rwa [hφ, extChartAt_source]
  have hyt : y ∈ φ₀.target := φ₀.map_source hz'
  have hcA : ∀ u : E, cfr (A u) = u := fun u ↦ by
    rw [hcfr, hA, ← IntermediateCurvature.chartFrame_inverse_eq hz u]
    exact IntermediateCurvature.chartFrame_inverse_apply hz u
  have hWd : ∀ i, DifferentiableAt ℝ (coordVF x₀ (W i)) y := fun i ↦
    differentiableAt_coordVF_of_mem hz (hW i)
  have hWy : ∀ i, cfr (coordVF x₀ (W i) y) = W i z := fun i ↦
    IntermediateCurvature.chartFrame_coordVF (W i) hz
  -- the chart representative at `z` in terms of the coordinate frame
  have hrep : ∀ m : Fin p → E, chartRep om x₀ y m = om z (fun i ↦ cfr (m i)) := fun m ↦ by
    rw [chartRep_apply_eq om x₀ hyt m]
    suffices H : ∀ w : M, w = z →
        om w (fun i ↦ chartFrame (E := E) x₀ w (m i)) = om z (fun i ↦ cfr (m i)) from
      H _ (φ₀.left_inv hz')
    intro w hw
    subst hw
    rfl
  -- the scalar function and its coordinate expression
  set f : M → ℝ := fun w ↦ om w (fun i ↦ W i w) with hf
  set g : E → ℝ := fun y' ↦ chartRep om x₀ y' (fun i ↦ coordVF x₀ (W i) y') with hg
  have hfg : f =ᶠ[𝓝 z] g ∘ φ₀ := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E)) x₀).mem_nhds hz'] with w hw
    have hw' : w ∈ (chartAt E x₀).source := by rwa [extChartAt_source] at hw
    show om w (fun i ↦ W i w) = chartRep om x₀ (φ₀ w) (fun i ↦ coordVF x₀ (W i) (φ₀ w))
    rw [chartRep_apply_eq om x₀ (φ₀.map_source hw)]
    suffices H : ∀ w' : M, w' = w →
        om w (fun i ↦ W i w) = om w' (fun i ↦ chartFrame (E := E) x₀ w'
          (coordVF x₀ (W i) (φ₀ w))) from H _ (φ₀.left_inv hw)
    intro w' hw''
    subst hw''
    congr 1
    funext i
    exact (IntermediateCurvature.chartFrame_coordVF (W i) hw').symm
  have hcr : DifferentiableAt ℝ (chartRep om x₀) y :=
    h.contDiffAt x₀ hyt |>.differentiableAt (by simp)
  have hgd : DifferentiableAt ℝ g y := hcr.continuousAlternatingMap_apply hWd
  have hgz : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g (φ₀ z) := hgd.mdifferentiableAt
  have hφm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ₀ z :=
    mdifferentiableAt_extChartAt hz
  have hmf : (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f z v) = fderiv ℝ g y (A v) := by
    rw [hfg.mfderiv_eq, mfderiv_comp z hgz hφm, mfderiv_eq_fderiv]
    exact congrArg (fderiv ℝ g y) (mfderiv_extChartAt_eq_tcc hz v)
  -- the product rule
  have hD := fderiv_continuousAlternatingMap_apply_apply hcr hWd (A v)
  -- the connection in coordinates
  have hX : MDiffAt (T% (FiberBundle.extend (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) E v)) z :=
    (IntermediateCurvature.contMDiffAt_extend_two (x := z) v).mdifferentiableAt two_ne_zero
  have hconn : ∀ i, fderiv ℝ (coordVF x₀ (W i)) y (A v) =
      A (cov (W i) z v) - IntermediateCurvature.christoffelBilin x₀ y (A v)
        (coordVF x₀ (W i) y) := fun i ↦ by
    have h1 := IntermediateCurvature.coordVF_leviCivitaConnection (x₀ := x₀) hz hX (hW i)
    rw [FiberBundle.extend_apply_self] at h1
    have h2 : coordVF x₀ (FiberBundle.extend (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) E v) y =
        A v := by
      rw [hy, IntermediateCurvature.coordVF_eq_tangentCoordChange _ hz, FiberBundle.extend_apply_self]
    rw [h2] at h1
    rw [h1]; abel
  have hupd : ∀ (i : Fin p) (c : E), chartRep om x₀ y
      (Function.update (fun j ↦ coordVF x₀ (W j) y) i (A c)) =
      om z (Function.update (fun j ↦ W j z) i c) := fun i c ↦ by
    rw [hrep]
    congr 1
    funext j
    by_cases hji : j = i
    · subst hji
      have e1 : cfr (Function.update (fun j ↦ coordVF x₀ (W j) y) j (A c) j) = c := by
        rw [Function.update_self, hcA]
      exact e1.trans (Function.update_self (β := fun _ : Fin p ↦ TangentSpace 𝓘(ℝ, E) z) j c
        (fun j ↦ W j z)).symm
    · have e1 : cfr (Function.update (fun j ↦ coordVF x₀ (W j) y) i (A c) j) = W j z := by
        rw [Function.update_of_ne hji, hWy]
      exact e1.trans (Function.update_of_ne (β := fun _ : Fin p ↦ TangentSpace 𝓘(ℝ, E) z) hji c
        (fun j ↦ W j z)).symm
  have hΓ : ∀ w : E, LinearMap.toContinuousLinearMap
      (IntermediateCurvature.christoffelLin (E := E) x₀ y (A v)) w =
      IntermediateCurvature.christoffelBilin x₀ y (A v) w := fun w ↦ by
    show IntermediateCurvature.christoffelLin (E := E) x₀ y (A v) w = _
    rw [IntermediateCurvature.christoffelLin_apply hyt, IntermediateCurvature.christoffelBilin_comm hyt]
  have hL : derivAct (V := E) (LinearMap.toContinuousLinearMap
      (IntermediateCurvature.christoffelLin (E := E) x₀ y (A v))) (chartRep om x₀ y)
        (fun i ↦ coordVF x₀ (W i) y) =
      ∑ i, chartRep om x₀ y (Function.update (fun j ↦ coordVF x₀ (W j) y) i
        (IntermediateCurvature.christoffelBilin x₀ y (A v) (coordVF x₀ (W i) y))) := by
    rw [derivAct_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hΓ]
  have hR : ∀ i : Fin p, chartRep om x₀ y (Function.update (fun j ↦ coordVF x₀ (W j) y) i
      (fderiv ℝ (coordVF x₀ (W i)) y (A v))) =
      om z (Function.update (fun j ↦ W j z) i (cov (W i) z v)) -
        chartRep om x₀ y (Function.update (fun j ↦ coordVF x₀ (W j) y) i
          (IntermediateCurvature.christoffelBilin x₀ y (A v) (coordVF x₀ (W i) y))) := fun i ↦ by
    rw [hconn i, ContinuousAlternatingMap.map_update_sub]
    exact congrArg (fun t ↦ t - chartRep om x₀ y (Function.update (fun j ↦ coordVF x₀ (W j) y) i
      (IntermediateCurvature.christoffelBilin x₀ y (A v) (coordVF x₀ (W i) y))))
      (hupd i (cov (W i) z v))
  rw [hmf, hD, ContinuousAlternatingMap.sub_apply, hL]
  rw [Finset.sum_congr rfl fun i _ ↦ hR i, Finset.sum_sub_distrib]
  ring

/-- **S2: invariant characterization of `∇` on forms.** For fields `W₁,…,W_p` differentiable at
`x`: `(∇_v ω)(W₁,…,W_p) = v(ω(W₁,…,W_p)) − Σᵢ ω(W₁,…,∇_v Wᵢ,…,W_p)`, `∇` Mathlib's
Levi-Civita connection on `TM`. -/
theorem formCov_apply_fields {p : ℕ} {om : Form E M p} (h : IsSmoothForm om) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) (W : Fin p → Π z : M, TangentSpace 𝓘(ℝ, E) z)
    (hW : ∀ i, MDiffAt (T% (W i)) x) :
    formCov om x v (fun i ↦ W i x) =
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (fun z ↦ om z (fun i ↦ W i z)) x v) -
        ∑ i, om x (Function.update (fun j ↦ W j x) i (cov (W i) x v)) := by
  have := chartCov_apply_fields om h (x₀ := x) (z := x) (mem_chart_source E x) v W hW
  have eA : (tangentCoordChange 𝓘(ℝ, E) x x x v : E) = v :=
    tangentCoordChange_self (mem_extChartAt_source x)
  have e1 : (fun i ↦ coordVF x (W i) (extChartAt 𝓘(ℝ, E) x x)) = fun i ↦ (W i x : E) :=
    funext fun i ↦ IntermediateCurvature.coordVF_self (W i)
  rw [eA, e1, chartRep_center] at this
  exact this

end ChartLemmas

end RicciGeometry
