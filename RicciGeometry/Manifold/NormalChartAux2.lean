module

public import IntermediateCurvature.Analysis.HessianChart
public import IntermediateCurvature.Geometry.ChristoffelLC
public import IntermediateCurvature.Geometry.NormalNbhd
public import IntermediateCurvature.Geometry.Gauss

/-!
# Normal charts, part B: the exponential map in the preferred chart

Proposition 3.9(3) of the lecture notes (pp. 14-16), the second-order Taylor expansion of
`τ = φ_p ∘ exp_p` at `0` (`φ_p` the preferred chart at `p`): `Dτ(0) = id` and
`D²τ(0)(u, v) = -Γ(φ_p p)(u, v)` (the geodesic equation along `t ↦ exp_p(tv)`), and the chart
expression of the metric pulled back by `exp_p` (`inner_dExp_eq_chart`), whose derivative at `0`
vanishes (`hasFDerivAt_chartMetric_expChart_zero`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric IntermediateCurvature
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

namespace RicciGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

lemma contDiffAt_expChart_zero (p : M) : ContDiffAt ℝ ∞ (expChart (E := E) p) 0 :=
  contDiffAt_expChart (zero_mem_expDomain p)
    (Set.mem_of_eq_of_mem (expMap_zero (E := E) p) (mem_chart_source E p))

lemma expChart_zero (p : M) : expChart (E := E) p 0 = extChartAt 𝓘(ℝ, E) p p := by
  show extChartAt 𝓘(ℝ, E) p (expMap (E := E) p 0) = _
  rw [expMap_zero]

/-- **Prop 3.9(3), second order.** `D²(φ_p ∘ exp_p)(0)(u, v) = -Γ(φ_p p)(u, v)`, where `Γ` is the
Christoffel form of the preferred chart at `p`. -/
theorem fderiv_fderiv_expChart_zero (p : M) (u v : E) :
    fderiv ℝ (fderiv ℝ (expChart (E := E) p)) 0 u v =
      - christoffelBilin p (extChartAt 𝓘(ℝ, E) p p) u v := by
  set τ := expChart (E := E) p with hτ
  set a := extChartAt 𝓘(ℝ, E) p p with ha
  have hτ0 : ContDiffAt ℝ ∞ τ 0 := contDiffAt_expChart_zero p
  have hτ2 : ContDiffAt ℝ 2 τ 0 := hτ0.of_le (by simp)
  have hy : a ∈ (extChartAt 𝓘(ℝ, E) p).target := mem_extChartAt_target p
  have hd1 : fderiv ℝ τ 0 = ContinuousLinearMap.id ℝ E := (hasFDerivAt_expChart_zero p).fderiv
  have hevc : ∀ᶠ y in 𝓝 (0 : E), ContDiffAt ℝ 2 τ y := hτ2.eventually (by simp)
  have hD : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) 0) 0 :=
    ((hτ2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hq : ∀ w : E, fderiv ℝ (fderiv ℝ τ) 0 w w = - christoffelBilin p a w w := by
    intro w
    set γ : ℝ → M := fun t ↦ expMap (E := E) p (t • w : E) with hγ
    have hγ0 : γ 0 = p := expMap_zero_smul p w
    have hgeo : IsChartGeodesicAt E p γ 0 :=
      isGeodesicOn_expMap_smul p w 0 (zero_mem_geodesicDomain p w) p
        (Set.mem_of_eq_of_mem (show γ 0 = p from hγ0) (mem_chart_source E p))
    have h2 := hgeo.2
    have htend : Tendsto (fun s : ℝ ↦ s • w) (𝓝 0) (𝓝 (0 : E)) := by
      have hc : Continuous fun s : ℝ ↦ s • w := by fun_prop
      have := hc.tendsto 0
      rwa [zero_smul] at this
    have hev2 : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 τ (s • w) := htend.eventually hevc
    have hder : deriv (chartCurve E p γ) =ᶠ[𝓝 0] fun s ↦ fderiv ℝ τ (s • w) w := by
      filter_upwards [hev2] with s hs
      have h3 := (hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).smul_const w)
      exact (h3.congr_deriv (by simp)).deriv
    have hsw : HasDerivAt (fun s : ℝ ↦ s • w) w 0 :=
      ((hasDerivAt_id' (0 : ℝ)).smul_const w).congr_deriv (one_smul ℝ w)
    have hX : HasDerivAt (fun s : ℝ ↦ fderiv ℝ τ (s • w) w)
        (fderiv ℝ (fderiv ℝ τ) 0 w w) 0 := by
      have h5 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ τ (s • w))
          (fderiv ℝ (fderiv ℝ τ) 0 w) 0 :=
        hD.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hsw (by simp)
      have h6 := h5.clm_apply (hasDerivAt_const (0 : ℝ) w)
      exact h6.congr_deriv (by simp)
    have h7 := (hX.congr_of_eventuallyEq hder).unique h2
    have hc0 : chartCurve E p γ 0 = a := by
      show extChartAt 𝓘(ℝ, E) p (γ 0) = a
      rw [hγ0]
    have hdc0 : deriv (chartCurve E p γ) 0 = w := by
      rw [hder.self_of_nhds]
      simp [hd1]
    rw [hc0, hdc0] at h7
    rw [h7, christoffelBilin_self hy]
  have hsymm : ∀ u v, fderiv ℝ (fderiv ℝ τ) 0 u v = fderiv ℝ (fderiv ℝ τ) 0 v u :=
    hτ0.isSymmSndFDerivAt (by simp)
  have hr : ∀ a' b c : E, christoffelBilin p a a' (b + c) =
      christoffelBilin p a a' b + christoffelBilin p a a' c := fun a' b c ↦ by
    rw [christoffelBilin_comm hy, christoffelBilin_add_left hy, christoffelBilin_comm hy b,
      christoffelBilin_comm hy c]
  have key := hq (u + v)
  have k1 := hq u
  have k2 := hq v
  simp only [map_add, add_apply, christoffelBilin_add_left hy, hr] at key
  have hs := hsymm u v
  have hc := christoffelBilin_comm hy u v
  linear_combination (norm := module) (1 / 2 : ℝ) • (key - k1 - k2) + (1 / 2 : ℝ) • hs +
    (1 / 2 : ℝ) • hc

local instance instNACGBilinNC : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The chart components of `D exp_p(y)[w]`: `D(φ_p ∘ exp_p)(y) w`. -/
lemma tangentCoordChange_dExp {p : M} {y : E}
    (hy : (⟨p, y⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M) {z : M}
    (hz : z = expMap (E := E) p y) (hzs : z ∈ (chartAt E p).source) (w : E) :
    tangentCoordChange 𝓘(ℝ, E) z p z (dExp p y w : E) = fderiv ℝ (expChart (E := E) p) y w := by
  subst hz
  have hc : HasDerivAt (fun s : ℝ ↦ y + s • w) w 0 :=
    (((hasDerivAt_id' (0 : ℝ)).smul_const w).congr_deriv (one_smul ℝ w)).const_add y
  have hγ := hasMFDerivAt_expMap_comp (p := p) (c := fun s : ℝ ↦ y + s • w) (c' := w) (u := y)
    (τ := 0) hy (by simp) hc
  have hder := hasDerivAt_chartCurve_of_hasMFDerivAt'' (x₀ := p) (z := expMap (E := E) p y)
    (by simp) hγ hzs
  have hτy : DifferentiableAt ℝ (expChart (E := E) p) y :=
    (contDiffAt_expChart hy hzs).differentiableAt (by simp)
  have h2 := hτy.hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hc (by simp)
  exact hder.unique h2

/-- The Riemannian inner product of two vectors `D exp_p(y)[u]`, `D exp_p(y)[w]`, in the chart. -/
lemma inner_dExp_eq_chart {p : M} {y : E}
    (hy : (⟨p, y⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M) {z : M}
    (hz : z = expMap (E := E) p y) (hzs : z ∈ (chartAt E p).source) (u w : E) :
    @inner ℝ (TangentSpace 𝓘(ℝ, E) z) _ (dExp p y u : E) (dExp p y w : E) =
      chartMetric p (expChart (E := E) p y) (fderiv ℝ (expChart (E := E) p) y u)
        (fderiv ℝ (expChart (E := E) p) y w) := by
  refine (inner_eq_chartMetric hzs _ _).trans ?_
  rw [tangentCoordChange_dExp hy hz hzs, tangentCoordChange_dExp hy hz hzs]
  subst hz
  rfl

/-- **Prop 3.9(3), first order of the metric.** The metric pulled back by `exp_p`, written in the
chart, `y ↦ G(τ y)(Dτ(y) u, Dτ(y) w)` (`τ = φ_p ∘ exp_p`), has vanishing derivative at `0`. -/
theorem hasFDerivAt_chartMetric_expChart_zero (p : M) (u w : E) :
    HasFDerivAt (fun y : E ↦ chartMetric p (expChart (E := E) p y)
        (fderiv ℝ (expChart (E := E) p) y u) (fderiv ℝ (expChart (E := E) p) y w))
      (0 : E →L[ℝ] ℝ) 0 := by
  set τ := expChart (E := E) p with hτ
  set a := extChartAt 𝓘(ℝ, E) p p with ha
  have hy : a ∈ (extChartAt 𝓘(ℝ, E) p).target := mem_extChartAt_target p
  have hτ0 : ContDiffAt ℝ ∞ τ 0 := contDiffAt_expChart_zero p
  have hτ2 : ContDiffAt ℝ 2 τ 0 := hτ0.of_le (by simp)
  have hτd : HasFDerivAt τ (ContinuousLinearMap.id ℝ E) 0 := hasFDerivAt_expChart_zero p
  have hd1 : fderiv ℝ τ 0 = ContinuousLinearMap.id ℝ E := hτd.fderiv
  have hD : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) 0) 0 :=
    ((hτ2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hG : HasFDerivAt (chartMetric p) (chartMetricDeriv p a) a :=
    ((contDiffAt_chartMetric hy).differentiableAt (by simp)).hasFDerivAt
  have h0 : τ 0 = a := expChart_zero p
  have hG' : HasFDerivAt (chartMetric p) (chartMetricDeriv p a) (τ 0) := by rw [h0]; exact hG
  have hGτ : HasFDerivAt (fun y ↦ chartMetric p (τ y))
      ((chartMetricDeriv p a).comp (ContinuousLinearMap.id ℝ E)) 0 := hG'.comp 0 hτd
  have hK : ∀ x y : E, fderiv ℝ (fderiv ℝ τ) 0 x y = - christoffelBilin p a x y :=
    fun x y ↦ fderiv_fderiv_expChart_zero p x y
  have h1 := hGτ.clm_apply (hD.clm_apply (hasFDerivAt_const u (0 : E)))
  have h2 := h1.clm_apply (hD.clm_apply (hasFDerivAt_const w (0 : E)))
  refine h2.congr_fderiv ?_
  ext a'
  have hc := chartMetric_christoffelBilin_compat hy a' u w
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add,
    hd1, h0, ContinuousLinearMap.id_apply, hK, map_neg, neg_apply]
  linarith

end RicciGeometry
