module

public import RicciGeometry.Manifold.NormalChartAux
public import RicciGeometry.Manifold.NormalChartAux2

/-!
# Normal charts, part C: the Hessian at the centre

`inner_rhess_eq_fderiv_fderiv_comp`: for `f` of class `C²` at `p` and a normal ball `e` at `p`,
`⟨Hess f (u), v⟩ = D²(f ∘ e)(0)(u, v)` (Prop 3.9(3): `∇²f|_p(∂ᵢ, ∂ⱼ) = ∂_ij f(p)`), obtained from the
chart Hessian formula `D²F(a)(u, v) - DF(a)(Γ(a)(u, v))` and `D²(φ_p ∘ exp_p)(0) = -Γ(a)`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric IntermediateCurvature
open scoped Manifold ContDiff Topology RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace RicciGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M]

/-- Second derivative at `0` of a composition with a continuous linear map. -/
theorem fderiv_fderiv_comp_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → ℝ}
    (hg : ContDiffAt ℝ 2 g 0) (L : F →L[ℝ] E) (x y : F) :
    fderiv ℝ (fderiv ℝ (g ∘ L)) 0 x y = fderiv ℝ (fderiv ℝ g) 0 (L x) (L y) := by
  have hev : ∀ᶠ z in 𝓝 (0 : E), ContDiffAt ℝ 2 g z := hg.eventually (by simp)
  have hev' : ∀ᶠ x' in 𝓝 (0 : F), ContDiffAt ℝ 2 g (L x') := by
    have ht : Tendsto L (𝓝 (0 : F)) (𝓝 (0 : E)) := by
      have := L.continuous.tendsto (0 : F)
      rwa [map_zero] at this
    exact ht.eventually hev
  have hfd : fderiv ℝ (g ∘ L) =ᶠ[𝓝 0] fun x' ↦ (fderiv ℝ g (L x')).comp L := by
    filter_upwards [hev'] with x' hx'
    rw [fderiv_comp x' (hx'.differentiableAt (by norm_num)) L.differentiableAt, L.fderiv]
  have hD : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) 0) 0 :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hD0 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) 0) (L 0) := by
    rw [map_zero]; exact hD
  have hD' := hD0.comp (0 : F) L.hasFDerivAt
  have hcl := hD'.clm_comp (hasFDerivAt_const L (0 : F))
  have hfin := hcl.congr_of_eventuallyEq hfd
  rw [hfin.fderiv]
  simp [ContinuousLinearMap.compL_apply]

/-- **Prop 3.9(3), Hessian at the centre**: `⟨∇²f(u), v⟩ = D²(f ∘ exp_p)(0)(u, v)`. -/
theorem inner_rhess_eq_fderiv_fderiv_comp {p : M} {r : ℝ} {e : OpenPartialHomeomorph E M}
    (h : IsNormalBall E p r e) {f : M → ℝ} (hf : CMDiffAt 2 f p) (u v : E) :
    inner ℝ (rhess E f p u) (v : TangentSpace 𝓘(ℝ, E) p) =
      fderiv ℝ (fderiv ℝ (fun y : E ↦ f (e y))) 0 u v := by
  have hr : 0 < r := pos_of_mem_source h (e.map_target h.mem_target)
  have h0 : (0 : E) ∈ e.source := h.zero_mem_source hr
  have hτ0 : ContDiffAt ℝ ∞ (expChart (E := E) p) 0 := contDiffAt_expChart_zero p
  have hτ2 : ContDiffAt ℝ 2 (expChart (E := E) p) 0 := hτ0.of_le (by simp)
  have hτd : HasFDerivAt (expChart (E := E) p) (ContinuousLinearMap.id ℝ E) 0 :=
    hasFDerivAt_expChart_zero p
  have hd1 : fderiv ℝ (expChart (E := E) p) 0 = ContinuousLinearMap.id ℝ E := hτd.fderiv
  have hτa : expChart (E := E) p 0 = extChartAt 𝓘(ℝ, E) p p := expChart_zero p
  have hF2 : ContDiffAt ℝ 2 (chartFun (E := E) f p) (extChartAt 𝓘(ℝ, E) p p) :=
    contDiffAt_chartFun hf
  have hK : ∀ x y : E, fderiv ℝ (fderiv ℝ (expChart (E := E) p)) 0 x y =
      - christoffelBilin p (extChartAt 𝓘(ℝ, E) p p) x y :=
    fun x y ↦ fderiv_fderiv_expChart_zero p x y
  -- `f ∘ e = F ∘ τ` near `0`
  have hmem : e.source ∩ e ⁻¹' (chartAt E p).source ∈ 𝓝 (0 : E) := by
    refine inter_mem (e.open_source.mem_nhds h0) ?_
    refine (e.continuousAt h0).preimage_mem_nhds ?_
    exact (chartAt E p).open_source.mem_nhds
      (Set.mem_of_eq_of_mem (h.apply_zero hr) (mem_chart_source E p))
  have hgF : (fun y : E ↦ f (e y)) =ᶠ[𝓝 0]
      (chartFun (E := E) f p) ∘ (expChart (E := E) p) := by
    filter_upwards [hmem] with y hy
    have hz : e y ∈ (extChartAt 𝓘(ℝ, E) p).source := by
      rw [extChartAt_source]; exact hy.2
    show f (e y) = f ((extChartAt 𝓘(ℝ, E) p).symm
      (extChartAt 𝓘(ℝ, E) p (expMap (E := E) p y)))
    rw [← h.eq_expMap y hy.1, (extChartAt 𝓘(ℝ, E) p).left_inv hz]
  have hFev : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℝ, E) p p), ContDiffAt ℝ 2 (chartFun (E := E) f p) z :=
    hF2.eventually (by simp)
  have hτcont : Tendsto (expChart (E := E) p) (𝓝 0) (𝓝 (extChartAt 𝓘(ℝ, E) p p)) := by
    have := hτ0.continuousAt.tendsto
    rwa [hτa] at this
  have hτev : ∀ᶠ y in 𝓝 (0 : E), ContDiffAt ℝ 2 (expChart (E := E) p) y := hτ2.eventually (by simp)
  have hfd : fderiv ℝ (fun y : E ↦ f (e y)) =ᶠ[𝓝 0] fun y ↦
      (fderiv ℝ (chartFun (E := E) f p) (expChart (E := E) p y)).comp
        (fderiv ℝ (expChart (E := E) p) y) := by
    filter_upwards [hgF.eventually_nhds, hτcont.eventually hFev, hτev] with y h1 h2 h3
    rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (show (fun z : E ↦ f (e z)) =ᶠ[𝓝 y]
      (chartFun (E := E) f p) ∘ (expChart (E := E) p) from h1)]
    exact fderiv_comp y (h2.differentiableAt (by norm_num)) (h3.differentiableAt (by norm_num))
  have hdF : HasFDerivAt (fderiv ℝ (chartFun (E := E) f p))
      (fderiv ℝ (fderiv ℝ (chartFun (E := E) f p)) (extChartAt 𝓘(ℝ, E) p p))
      (expChart (E := E) p 0) := by
    rw [hτa]
    exact ((hF2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hc := hdF.comp (0 : E) hτd
  have hd : HasFDerivAt (fderiv ℝ (expChart (E := E) p))
      (fderiv ℝ (fderiv ℝ (expChart (E := E) p)) 0) 0 :=
    ((hτ2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hcl := hc.clm_comp hd
  have hfin := hcl.congr_of_eventuallyEq hfd
  rw [hfin.fderiv, inner_rhess_eq_chart hf u v]
  simp only [chartHess, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, hd1, Function.comp_apply, hτa, ContinuousLinearMap.id_apply,
    hK, map_neg]
  ring

end RicciGeometry
