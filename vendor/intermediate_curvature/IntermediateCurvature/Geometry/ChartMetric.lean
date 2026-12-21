module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The Riemannian metric in a preferred chart

For a Riemannian manifold `M` modelled on `𝓘(ℝ, E)` and a point `x₀ : M`, write
`φ = extChartAt 𝓘(ℝ, E) x₀`. At a coordinate point `y` with `z = φ⁻¹ y`, the coordinate frame
`chartFrame (E := E) x₀ z = tangentCoordChange x₀ z z : E →L T_zM` (the derivative of `φ_z ∘ φ⁻¹`,
i.e. the inverse of the tangent trivialization at `x₀`, `symmL_trivializationAt_eq_core`) and
the metric in the chart is

`chartMetric x₀ y u w = g_z(chartFrame (E := E) x₀ z u, chartFrame (E := E) x₀ z w)`.

Main results:
* `contDiffOn_chartMetric`: `y ↦ chartMetric x₀ y` is `C^∞` on the chart target;
* `chartMetric_self_pos`, `chartMetric_isInvertible`: positive definite, hence invertible as a map
  `E →L (E →L ℝ)`;
* `chartMetric_symm`: symmetric;
* `chartMetric_transition`: the change-of-chart law
  `G₀(y)(u,w) = G₁(τ y)(Dτ(y) u, Dτ(y) w)` for `τ = φ₁ ∘ φ₀⁻¹`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- A bilinear map on a finite-dimensional space, as a continuous bilinear map. -/
def bilinToCLM (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).toLinearMap ∘ₗ B)

@[simp] lemma bilinToCLM_apply (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u w : E) : bilinToCLM B u w = B u w :=
  rfl

/-- The coordinate frame of the preferred chart at `x₀`, at the point `z`: the derivative of the
coordinate change `φ_z ∘ φ_{x₀}⁻¹`. On the chart domain it is the inverse of the tangent
trivialization at `x₀`. -/
abbrev chartFrame (x₀ z : M) : E →L[ℝ] E := tangentCoordChange 𝓘(ℝ, E) x₀ z z

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- The Riemannian metric written in the preferred chart at `x₀`, at the coordinate point `y`. -/
def chartMetric (x₀ : M) (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  letI z : M := (extChartAt 𝓘(ℝ, E) x₀).symm y
  bilinToCLM <| LinearMap.mk₂ ℝ
    (fun u w ↦ @inner ℝ (TangentSpace 𝓘(ℝ, E) z) _ (chartFrame (E := E) x₀ z u) (chartFrame (E := E) x₀ z w))
    (fun u u' w ↦ by simp only [map_add]; exact inner_add_left _ _ _)
    (fun c u w ↦ by simp only [map_smul]; exact real_inner_smul_left _ _ _)
    (fun u w w' ↦ by simp only [map_add]; exact inner_add_right _ _ _)
    (fun c u w ↦ by simp only [map_smul]; exact real_inner_smul_right _ _ _)

lemma chartMetric_apply (x₀ : M) (y u w : E) :
    chartMetric x₀ y u w =
      @inner ℝ (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) x₀).symm y)) _
        (chartFrame (E := E) x₀ ((extChartAt 𝓘(ℝ, E) x₀).symm y) u)
        (chartFrame (E := E) x₀ ((extChartAt 𝓘(ℝ, E) x₀).symm y) w) :=
  rfl

lemma chartMetric_symm (x₀ : M) (y u w : E) : chartMetric x₀ y u w = chartMetric x₀ y w u := by
  simp only [chartMetric_apply]
  exact real_inner_comm _ _

/-! ### The coordinate frame -/

section Frame

lemma chartFrame_eq_symm {x₀ z : M} (hz : z ∈ (chartAt E x₀).source) (u : E) :
    (chartFrame (E := E) x₀ z u : TangentSpace 𝓘(ℝ, E) z) =
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm z u := by
  have h := TangentBundle.symmL_trivializationAt_eq_core (I := 𝓘(ℝ, E)) hz
  exact (DFunLike.congr_fun h u).symm.trans (Trivialization.symmL_apply (R := ℝ) _ hz u)

lemma chartFrame_injective {x₀ z : M} (hz : z ∈ (chartAt E x₀).source) :
    Function.Injective (chartFrame (E := E) x₀ z) := by
  intro u u' h
  have hb : z ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet := hz
  rw [chartFrame_eq_symm hz, chartFrame_eq_symm hz] at h
  have h1 := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).apply_mk_symm hb u
  have h2 := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).apply_mk_symm hb u'
  rw [h] at h1
  exact (congrArg Prod.snd h1).symm.trans (congrArg Prod.snd h2)

/-- Coordinate frames of two charts differ by the tangent coordinate change. -/
lemma chartFrame_comp {x₀ x₁ z : M} (hz₀ : z ∈ (chartAt E x₀).source)
    (hz₁ : z ∈ (chartAt E x₁).source) (u : E) :
    chartFrame (E := E) x₁ z (tangentCoordChange 𝓘(ℝ, E) x₀ x₁ z u) = chartFrame (E := E) x₀ z u := by
  apply tangentCoordChange_comp
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa [extChartAt_source] using hz₀
  · simpa [extChartAt_source] using hz₁
  · exact mem_extChartAt_source z

end Frame

/-! ### Smoothness -/

section Smooth

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- The section `z ↦ e⁻¹(z, u)` of the inverse tangent trivialization at `x₀` is smooth on the
chart domain. -/
lemma contMDiffOn_trivializationAt_symm (x₀ : M) (u : E) :
    ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun z ↦ TotalSpace.mk' E z
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm z u : TangentSpace 𝓘(ℝ, E) z))
      (chartAt E x₀).source := by
  intro z hz
  have hb : z ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet := hz
  rw [(trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).contMDiffWithinAt_section_iff _ hb]
  refine (contMDiffWithinAt_const (c := u)).congr (fun z' hz' ↦ ?_) ?_
  · exact congrArg Prod.snd
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).apply_mk_symm hz' u)
  · exact congrArg Prod.snd ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).apply_mk_symm hb u)

/-- The chart metric is `C^∞` on the chart target. -/
theorem contDiffOn_chartMetric (x₀ : M) :
    ContDiffOn ℝ ∞ (chartMetric x₀) (extChartAt 𝓘(ℝ, E) x₀).target := by
  refine contDiffOn_clm_apply.mpr fun u ↦ contDiffOn_clm_apply.mpr fun w ↦ ?_
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
  have hinner : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun z : M ↦ @inner ℝ (TangentSpace 𝓘(ℝ, E) z) _ (e.symm z u) (e.symm z w))
      (chartAt E x₀).source :=
    ContMDiffOn.inner_bundle (contMDiffOn_trivializationAt_symm x₀ u)
      (contMDiffOn_trivializationAt_symm x₀ w)
  have hsymm := contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀
  have hcomp := hinner.comp hsymm (fun y hy ↦ by
    simpa [extChartAt_source] using (extChartAt 𝓘(ℝ, E) x₀).map_target hy)
  refine (contMDiffOn_iff_contDiffOn.mp hcomp).congr fun y hy ↦ ?_
  have hz : (extChartAt 𝓘(ℝ, E) x₀).symm y ∈ (chartAt E x₀).source := by
    simpa [extChartAt_source] using (extChartAt 𝓘(ℝ, E) x₀).map_target hy
  simp only [chartMetric_apply, Function.comp_apply, chartFrame_eq_symm hz]
  rfl

lemma contDiffAt_chartMetric {x₀ : M} {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    ContDiffAt ℝ ∞ (chartMetric x₀) y :=
  (contDiffOn_chartMetric x₀).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hy)

end Smooth

/-! ### Positivity and invertibility -/

section Positive

lemma symm_mem_chart_source {x₀ : M} {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    (extChartAt 𝓘(ℝ, E) x₀).symm y ∈ (chartAt E x₀).source := by
  simpa [extChartAt_source] using (extChartAt 𝓘(ℝ, E) x₀).map_target hy

theorem chartMetric_self_pos {x₀ : M} {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target)
    {u : E} (hu : u ≠ 0) : 0 < chartMetric x₀ y u u := by
  rw [chartMetric_apply]
  refine real_inner_self_pos.mpr ?_
  intro h
  exact hu (chartFrame_injective (symm_mem_chart_source hy) (h.trans (map_zero _).symm))

theorem chartMetric_injective {x₀ : M} {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    Function.Injective (chartMetric x₀ y) := by
  intro u u' h
  by_contra hne
  have hpos := chartMetric_self_pos hy (sub_ne_zero.mpr hne)
  have : chartMetric x₀ y (u - u') = 0 := by rw [map_sub, h, sub_self]
  rw [this] at hpos
  simp at hpos

theorem chartMetric_isInvertible {x₀ : M} {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    (chartMetric x₀ y).IsInvertible := by
  have hinj : Function.Injective (chartMetric x₀ y : E →ₗ[ℝ] (E →L[ℝ] ℝ)) :=
    chartMetric_injective hy
  have hrank : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq).symm
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj
  let L : E ≃ₗ[ℝ] (E →L[ℝ] ℝ) :=
    LinearEquiv.ofBijective (chartMetric x₀ y : E →ₗ[ℝ] (E →L[ℝ] ℝ)) ⟨hinj, hsurj⟩
  exact ⟨L.toContinuousLinearEquiv, by ext u w; rfl⟩

end Positive

/-! ### Change of chart -/

section Transition

/-- The chart transition `φ₁ ∘ φ₀⁻¹` between preferred charts. -/
abbrev chartTrans (x₀ x₁ : M) : E → E :=
  extChartAt 𝓘(ℝ, E) x₁ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm

/-- The domain of `chartTrans x₀ x₁`. -/
abbrev chartTransSource (x₀ x₁ : M) : Set E :=
  ((extChartAt 𝓘(ℝ, E) x₀).symm ≫ extChartAt 𝓘(ℝ, E) x₁).source

lemma isOpen_chartTransSource (x₀ x₁ : M) : IsOpen (chartTransSource (E := E) x₀ x₁) := by
  rw [chartTransSource, PartialEquiv.trans_source, PartialEquiv.symm_source]
  exact (continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) x₀).isOpen_inter_preimage
    (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x₀) (isOpen_extChartAt_source (I := 𝓘(ℝ, E)) x₁)

lemma mem_chartTransSource_iff {x₀ x₁ : M} {y : E} :
    y ∈ chartTransSource (E := E) x₀ x₁ ↔ y ∈ (extChartAt 𝓘(ℝ, E) x₀).target ∧
      (extChartAt 𝓘(ℝ, E) x₀).symm y ∈ (chartAt E x₁).source := by
  rw [chartTransSource, PartialEquiv.trans_source, PartialEquiv.symm_source, extChartAt_source]
  rfl

lemma contDiffOn_chartTrans (x₀ x₁ : M) :
    ContDiffOn ℝ ∞ (chartTrans (E := E) x₀ x₁) (chartTransSource (E := E) x₀ x₁) := by
  exact contDiffOn_ext_coord_change (I := 𝓘(ℝ, E)) (n := ∞) (M := M) x₁ x₀

lemma contDiffAt_chartTrans {x₀ x₁ : M} {y : E} (hy : y ∈ chartTransSource (E := E) x₀ x₁) :
    ContDiffAt ℝ ∞ (chartTrans x₀ x₁) y :=
  (contDiffOn_chartTrans x₀ x₁).contDiffAt ((isOpen_chartTransSource (E := E) x₀ x₁).mem_nhds hy)

lemma chartTrans_mem_target {x₀ x₁ : M} {y : E} (hy : y ∈ chartTransSource (E := E) x₀ x₁) :
    chartTrans x₀ x₁ y ∈ (extChartAt 𝓘(ℝ, E) x₁).target :=
  (extChartAt 𝓘(ℝ, E) x₁).map_source (by
    simpa [extChartAt_source] using (mem_chartTransSource_iff.mp hy).2)

lemma symm_chartTrans {x₀ x₁ : M} {y : E} (hy : y ∈ chartTransSource (E := E) x₀ x₁) :
    (extChartAt 𝓘(ℝ, E) x₁).symm (chartTrans x₀ x₁ y) = (extChartAt 𝓘(ℝ, E) x₀).symm y :=
  (extChartAt 𝓘(ℝ, E) x₁).left_inv (by
    simpa [extChartAt_source] using (mem_chartTransSource_iff.mp hy).2)

/-- The derivative of the chart transition is the tangent coordinate change. -/
lemma fderiv_chartTrans {x₀ x₁ : M} {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    fderiv ℝ (chartTrans x₀ x₁) y =
      tangentCoordChange 𝓘(ℝ, E) x₀ x₁ ((extChartAt 𝓘(ℝ, E) x₀).symm y) := by
  rw [tangentCoordChange_def, (extChartAt 𝓘(ℝ, E) x₀).right_inv hy]
  simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]

/-- The derivative of a chart transition is surjective. -/
lemma fderiv_chartTrans_surjective {x₀ x₁ : M} {y : E} (hy : y ∈ chartTransSource (E := E) x₀ x₁) :
    Function.Surjective (fderiv ℝ (chartTrans x₀ x₁) y) := by
  obtain ⟨hy₀, hz₁⟩ := mem_chartTransSource_iff.mp hy
  have hz₀ := symm_mem_chart_source hy₀
  rw [← extChartAt_source (I := 𝓘(ℝ, E))] at hz₀ hz₁
  intro b
  refine ⟨tangentCoordChange 𝓘(ℝ, E) x₁ x₀ ((extChartAt 𝓘(ℝ, E) x₀).symm y) b, ?_⟩
  rw [fderiv_chartTrans hy₀, tangentCoordChange_comp ⟨⟨hz₁, hz₀⟩, hz₁⟩,
    tangentCoordChange_self hz₁]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
lemma inner_tangentSpace_eq_of_eq {p q : M} (h : p = q) (v w : E) :
    @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ v w = @inner ℝ (TangentSpace 𝓘(ℝ, E) q) _ v w := by
  subst h; rfl

/-- **Change of chart for the chart metric**: `G₀(y)(u,w) = G₁(τ y)(Dτ(y) u, Dτ(y) w)`. -/
theorem chartMetric_transition {x₀ x₁ : M} {y : E} (hy : y ∈ chartTransSource (E := E) x₀ x₁) (u w : E) :
    chartMetric x₀ y u w = chartMetric x₁ (chartTrans x₀ x₁ y)
      (fderiv ℝ (chartTrans x₀ x₁) y u) (fderiv ℝ (chartTrans x₀ x₁) y w) := by
  obtain ⟨hy₀, hz₁⟩ := mem_chartTransSource_iff.mp hy
  have hz₀ := symm_mem_chart_source hy₀
  rw [chartMetric_apply, chartMetric_apply, fderiv_chartTrans hy₀, symm_chartTrans hy,
    chartFrame_comp hz₀ hz₁, chartFrame_comp hz₀ hz₁]

end Transition

end IntermediateCurvature
