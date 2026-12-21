module

public import RicciGeometry.Liouville.TangentMeasure
public import RicciGeometry.Liouville.ChartFlow
public import IntermediateCurvature.Analysis.ChartIntegral

/-!
# The measure `m` on `TM` in a natural chart

Part of the proof of Lemma 17.4. For the natural chart
`tmChart z₀` of `TM` (the chart of the tangent bundle at `z₀`, coordinates `(y, w)`):

* `fibreVolume_eq_chart`: `Leb_{g_q}(S) = √det G(y) · Leb(L_q S)` (`L_q` the coordinate map of
  `T_qM`, `y = φ(q)`), from an isometry `𝔼 n ≃ T_qM` and `G = Kᵀ K`;
* **`tangentMeasure_eq_chart`**: for `μ` the Riemannian volume and measurable `A` in the chart
  domain, `m(A) = ∫_{tmChart z₀ '' A} det G(y) d(y, w)`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Measure Bundle Manifold IntermediateCurvature
open scoped ENNReal Manifold ContDiff Topology RealInnerProductSpace

namespace RicciGeometry

open scoped Liouville

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

local notation "TM" => TangentBundle 𝓘(ℝ, 𝔼 n) M

/-- The natural chart of `TM` at `z₀`, with values in `𝔼 n × 𝔼 n`. -/
def tmChart (z₀ : TM) : OpenPartialHomeomorph TM ((𝔼 n) × (𝔼 n)) :=
  chartAt (ModelProd (𝔼 n) (𝔼 n)) z₀

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem mem_tmChart_source {z₀ ζ : TM} :
    ζ ∈ (tmChart z₀).source ↔ ζ.proj ∈ (extChartAt 𝓘(ℝ, 𝔼 n) z₀.proj).source := by
  rw [extChartAt_source]; exact TangentBundle.mem_chart_source_iff ζ z₀

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem mem_tmChart_target {z₀ : TM} {p : (𝔼 n) × (𝔼 n)} :
    p ∈ (tmChart z₀).target ↔ p.1 ∈ (extChartAt 𝓘(ℝ, 𝔼 n) z₀.proj).target := by
  rw [tmChart, TangentBundle.mem_chart_target_iff]
  simp

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem tmChart_apply (z₀ ζ : TM) :
    tmChart z₀ ζ = (extChartAt 𝓘(ℝ, 𝔼 n) z₀.proj ζ.proj,
      (tangentCoordChange 𝓘(ℝ, 𝔼 n) ζ.proj z₀.proj ζ.proj ζ.2 : 𝔼 n)) := by
  rw [tangentCoordChange_def]
  rfl

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem measurableSet_tmChart_image [SecondCountableTopology M] (z₀ : TM) {A : Set TM}
    (hA : MeasurableSet A) (hAs : A ⊆ (tmChart z₀).source) :
    MeasurableSet (tmChart z₀ '' A) := by
  set e := tmChart z₀
  rw [e.image_eq_target_inter_inv_preimage hAs]
  have hc : Continuous (e.target.domRestrict e.symm) :=
    continuousOn_iff_continuous_domRestrict.1 e.continuousOn_symm
  rw [← Subtype.image_preimage_coe]
  exact (MeasurableEmbedding.subtype_coe e.open_target.measurableSet).measurableSet_image.2
    (hc.measurable hA)

/-- **The fibre measure in coordinates**: `Leb_{g_q}(S) = √det G(φ q) · Leb(L_q S)`. -/
theorem fibreVolume_eq_chart {x₀ q : M} (hq : q ∈ (chartAt (𝔼 n) x₀).source)
    (S : Set (TangentSpace 𝓘(ℝ, 𝔼 n) q)) :
    fibreVolume n q S = ENNReal.ofReal √(chartGram x₀ (extChartAt 𝓘(ℝ, 𝔼 n) x₀ q)).det *
      volume ((tangentCoordChange 𝓘(ℝ, 𝔼 n) q x₀ q : (𝔼 n) →L[ℝ] (𝔼 n)) '' S) := by
  classical
  obtain ⟨I⟩ := exists_linearIsometryEquiv_tangentSpace (n := n) q
  let F : TangentSpace 𝓘(ℝ, 𝔼 n) q →L[ℝ] (𝔼 n) :=
    (tangentCoordChange 𝓘(ℝ, 𝔼 n) q x₀ q : (𝔼 n) →L[ℝ] (𝔼 n))
  let C : (𝔼 n) →L[ℝ] TangentSpace 𝓘(ℝ, 𝔼 n) q :=
    (chartFrame (E := 𝔼 n) x₀ q : (𝔼 n) →L[ℝ] (𝔼 n))
  let K : (𝔼 n) →L[ℝ] (𝔼 n) := (I.symm : TangentSpace 𝓘(ℝ, 𝔼 n) q →L[ℝ] (𝔼 n)).comp C
  have hKL : ∀ v, K (F v) = I.symm v := fun v ↦ by
    show I.symm (C (F v)) = I.symm v
    congr 1
    exact chartFrame_tangentCoordChange hq v
  have hCK : ∀ u, C u = I (K u) := fun u ↦ (I.apply_symm_apply (C u)).symm
  have h1 : fibreVolume n q S = volume (K '' (F '' S)) := by
    have hIS : I.symm '' S = I ⁻¹' S := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hx; exact ⟨I x, hx, by simp⟩
    rw [image_image, show (fun v ↦ K (F v)) = I.symm from funext hKL, hIS]
    exact (I.measurePreserving.measure_preimage_emb I.toHomeomorph.measurableEmbedding S).symm
  show fibreVolume n q S = _ * volume (F '' S)
  rw [h1, addHaar_image_continuousLinearMap]
  congr 2
  -- `|det K| = √det G`
  have hqs : q ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source := by rwa [extChartAt_source]
  have hy := (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_source hqs
  set b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis with hb
  set Km := LinearMap.toMatrix b b (K : (𝔼 n) →ₗ[ℝ] (𝔼 n)) with hKm
  have hG : chartGram x₀ (extChartAt 𝓘(ℝ, 𝔼 n) x₀ q) = Km.transpose * Km := by
    ext i j
    rw [chartGram_eq_chartMetric hy, chartMetric_apply, (extChartAt 𝓘(ℝ, 𝔼 n) x₀).left_inv hqs]
    have hi : (chartFrame (E := 𝔼 n) x₀ q (stdVec i) : TangentSpace 𝓘(ℝ, 𝔼 n) q) =
        I (K (stdVec i)) := hCK _
    have hj : (chartFrame (E := 𝔼 n) x₀ q (stdVec j) : TangentSpace 𝓘(ℝ, 𝔼 n) q) =
        I (K (stdVec j)) := hCK _
    rw [hi, hj, LinearIsometryEquiv.inner_map_map]
    simp [Matrix.mul_apply, hKm, LinearMap.toMatrix_apply, hb, PiLp.inner_apply, mul_comm]
  rw [hG, Matrix.det_mul, Matrix.det_transpose, Real.sqrt_mul_self_eq_abs, hKm,
    LinearMap.det_toMatrix]


omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- The slice of `tmChart z₀ '' A` over `φ(q)` is the coordinate image of the slice of `A`. -/
theorem slice_tmChart_image {z₀ : TM} {A : Set TM} (hAs : A ⊆ (tmChart z₀).source) {q : M}
    (hq : q ∈ (extChartAt 𝓘(ℝ, 𝔼 n) z₀.proj).source) :
    Prod.mk (extChartAt 𝓘(ℝ, 𝔼 n) z₀.proj q) ⁻¹' (tmChart z₀ '' A) =
      (tangentCoordChange 𝓘(ℝ, 𝔼 n) q z₀.proj q : (𝔼 n) →L[ℝ] (𝔼 n)) ''
        {v : TangentSpace 𝓘(ℝ, 𝔼 n) q | (⟨q, v⟩ : TM) ∈ A} := by
  ext w
  simp only [mem_preimage, mem_image]
  constructor
  · rintro ⟨⟨b, v⟩, hA, he⟩
    rw [tmChart_apply] at he
    have hb : b ∈ (extChartAt 𝓘(ℝ, 𝔼 n) z₀.proj).source := mem_tmChart_source.1 (hAs hA)
    have hbq : b = q := (extChartAt 𝓘(ℝ, 𝔼 n) z₀.proj).injOn hb hq (congrArg Prod.fst he)
    subst hbq
    exact ⟨v, hA, congrArg Prod.snd he⟩
  · rintro ⟨v, hA, rfl⟩
    exact ⟨⟨q, v⟩, hA, by rw [tmChart_apply]⟩

/-- **The measure `m` in a natural chart**: for measurable `A ⊆ dom (tmChart z₀)`,
`m(A) = ∫_{tmChart z₀ '' A} det G(y) d(y, w)`. -/
theorem tangentMeasure_eq_chart [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (z₀ : TM) {A : Set TM}
    (hA : MeasurableSet A) (hAs : A ⊆ (tmChart z₀).source) :
    tangentMeasure n μ A =
      ∫⁻ p in tmChart z₀ '' A, ENNReal.ofReal (chartDensity z₀.proj p) := by
  set d : (𝔼 n) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal √(chartGram z₀.proj y).det with hd
  set f : M → ℝ≥0∞ := fun q ↦ fibreVolume n q {v | (⟨q, v⟩ : TM) ∈ A} with hf
  set C := tmChart z₀ '' A with hC
  have hU : MeasurableSet (extChartAt 𝓘(ℝ, 𝔼 n) z₀.proj).source := (isOpen_extChartAt_source z₀.proj).measurableSet
  have hT : MeasurableSet (extChartAt 𝓘(ℝ, 𝔼 n) z₀.proj).target := (isOpen_extChartAt_target z₀.proj).measurableSet
  have hCm : MeasurableSet C := measurableSet_tmChart_image z₀ hA hAs
  have hfm : Measurable f := by
    have hfe : f = fun q ↦ tangentKernel n q A := funext fun q ↦ (tangentKernel_apply hA q).symm
    rw [hfe]
    exact (Measure.measurable_coe hA).comp (measurable_tangentKernel (n := n) (M := M))
  have hf0 : (extChartAt 𝓘(ℝ, 𝔼 n) z₀.proj).source.indicator f = f := by
    refine indicator_eq_self.2 fun q hq ↦ ?_
    by_contra hqU
    refine hq ?_
    have he : {v : TangentSpace 𝓘(ℝ, 𝔼 n) q | (⟨q, v⟩ : TM) ∈ A} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun v hv ↦ hqU (mem_tmChart_source.1 (hAs hv))
    show fibreVolume n q _ = 0
    rw [he, measure_empty]
  have hdm : AEMeasurable d (volume.restrict (extChartAt 𝓘(ℝ, 𝔼 n) z₀.proj).target) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((contDiffOn_sqrt_det_chartGram z₀.proj).continuousOn.aemeasurable hT)
  have hae : AEMeasurable (extChartAt 𝓘(ℝ, 𝔼 n) z₀.proj).symm ((volume.restrict (extChartAt 𝓘(ℝ, 𝔼 n) z₀.proj).target).withDensity d) :=
    ((continuousOn_extChartAt_symm z₀.proj).aemeasurable hT).mono_ac (withDensity_absolutelyContinuous _ _)
  -- left side as an integral over the chart target
  have hL : tangentMeasure n μ A = ∫⁻ y in (extChartAt 𝓘(ℝ, 𝔼 n) z₀.proj).target, d y * (d y * volume
      (Prod.mk y ⁻¹' C)) := by
    rw [tangentMeasure_apply μ hA]
    show ∫⁻ q, f q ∂μ = _
    rw [← hf0, lintegral_indicator hU,
      restrict_extChartAt_source_eq hμ z₀.proj, chartMeasure, ← lintegral_indicator hU,
      lintegral_map' ((hfm.indicator hU).aemeasurable) hae,
      lintegral_withDensity_eq_lintegral_mul₀ hdm
        (g := fun y ↦ (extChartAt 𝓘(ℝ, 𝔼 n) z₀.proj).source.indicator f
          ((extChartAt 𝓘(ℝ, 𝔼 n) z₀.proj).symm y))
        ((hfm.indicator hU).comp_aemeasurable
          ((continuousOn_extChartAt_symm z₀.proj).aemeasurable hT))]
    refine setLIntegral_congr_fun hT fun y hy ↦ ?_
    have hq : (extChartAt 𝓘(ℝ, 𝔼 n) z₀.proj).symm y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) z₀.proj).source :=
      (extChartAt 𝓘(ℝ, 𝔼 n) z₀.proj).map_target hy
    have hq' : (extChartAt 𝓘(ℝ, 𝔼 n) z₀.proj).symm y ∈ (chartAt (𝔼 n) z₀.proj).source := by
      rw [← extChartAt_source (I := 𝓘(ℝ, 𝔼 n))]; exact hq
    have hy' : extChartAt 𝓘(ℝ, 𝔼 n) z₀.proj ((extChartAt 𝓘(ℝ, 𝔼 n) z₀.proj).symm y) = y :=
      (extChartAt 𝓘(ℝ, 𝔼 n) z₀.proj).right_inv hy
    have hs := slice_tmChart_image (z₀ := z₀) hAs hq
    rw [hy'] at hs
    simp only [Pi.mul_apply, indicator_of_mem hq, hf]
    rw [fibreVolume_eq_chart hq', hy']
    exact congrArg (fun X : Set (𝔼 n) ↦ d y * (d y * volume X)) hs.symm
  -- right side by Tonelli
  have hR : ∫⁻ p in C, ENNReal.ofReal (chartDensity z₀.proj p) =
      ∫⁻ y in (extChartAt 𝓘(ℝ, 𝔼 n) z₀.proj).target, d y * (d y * volume (Prod.mk y ⁻¹' C)) := by
    have hCT : C ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) z₀.proj).target ×ˢ univ := by
      rintro _ ⟨ζ, hζ, rfl⟩
      exact ⟨mem_tmChart_target.1 ((tmChart z₀).map_source (hAs hζ)), trivial⟩
    have hgm : AEMeasurable (C.indicator fun p ↦ ENNReal.ofReal (chartDensity z₀.proj p))
        (volume.prod volume) := by
      refine (aemeasurable_indicator_iff hCm).2 ?_
      refine ENNReal.measurable_ofReal.comp_aemeasurable (ContinuousOn.aemeasurable ?_ hCm)
      refine fun p hp ↦ ContinuousAt.continuousWithinAt ?_
      have := ((contDiffOn_sqrt_det_chartGram z₀.proj).continuousOn.continuousAt
        ((isOpen_extChartAt_target z₀.proj).mem_nhds (hCT hp).1)).comp (f := Prod.fst)
        continuous_fst.continuousAt
      exact this.mul this
    rw [← lintegral_indicator hCm, volume_eq_prod, lintegral_prod _ hgm,
      ← lintegral_indicator hT]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) z₀.proj).target
    · rw [indicator_of_mem hy]
      have : ∀ w, C.indicator (fun p ↦ ENNReal.ofReal (chartDensity z₀.proj p)) (y, w) =
          (Prod.mk y ⁻¹' C).indicator (fun _ ↦ d y * d y) w := fun w ↦ by
        by_cases hw : (y, w) ∈ C
        · rw [indicator_of_mem hw, indicator_of_mem (show w ∈ Prod.mk y ⁻¹' C from hw),
            chartDensity, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        · rw [indicator_of_notMem hw, indicator_of_notMem (show w ∉ Prod.mk y ⁻¹' C from hw)]
      simp_rw [this]
      rw [lintegral_indicator_const (measurable_prodMk_left hCm), mul_assoc]
    · rw [indicator_of_notMem hy]
      have : ∀ w, C.indicator (fun p ↦ ENNReal.ofReal (chartDensity z₀.proj p)) (y, w) = 0 :=
        fun w ↦ indicator_of_notMem (fun h ↦ hy (hCT h).1) _
      simp_rw [this, lintegral_zero]
  rw [hL, hR]

end RicciGeometry
