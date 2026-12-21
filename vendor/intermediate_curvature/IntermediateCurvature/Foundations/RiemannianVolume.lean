module

public import IntermediateCurvature.Statement.IsRiemannianVolume
public import IntermediateCurvature.Foundations.RiemannianVolumeChart
public import IntermediateCurvature.Foundations.RiemannianVolumeCover

/-!
# The Riemannian volume measure: Euclidean case, uniqueness, existence

* `isRiemannianVolume_euclidean_aux`: Lebesgue measure is the Riemannian volume of `𝔼 n`
  (the preferred chart is the identity and the chart Gram matrix is the identity matrix).
* `isRiemannianVolume_unique_aux`: on a connected manifold, two measures satisfying the chart
  characterization agree (countable chart cover, `exists_seq_chartAt_source_cover`).
* `exists_isRiemannianVolume_aux`: on a connected manifold, gluing the chart measures
  `φ_x⁻¹_* (√det g^{(x)} · Leb|_{φ_x(U_x)})` along a countable measurable partition subordinate to
  chart sources yields a measure satisfying the characterization in *every* preferred chart, by
  the chart compatibility `setLIntegral_chartDensity_eq` (change of variables).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open scoped RealInnerProductSpace ContDiff Manifold ENNReal Topology

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Lebesgue measure is the Riemannian volume of Euclidean space. -/
theorem isRiemannianVolume_euclidean_aux (n : ℕ) :
    IsRiemannianVolume n (𝔼 n) (volume : Measure (𝔼 n)) := by
  intro x A _ _
  have hG : ∀ y, chartGram (n := n) x y = 1 := by
    intro y
    ext i j
    have hf : ⇑(extChartAt 𝓘(ℝ, 𝔼 n) x).symm = id := by
      rw [extChartAt_model_space_eq_id]; rfl
    have hD : ∀ v : 𝔼 n,
        (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (extChartAt 𝓘(ℝ, 𝔼 n) x).symm y v : 𝔼 n) = v := by
      intro v
      rw [hf, mfderiv_id]
      rfl
    simp only [chartGram, Matrix.of_apply]
    refine (congrArg₂ (@inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y)) _)
      (hD (EuclideanSpace.single i 1)) (hD (EuclideanSpace.single j 1))).trans ?_
    change ⟪(EuclideanSpace.single i 1 : 𝔼 n), EuclideanSpace.single j 1⟫ = _
    simp [EuclideanSpace.inner_single_left, Matrix.one_apply]
  simp [hG]

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [MeasurableSpace M] [BorelSpace M]

/-- Images of measurable subsets of a chart source are measurable. -/
theorem measurableSet_extChartAt_image (x : M) {A : Set M} (hA : MeasurableSet A)
    (hAx : A ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x).source) :
    MeasurableSet (extChartAt 𝓘(ℝ, 𝔼 n) x '' A) := by
  classical
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) x
  rw [φ.image_eq_target_inter_inv_preimage hAx]
  have htm : MeasurableSet φ.target := (isOpen_extChartAt_target x).measurableSet
  have hg : Measurable (φ.target.piecewise φ.symm (fun _ ↦ x)) :=
    (continuousOn_extChartAt_symm x).measurable_piecewise continuousOn_const htm
  have : φ.target ∩ φ.symm ⁻¹' A = φ.target ∩ (φ.target.piecewise φ.symm (fun _ ↦ x)) ⁻¹' A := by
    ext y
    simp only [mem_inter_iff, mem_preimage]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by simpa [Set.piecewise, h1] using h2⟩
  rw [this]
  exact htm.inter (hg hA)

/-- Two measures agreeing on measurable subsets of every chart source agree (connected `M`). -/
theorem measure_eq_of_forall_chart [ConnectedSpace M] {μ ν : Measure M}
    (h : ∀ (x : M) (A : Set M), MeasurableSet A → A ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x).source →
      μ A = ν A) : μ = ν := by
  obtain ⟨s, hs⟩ := exists_seq_chartAt_source_cover (n := n) M
  set U : ℕ → Set M := fun k ↦ (chartAt (𝔼 n) (s k)).source with hU
  have hUm : ∀ k, MeasurableSet (U k) := fun k ↦ (chartAt (𝔼 n) (s k)).open_source.measurableSet
  ext S hS
  have hS' : S = ⋃ k, S ∩ disjointed U k := by
    rw [← inter_iUnion, iUnion_disjointed, hs, inter_univ]
  have hm : ∀ k, MeasurableSet (S ∩ disjointed U k) := fun k ↦
    hS.inter (MeasurableSet.disjointed hUm k)
  have hd : Pairwise (Function.onFun Disjoint fun k ↦ S ∩ disjointed U k) := fun i j hij ↦
    ((disjoint_disjointed U) hij).mono inter_subset_right inter_subset_right
  rw [hS', measure_iUnion hd hm, measure_iUnion hd hm]
  congr 1
  funext k
  refine h (s k) _ (hm k) ?_
  rw [extChartAt_source]
  exact inter_subset_right.trans (disjointed_subset U k)

variable [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- Uniqueness of the Riemannian volume (connected `M`). -/
theorem isRiemannianVolume_unique_aux [ConnectedSpace M] {μ ν : Measure M}
    (hμ : IsRiemannianVolume n M μ) (hν : IsRiemannianVolume n M ν) : μ = ν :=
  measure_eq_of_forall_chart fun x A hA hAx ↦ (hμ x A hA hAx).trans (hν x A hA hAx).symm

/-- **Chart compatibility**: the chart integrals of the Riemannian density over the images of
a measurable set lying in two chart sources agree. -/
theorem setLIntegral_chartDensity_eq {x x' : M} {A : Set M} (hA : MeasurableSet A)
    (hAx : A ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x).source) (hAx' : A ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x').source) :
    ∫⁻ y in extChartAt 𝓘(ℝ, 𝔼 n) x '' A, ENNReal.ofReal √(chartGram x y).det =
      ∫⁻ y in extChartAt 𝓘(ℝ, 𝔼 n) x' '' A, ENNReal.ofReal √(chartGram x' y).det := by
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) x with hφ
  set φ' := extChartAt 𝓘(ℝ, 𝔼 n) x' with hφ'
  set B := φ '' A with hBdef
  have hB : MeasurableSet B := measurableSet_extChartAt_image x hA hAx
  have hBW : B ⊆ (φ.symm ≫ φ').source := by
    rintro _ ⟨a, ha, rfl⟩
    refine chartTransition_source_iff.2 ⟨φ.map_source (hAx ha), ?_⟩
    rw [φ.left_inv (hAx ha)]
    exact hAx' ha
  have himage : chartTransition x x' '' B = φ' '' A := by
    rw [chartTransition, image_comp, hBdef, φ.symm_image_image_of_subset_source hAx]
  have hinj : InjOn (chartTransition x x') B := by
    intro a ha b hb hab
    have ha' := chartTransition_source_iff.1 (hBW ha)
    have hb' := chartTransition_source_iff.1 (hBW hb)
    have h1 : φ.symm a = φ.symm b := φ'.injOn ha'.2 hb'.2 hab
    calc a = φ (φ.symm a) := (φ.right_inv ha'.1).symm
      _ = φ (φ.symm b) := by rw [h1]
      _ = b := φ.right_inv hb'.1
  have hf' : ∀ y ∈ B, HasFDerivWithinAt (chartTransition x x')
      (fderiv ℝ (chartTransition x x') y) B y := fun y hy ↦
    (differentiableAt_chartTransition (hBW hy)).hasFDerivAt.hasFDerivWithinAt
  rw [← himage, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hB hf' hinj]
  refine setLIntegral_congr_fun hB fun y hy ↦ ?_
  rw [sqrt_det_chartGram_eq (hBW hy), ENNReal.ofReal_mul (abs_nonneg _)]

/-- The chart measure of `x`: the push-forward under `φ_x⁻¹` of `√det g^{(x)}` times Lebesgue
measure on the chart target. -/
def chartMeasure (x : M) : Measure M :=
  ((volume.restrict (extChartAt 𝓘(ℝ, 𝔼 n) x).target).withDensity
    fun y ↦ ENNReal.ofReal √(chartGram (n := n) x y).det).map (extChartAt 𝓘(ℝ, 𝔼 n) x).symm

theorem chartMeasure_apply (x : M) {A : Set M} (hA : MeasurableSet A)
    (hAx : A ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x).source) :
    chartMeasure (n := n) x A =
      ∫⁻ y in extChartAt 𝓘(ℝ, 𝔼 n) x '' A, ENNReal.ofReal √(chartGram x y).det := by
  have htm : MeasurableSet (extChartAt 𝓘(ℝ, 𝔼 n) x).target :=
    (isOpen_extChartAt_target x).measurableSet
  have hae : AEMeasurable (extChartAt 𝓘(ℝ, 𝔼 n) x).symm
      ((volume.restrict (extChartAt 𝓘(ℝ, 𝔼 n) x).target).withDensity
        fun y ↦ ENNReal.ofReal √(chartGram (n := n) x y).det) :=
    ((continuousOn_extChartAt_symm x).aemeasurable htm).mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [chartMeasure, Measure.map_apply_of_aemeasurable hae hA, withDensity_apply',
    Measure.restrict_restrict' htm, inter_comm,
    ← (extChartAt 𝓘(ℝ, 𝔼 n) x).image_eq_target_inter_inv_preimage hAx]

/-- Existence of the Riemannian volume (connected `M`). -/
theorem exists_isRiemannianVolume_aux [ConnectedSpace M] :
    ∃ μ : Measure M, IsRiemannianVolume n M μ := by
  obtain ⟨s, hs⟩ := exists_seq_chartAt_source_cover (n := n) M
  set U : ℕ → Set M := fun k ↦ (chartAt (𝔼 n) (s k)).source with hU
  have hUm : ∀ k, MeasurableSet (U k) := fun k ↦ (chartAt (𝔼 n) (s k)).open_source.measurableSet
  refine ⟨Measure.sum fun k ↦ (chartMeasure (n := n) (s k)).restrict (disjointed U k),
    fun x A hA hAx ↦ ?_⟩
  have hm : ∀ k, MeasurableSet (A ∩ disjointed U k) := fun k ↦
    hA.inter (MeasurableSet.disjointed hUm k)
  have hsub : ∀ k, A ∩ disjointed U k ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) (s k)).source := fun k ↦ by
    rw [extChartAt_source]
    exact inter_subset_right.trans (disjointed_subset U k)
  have hsubx : ∀ k, A ∩ disjointed U k ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x).source := fun k ↦
    inter_subset_left.trans hAx
  have hdisj : Pairwise (Function.onFun Disjoint fun k ↦ extChartAt 𝓘(ℝ, 𝔼 n) x '' (A ∩ disjointed U k)) := by
    intro i j hij
    simp only [Function.onFun]
    rw [Set.disjoint_iff_inter_eq_empty,
      ← (extChartAt 𝓘(ℝ, 𝔼 n) x).injOn.image_inter (hsubx i) (hsubx j)]
    have : (A ∩ disjointed U i) ∩ (A ∩ disjointed U j) = ∅ :=
      Set.disjoint_iff_inter_eq_empty.1
        (((disjoint_disjointed U) hij).mono inter_subset_right inter_subset_right)
    rw [this, image_empty]
  rw [Measure.sum_apply _ hA]
  calc ∑' k, ((chartMeasure (n := n) (s k)).restrict (disjointed U k)) A
      = ∑' k, ∫⁻ y in extChartAt 𝓘(ℝ, 𝔼 n) x '' (A ∩ disjointed U k),
          ENNReal.ofReal √(chartGram x y).det := by
        congr 1
        funext k
        rw [Measure.restrict_apply hA, chartMeasure_apply _ (hm k) (hsub k),
          setLIntegral_chartDensity_eq (hm k) (hsub k) (hsubx k)]
    _ = ∫⁻ y in ⋃ k, extChartAt 𝓘(ℝ, 𝔼 n) x '' (A ∩ disjointed U k),
          ENNReal.ofReal √(chartGram x y).det :=
        (lintegral_iUnion (fun k ↦ measurableSet_extChartAt_image x (hm k) (hsubx k)) hdisj _).symm
    _ = _ := by rw [← image_iUnion, ← inter_iUnion, iUnion_disjointed, hs, inter_univ]

end IntermediateCurvature
