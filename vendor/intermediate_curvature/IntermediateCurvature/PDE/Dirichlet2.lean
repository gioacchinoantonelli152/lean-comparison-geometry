module

public import IntermediateCurvature.PDE.ChartTransfer3
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Measure-theoretic tools for the global Dirichlet problem

* `ae_of_forall_nhds`: on a second countable space, a property holding a.e. near every point of
  `U` holds a.e. on `U`.
* `fatou_fast`: Fatou's lemma for fast Cauchy families of nonnegative functions.
* `measure_source_inter_preimage_null`, `ae_source_of_ae_chart`: Lebesgue-null sets in a chart are
  null for the Riemannian volume.
* `isOpenPosMeasure_of_isRiemannianVolume`: nonempty open sets have positive volume.
* `exists_cutoff_manifold`, `contMDiff_mul_of_tsupport`: smooth cut-offs on `M`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace IntermediateCurvature.PDE

section General

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}

/-- **Local-to-global a.e.** on a second countable space. -/
theorem ae_of_forall_nhds [SecondCountableTopology X] {U : Set X} {P : X → Prop}
    (h : ∀ z ∈ U, ∃ V ∈ 𝓝 z, ∀ᵐ x ∂μ, x ∈ V → x ∈ U → P x) : ∀ᵐ x ∂μ, x ∈ U → P x := by
  choose! V hV hae using h
  obtain ⟨t, htU, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := U) (f := V) fun z hz ↦ mem_nhdsWithin_of_mem_nhds (hV z hz)
  have hall : ∀ᵐ x ∂μ, ∀ z ∈ t, x ∈ V z → x ∈ U → P x :=
    (ae_ball_iff htc).2 fun z hz ↦ hae z (htU hz)
  filter_upwards [hall] with x hx hxU
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hcov hxU)
  exact hx z hz hxz hxU

omit [TopologicalSpace X] in
/-- **Fatou's lemma for fast Cauchy families.** If `g k l ≥ 0`, `∫ g k l ≤ a 4^{-N}` for
`N ≤ k, l`, and `g k l → G k` a.e. as `l → ∞`, then `G k` is integrable with
`∫ G k ≤ a 4^{-k}`. -/
theorem fatou_fast {g : ℕ → ℕ → X → ℝ} {G : ℕ → X → ℝ} {a : ℝ} (hg0 : ∀ k l x, 0 ≤ g k l x)
    (hgi : ∀ k l, Integrable (g k l) μ)
    (hb : ∀ N k l, N ≤ k → N ≤ l → ∫ x, g k l x ∂μ ≤ a * (1 / 4 : ℝ) ^ N)
    (hlim : ∀ k, ∀ᵐ x ∂μ, Tendsto (fun l ↦ g k l x) atTop (𝓝 (G k x))) (k : ℕ) :
    Integrable (G k) μ ∧ ∫ x, G k x ∂μ ≤ a * (1 / 4 : ℝ) ^ k := by
  have hG0 : ∀ᵐ x ∂μ, 0 ≤ G k x := (hlim k).mono fun x hx ↦
    ge_of_tendsto hx (Eventually.of_forall fun l ↦ hg0 k l x)
  have hGm : AEStronglyMeasurable (G k) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun l ↦ (hgi k l).1) (hlim k)
  have ha : 0 ≤ a * (1 / 4 : ℝ) ^ k :=
    (integral_nonneg (hg0 k k)).trans (hb k k k le_rfl le_rfl)
  have hlin : ∫⁻ x, ENNReal.ofReal (G k x) ∂μ ≤ ENNReal.ofReal (a * (1 / 4 : ℝ) ^ k) := by
    calc ∫⁻ x, ENNReal.ofReal (G k x) ∂μ
        = ∫⁻ x, liminf (fun l ↦ ENNReal.ofReal (g k l x)) atTop ∂μ := by
          refine lintegral_congr_ae ((hlim k).mono fun x hx ↦ ?_)
          exact ((ENNReal.continuous_ofReal.tendsto _).comp hx).liminf_eq.symm
      _ ≤ liminf (fun l ↦ ∫⁻ x, ENNReal.ofReal (g k l x) ∂μ) atTop :=
          lintegral_liminf_le' fun l ↦ (hgi k l).1.aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal (a * (1 / 4 : ℝ) ^ k) := by
          refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
          filter_upwards [eventually_ge_atTop k] with l hl
          rw [← ofReal_integral_eq_lintegral_ofReal (hgi k l)
            (Eventually.of_forall fun x ↦ hg0 k l x)]
          exact ENNReal.ofReal_le_ofReal (hb k k l le_rfl hl)
  refine ⟨⟨hGm, (hasFiniteIntegral_iff_ofReal hG0).2 (hlin.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hG0 hGm]
  exact ENNReal.toReal_le_of_le_ofReal ha hlin

end General

section Cutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A smooth function with support in `U` times a function smooth on `U` is smooth. -/
theorem contMDiff_mul_of_tsupport {η g : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hη : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ η) (hηU : tsupport η ⊆ U)
    (hg : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ g U) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x ↦ η x * g x) := by
  intro x
  by_cases hx : x ∈ U
  · exact (hη x).mul ((hg x hx).contMDiffAt (hU.mem_nhds hx))
  · have hx' : x ∉ tsupport η := fun h ↦ hx (hηU h)
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx'] with y hy
    simp [hy]

/-- **Smooth cut-off on a manifold**: `0 ≤ η ≤ 1`, compact support in `O`, `η = 1` on an open
neighbourhood of the compact set `K`. -/
theorem exists_cutoff_manifold [T2Space M] [SigmaCompactSpace M] {K O : Set M} (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ η : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ O ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧ ∃ W, IsOpen W ∧ K ⊆ W ∧ ∀ x ∈ W, η x = 1 := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨L₁, hL₁c, hKL₁, hL₁O⟩ := exists_compact_between hK hO hKO
  obtain ⟨L₂, hL₂c, hL₁L₂, hL₂O⟩ := exists_compact_between hL₁c hO hL₁O
  obtain ⟨η, hη, hrange, hsupp, h1⟩ := exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, E) (n := ⊤)
    isOpen_interior hL₁c.isClosed hL₁L₂
  have hts : tsupport η ⊆ L₂ := by
    rw [tsupport, hsupp]; exact closure_minimal interior_subset hL₂c.isClosed
  exact ⟨η, hη, hL₂c.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans hL₂O,
    fun x ↦ hrange ⟨x, rfl⟩, interior L₁, isOpen_interior, hKL₁,
    fun x hx ↦ (h1 x).1 (interior_subset hx)⟩

end Cutoff

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- Preimages of measurable sets under a chart (restricted to its source) are measurable. -/
theorem measurableSet_source_inter_preimage (x₀ : M) {N : Set (𝔼 n)} (hN : MeasurableSet N) :
    MeasurableSet ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).source ∩ extChartAt 𝓘(ℝ, 𝔼 n) x₀ ⁻¹' N) := by
  classical
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) x₀ with hφ
  have hsm : MeasurableSet φ.source := (isOpen_extChartAt_source x₀).measurableSet
  have hg : Measurable (φ.source.piecewise φ (fun _ ↦ φ x₀)) :=
    (continuousOn_extChartAt x₀).measurable_piecewise continuousOn_const hsm
  have e : φ.source ∩ φ ⁻¹' N = φ.source ∩ (φ.source.piecewise φ (fun _ ↦ φ x₀)) ⁻¹' N := by
    ext z
    simp only [mem_inter_iff, mem_preimage]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by simpa [Set.piecewise, h1] using h2⟩
  rw [e]
  exact hsm.inter (hg hN)

/-- Lebesgue-null sets in the chart at `x₀` pull back to `μ`-null sets. -/
theorem measure_source_inter_preimage_null (hμ : IsRiemannianVolume n M μ) (x₀ : M)
    {N : Set (𝔼 n)} (hN : volume N = 0) :
    μ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).source ∩ extChartAt 𝓘(ℝ, 𝔼 n) x₀ ⁻¹' N) = 0 := by
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) x₀ with hφ
  set N' := toMeasurable volume N with hN'
  have hA : MeasurableSet (φ.source ∩ φ ⁻¹' N') :=
    measurableSet_source_inter_preimage x₀ (measurableSet_toMeasurable _ _)
  refine measure_mono_null (inter_subset_inter_right _
    (preimage_mono (subset_toMeasurable volume N))) ?_
  rw [hμ x₀ _ hA inter_subset_left]
  refine le_antisymm ?_ bot_le
  calc ∫⁻ y in φ '' (φ.source ∩ φ ⁻¹' N'), ENNReal.ofReal √(chartGram x₀ y).det
      ≤ ∫⁻ y in N', ENNReal.ofReal √(chartGram x₀ y).det :=
        lintegral_mono_set (by rintro _ ⟨z, hz, rfl⟩; exact hz.2)
    _ = 0 := setLIntegral_measure_zero _ _ (by rw [hN', measure_toMeasurable]; exact hN)

/-- A property holding for Lebesgue-a.e. point of the chart target holds `μ`-a.e. on the chart
source. -/
theorem ae_source_of_ae_chart (hμ : IsRiemannianVolume n M μ) (x₀ : M) {P : M → Prop}
    (h : ∀ᵐ y, y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target →
      P ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) :
    ∀ᵐ z ∂μ, z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source → P z := by
  rw [ae_iff] at h ⊢
  refine measure_mono_null (fun z hz ↦ ?_) (measure_source_inter_preimage_null hμ x₀ h)
  simp only [mem_ofPred_eq, Classical.not_imp] at hz
  refine ⟨hz.1, ?_⟩
  simp only [mem_preimage, mem_ofPred_eq, Classical.not_imp]
  refine ⟨(extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_source hz.1, ?_⟩
  rw [(extChartAt 𝓘(ℝ, 𝔼 n) x₀).left_inv hz.1]
  exact hz.2

/-- Nonempty open sets have positive Riemannian volume. -/
theorem isOpenPosMeasure_of_isRiemannianVolume (hμ : IsRiemannianVolume n M μ) :
    μ.IsOpenPosMeasure := by
  refine ⟨fun V hV hne ↦ ?_⟩
  obtain ⟨z, hz⟩ := hne
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) z with hφ
  have hAo : IsOpen (φ.source ∩ V) := (isOpen_extChartAt_source z).inter hV
  have hA0 : μ (φ.source ∩ V) ≠ 0 := by
    rw [hμ z _ hAo.measurableSet inter_subset_left]
    have hS : φ '' (φ.source ∩ V) = φ.target ∩ φ.symm ⁻¹' (φ.source ∩ V) :=
      φ.image_eq_target_inter_inv_preimage inter_subset_left
    have hSo : IsOpen (φ '' (φ.source ∩ V)) := by
      rw [hS]
      exact (continuousOn_extChartAt_symm z).isOpen_inter_preimage
        (isOpen_extChartAt_target z) hAo
    have hSne : (φ '' (φ.source ∩ V)).Nonempty :=
      ⟨φ z, z, ⟨mem_extChartAt_source z, hz⟩, rfl⟩
    have hST : φ '' (φ.source ∩ V) ⊆ φ.target := by rw [hS]; exact inter_subset_left
    have hρm : AEMeasurable (fun y ↦ ENNReal.ofReal √(chartGram z y).det)
        (volume.restrict (φ '' (φ.source ∩ V))) :=
      (ENNReal.continuous_ofReal.comp_continuousOn
        ((contDiffOn_sqrt_det_chartGram (n := n) (M := M) z).continuousOn.mono hST)).aemeasurable
        hSo.measurableSet
    intro h0
    rw [lintegral_eq_zero_iff' hρm, EventuallyEq, ae_restrict_iff' hSo.measurableSet] at h0
    have hvol : volume (φ '' (φ.source ∩ V)) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [h0] with y hy hyS
      have h1 := hy hyS
      simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at h1
      exact (Real.sqrt_pos.mpr (det_chartGram_pos (hST hyS))).not_ge h1
    exact (hSo.measure_pos volume hSne).ne' hvol
  exact fun h ↦ hA0 (measure_mono_null inter_subset_right h)

end IntermediateCurvature.PDE
