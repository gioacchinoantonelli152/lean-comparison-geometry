module

public import IntermediateCurvature.Geometry.PolarCoordinates
public import IntermediateCurvature.Geometry.SegmentDomain
public import IntermediateCurvature.Foundations.RiemannianVolume
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Polar coordinates, part 2: the volume in exponential coordinates on all of `M` (BG4)

Setting: `M` modelled on `𝓘(ℝ, 𝔼 n)`, complete and connected, extended distance = Riemannian
distance, `μ` the Riemannian volume (`IsRiemannianVolume n M μ`).

* `addHaar_eq_zero_of_ray`: a measurable subset of a finite-dimensional space meeting every open
  ray from `0` in at most one point is Haar-null (disjoint dilates in a bounded ball);
* `measure_expMap_image_eq_zero`: `exp_p` maps Lebesgue-null sets to `μ`-null sets (countable
  chart cover + `addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero`);
* **`measure_expMap_image_eq_lintegral`** (BG4 (1), the one-chart restriction of
  `measure_expMap_image` removed): for measurable `A ⊆ T_pM ≅ 𝔼 n` with `exp_p` injective on `A`,
  `μ (exp_p '' A) = ∫⁻_A √det (expGram p v) dv`;
* `measure_expMap_segDom_diff_segInt`: the cut locus `exp_p (segDom \ segInt)` is `μ`-null;
* **`measure_inter_eball_eq_lintegral`**: for measurable `A ⊆ M`,
  `μ (A ∩ B(p, R)) = ∫⁻_{segInt ∩ exp_p⁻¹ A ∩ B_R(0)} √det (expGram p v) dv`;
* `continuous_sqrt_det_expGram`: the density `√det (expGram p ·)` is continuous.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Matrix MeasureTheory Metric
open scoped Manifold ContDiff Topology ENNReal Pointwise

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### Measure-theoretic preliminaries -/

/-- The trace on an open set of the preimage of a measurable set under a map continuous on it is
measurable. -/
theorem measurableSet_inter_preimage_of_continuousOn {α β : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β]
    [BorelSpace β] {f : α → β} {s : Set α} (hf : ContinuousOn f s) (hs : IsOpen s) {t : Set β}
    (ht : MeasurableSet t) : MeasurableSet (s ∩ f ⁻¹' t) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, -⟩
  · rw [empty_inter]; exact MeasurableSet.empty
  have hg : Measurable (s.piecewise f fun _ ↦ f x₀) :=
    hf.measurable_piecewise continuousOn_const hs.measurableSet
  have : s ∩ f ⁻¹' t = s ∩ (s.piecewise f fun _ ↦ f x₀) ⁻¹' t := by
    ext y
    simp only [mem_inter_iff, mem_preimage]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by simpa [Set.piecewise, h1] using h2⟩
  rw [this]
  exact hs.measurableSet.inter (hg ht)

/-- **Sets meeting every open ray at most once are null.** If `Z` is measurable and
`z ∈ Z`, `a > 0`, `a • z ∈ Z` force `a = 1`, then `μ Z = 0` for every additive Haar measure. -/
theorem addHaar_eq_zero_of_ray {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] (μ : Measure F)
    [μ.IsAddHaarMeasure] {Z : Set F} (hZ : MeasurableSet Z)
    (hray : ∀ z ∈ Z, ∀ a : ℝ, 0 < a → a • z ∈ Z → a = 1) : μ Z = 0 := by
  set c : ℕ → ℝ := fun k ↦ 1 + 1 / ((k : ℝ) + 1) with hcdef
  have hc1 : ∀ k, 1 ≤ c k := fun k ↦ by
    have : 0 < 1 / ((k : ℝ) + 1) := by positivity
    simp only [hcdef]; linarith
  have hc2 : ∀ k, c k ≤ 2 := fun k ↦ by
    have : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    simp only [hcdef]; linarith
  have hcinj : Injective c := by
    intro i j h
    simp only [hcdef, add_right_inj, one_div] at h
    have h' := inv_injective h
    exact_mod_cast add_right_cancel h'
  suffices H : ∀ R : ℕ, μ (Z ∩ ball 0 R) = 0 by
    refine measure_mono_null (fun z hz ↦ ?_) (measure_iUnion_null H)
    obtain ⟨R, hR⟩ := exists_nat_gt ‖z‖
    exact mem_iUnion.2 ⟨R, hz, mem_ball_zero_iff.2 hR⟩
  intro R
  set Y := Z ∩ ball (0 : F) R with hY
  have hYm : MeasurableSet Y := hZ.inter measurableSet_ball
  have hdisj : Pairwise (Disjoint on fun k ↦ c k • Y) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', hyy⟩
    simp only at hyy
    have hci : 0 < c i := lt_of_lt_of_le one_pos (hc1 i)
    have hcj : 0 < c j := lt_of_lt_of_le one_pos (hc1 j)
    have hy'eq : y' = (c i / c j) • y := by
      have : (c j)⁻¹ • (c j • y') = (c j)⁻¹ • (c i • y) := by rw [hyy]
      rwa [smul_smul, inv_mul_cancel₀ hcj.ne', one_smul, smul_smul, inv_mul_eq_div] at this
    have h1 := hray y hy.1 (c i / c j) (div_pos hci hcj) (hy'eq ▸ hy'.1)
    rw [div_eq_one_iff_eq hcj.ne'] at h1
    exact hij (hcinj h1)
  have hsub : (⋃ k, c k • Y) ⊆ ball (0 : F) (2 * R) := by
    refine iUnion_subset fun k ↦ ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hc1 k])]
    have := mem_ball_zero_iff.1 hy.2
    nlinarith [hc2 k, hc1 k, norm_nonneg y]
  have hle : ∀ k, μ Y ≤ μ (c k • Y) := fun k ↦ by
    rw [Measure.addHaar_smul_of_nonneg μ (by linarith [hc1 k])]
    calc μ Y = 1 * μ Y := (one_mul _).symm
      _ ≤ _ := by
        gcongr
        exact ENNReal.one_le_ofReal.2 (one_le_pow₀ (hc1 k))
  by_contra hne
  have htop : ∑' _k : ℕ, μ Y = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hne
  have hfin : ∑' k, μ (c k • Y) ≤ μ (ball (0 : F) (2 * R)) := by
    rw [← measure_iUnion hdisj (fun k ↦ hYm.const_smul₀ _)]
    exact measure_mono hsub
  have := (tsum_le_tsum hle).trans hfin
  rw [htop] at this
  exact measure_ball_lt_top.ne (top_le_iff.mp this)

/-! ### The exponential map and the Riemannian volume -/

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

/-- The density `√det (expGram p ·)` of `exp_p^* μ` is continuous (complete `M`). -/
theorem continuous_sqrt_det_expGram [CompleteSpace M] (p : M) :
    Continuous fun v : 𝔼 n ↦ √(expGram p v).det := by
  refine continuous_iff_continuousAt.mpr fun v ↦ ?_
  set x := expMap (E := 𝔼 n) p v with hx
  set f : (𝔼 n) → (𝔼 n) := fun u ↦ extChartAt 𝓘(ℝ, 𝔼 n) x (expMap (E := 𝔼 n) p u) with hf
  have hcont := continuous_expMap_fiber (E := 𝔼 n) (M := M) p
  have hO : IsOpen ((fun u : 𝔼 n ↦ expMap (E := 𝔼 n) p u) ⁻¹' (chartAt (𝔼 n) x).source) :=
    (chartAt (𝔼 n) x).open_source.preimage hcont
  have hvO : v ∈ (fun u : 𝔼 n ↦ expMap (E := 𝔼 n) p u) ⁻¹' (chartAt (𝔼 n) x).source :=
    mem_chart_source (𝔼 n) x
  have heq : (fun u : 𝔼 n ↦ √(expGram p u).det) =ᶠ[𝓝 v] fun u ↦
      |(fderiv ℝ f u).det| *
        √(chartGram x (extChartAt 𝓘(ℝ, 𝔼 n) x (expMap (E := 𝔼 n) p u))).det :=
    Filter.eventually_of_mem (hO.mem_nhds hvO) fun u hu ↦
      sqrt_det_expGram (mem_expDomain_of_completeSpace p u) hu
  refine ContinuousAt.congr ?_ heq.symm
  have hfv : ContDiffAt ℝ ∞ f v := contDiffAt_chart_expMap (mem_expDomain_of_completeSpace p v) hvO
  have h1 : ContinuousAt (fun u ↦ fderiv ℝ f u) v :=
    (hfv.fderiv_right (m := 0) (by simp)).continuousAt
  have h2 : ContinuousAt (fun u ↦ |(fderiv ℝ f u).det|) v :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp h1).abs
  have hy : f v ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x).target :=
    (extChartAt 𝓘(ℝ, 𝔼 n) x).map_source (by rw [extChartAt_source]; exact hvO)
  have h3 : ContinuousAt (fun y ↦ √(chartGram x y).det) (f v) :=
    ((contDiffOn_sqrt_det_chartGram x).continuousOn.continuousAt
      ((isOpen_extChartAt_target x).mem_nhds hy))
  exact h2.mul (h3.comp hfv.continuousAt)

variable [MeasurableSpace M] [BorelSpace M]

/-- **`exp_p` maps Lebesgue-null sets to `μ`-null sets.** -/
theorem measure_expMap_image_eq_zero [CompleteSpace M] [ConnectedSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) {S : Set (𝔼 n)} (hS : volume S = 0) :
    μ ((fun v : 𝔼 n ↦ expMap (E := 𝔼 n) p v) '' S) = 0 := by
  obtain ⟨s, hs⟩ := exists_seq_chartAt_source_cover (n := n) M
  set f : (𝔼 n) → M := fun v ↦ expMap (E := 𝔼 n) p v with hf
  have key : ∀ k, μ (f '' (S ∩ f ⁻¹' (chartAt (𝔼 n) (s k)).source)) = 0 := by
    intro k
    set x := s k
    set S' := S ∩ f ⁻¹' (chartAt (𝔼 n) x).source with hS'
    set g : (𝔼 n) → (𝔼 n) := fun u ↦ extChartAt 𝓘(ℝ, 𝔼 n) x (f u) with hg
    have hgd : DifferentiableOn ℝ g S' := fun v hv ↦
      ((contDiffAt_chart_expMap (mem_expDomain_of_completeSpace p v) hv.2).differentiableAt
        (by simp)).differentiableWithinAt
    have hnull : volume (g '' S') = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hgd
        (measure_mono_null inter_subset_left hS)
    set N := toMeasurable volume (g '' S') with hN
    set T := (extChartAt 𝓘(ℝ, 𝔼 n) x).source ∩ extChartAt 𝓘(ℝ, 𝔼 n) x ⁻¹' N with hT
    have hTm : MeasurableSet T :=
      measurableSet_inter_preimage_of_continuousOn (continuousOn_extChartAt x)
        (isOpen_extChartAt_source x) (measurableSet_toMeasurable _ _)
    have hsub : f '' S' ⊆ T := by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨by rw [extChartAt_source]; exact hv.2, subset_toMeasurable _ _ ⟨v, hv, rfl⟩⟩
    refine measure_mono_null hsub ?_
    rw [hμ x T hTm inter_subset_left]
    refine setLIntegral_measure_zero _ _ (measure_mono_null ?_ ((measure_toMeasurable _).trans hnull))
    rintro _ ⟨y, hy, rfl⟩
    exact hy.2
  refine measure_mono_null ?_ (measure_iUnion_null key)
  rintro _ ⟨v, hv, rfl⟩
  have hk : f v ∈ ⋃ k, (chartAt (𝔼 n) (s k)).source := by rw [hs]; exact mem_univ _
  obtain ⟨k, hk⟩ := mem_iUnion.1 hk
  exact mem_iUnion.2 ⟨k, v, ⟨hv, hk⟩, rfl⟩

/-- **The Riemannian volume in exponential coordinates** (BG4 (1): no chart restriction): for a
measurable `A ⊆ T_pM ≅ 𝔼 n` on which `exp_p` is injective,
`μ (exp_p '' A) = ∫⁻_A √det (expGram p v) dv`. -/
theorem measure_expMap_image_eq_lintegral [CompleteSpace M] [ConnectedSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) {A : Set (𝔼 n)} (hA : MeasurableSet A)
    (hinj : InjOn (fun v : 𝔼 n ↦ expMap (E := 𝔼 n) p v) A) :
    μ ((fun v : 𝔼 n ↦ expMap (E := 𝔼 n) p v) '' A) =
      ∫⁻ v in A, ENNReal.ofReal √(expGram p v).det := by
  obtain ⟨s, hs⟩ := exists_seq_chartAt_source_cover (n := n) M
  set f : (𝔼 n) → M := fun v ↦ expMap (E := 𝔼 n) p v with hf
  have hcont : Continuous f := continuous_expMap_fiber p
  set U : ℕ → Set M := fun k ↦ (chartAt (𝔼 n) (s k)).source with hU
  have hUm : ∀ k, MeasurableSet (U k) := fun k ↦ (chartAt (𝔼 n) (s k)).open_source.measurableSet
  set A' : ℕ → Set (𝔼 n) := fun k ↦ A ∩ f ⁻¹' disjointed U k with hA'
  have hA'm : ∀ k, MeasurableSet (A' k) := fun k ↦
    hA.inter (hcont.measurable (MeasurableSet.disjointed hUm k))
  have hAU : A = ⋃ k, A' k := by
    rw [hA', ← inter_iUnion, ← preimage_iUnion, iUnion_disjointed, hs, preimage_univ, inter_univ]
  have hdisjA : Pairwise (Disjoint on A') := fun i j hij ↦
    ((disjoint_disjointed U hij).preimage f).mono inter_subset_right inter_subset_right
  have hdisjI : Pairwise (Disjoint on fun k ↦ f '' A' k) := fun i j hij ↦
    (disjoint_disjointed U hij).mono
      ((image_mono inter_subset_right).trans (image_preimage_subset _ _))
      ((image_mono inter_subset_right).trans (image_preimage_subset _ _))
  have himm : ∀ k, MeasurableSet (f '' A' k) := fun k ↦
    (hA'm k).image_of_continuousOn_injOn hcont.continuousOn (hinj.mono inter_subset_left)
  rw [hAU, image_iUnion, measure_iUnion hdisjI himm, lintegral_iUnion hA'm hdisjA]
  congr 1
  funext k
  exact measure_expMap_image hμ p (s k) (hA'm k) (fun v _ ↦ mem_expDomain_of_completeSpace p v)
    (fun v hv ↦ disjointed_subset U k hv.2) (hinj.mono inter_subset_left)

/-- **The cut locus is null**: `μ (exp_p (segDom \ segInt)) = 0`. -/
theorem measure_expMap_segDom_diff_segInt [CompleteSpace M] [ConnectedSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) :
    μ ((fun v : 𝔼 n ↦ expMap (E := 𝔼 n) p v) '' (segDom (𝔼 n) p \ segInt (𝔼 n) p)) = 0 :=
  measure_expMap_image_eq_zero hμ p (addHaar_eq_zero_of_ray volume
    ((measurableSet_segDom p).diff (measurableSet_segInt p))
    fun _ hz _ ha haz ↦ segDom_diff_segInt_ray hz ha haz)

/-- **Volume of the part of a measurable set in a ball, in exponential coordinates**:
`μ (A ∩ B(p, R)) = ∫⁻_{segInt ∩ exp_p⁻¹ A ∩ B_R(0)} √det (expGram p v) dv`, where `B_R(0)` is the
ball of the Riemannian norm of `T_pM`. -/
theorem measure_inter_eball_eq_lintegral [CompleteSpace M] [ConnectedSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) {A : Set M} (hA : MeasurableSet A) (R : ℝ) :
    μ (A ∩ Metric.eball p (ENNReal.ofReal R)) =
      ∫⁻ v in segInt (𝔼 n) p ∩ (fun v : 𝔼 n ↦ expMap (E := 𝔼 n) p v) ⁻¹' A ∩
        tangentBall (𝔼 n) p R, ENNReal.ofReal √(expGram p v).det := by
  set f : (𝔼 n) → M := fun v ↦ expMap (E := 𝔼 n) p v with hf
  have hcont : Continuous f := continuous_expMap_fiber p
  set S := segInt (𝔼 n) p ∩ f ⁻¹' A ∩ tangentBall (𝔼 n) p R with hS
  have hSm : MeasurableSet S :=
    ((measurableSet_segInt p).inter (hcont.measurable hA)).inter
      (isOpen_tangentBall p R).measurableSet
  rw [← measure_expMap_image_eq_lintegral hμ p hSm
    ((injOn_expMap_segInt p).mono fun v hv ↦ hv.1.1)]
  refine le_antisymm ?_ (measure_mono ?_)
  · calc μ (A ∩ Metric.eball p (ENNReal.ofReal R))
        ≤ μ (f '' S ∪ f '' (segDom (𝔼 n) p \ segInt (𝔼 n) p)) := by
          refine measure_mono ?_
          rintro q ⟨hqA, hqB⟩
          obtain ⟨v, hv, rfl⟩ := exists_mem_segDom_expMap_eq (E := 𝔼 n) p q
          by_cases hvI : v ∈ segInt (𝔼 n) p
          · refine Or.inl ⟨v, ⟨⟨hvI, hqA⟩, ?_⟩, rfl⟩
            have h1 : edist p (f v) = _ := hv
            rw [Metric.mem_eball, edist_comm, h1] at hqB
            exact mem_tangentBall_iff_norm.mpr
              ((ENNReal.ofReal_lt_ofReal_iff'.mp hqB).1)
          · exact Or.inr ⟨v, ⟨hv, hvI⟩, rfl⟩
      _ ≤ μ (f '' S) + μ (f '' (segDom (𝔼 n) p \ segInt (𝔼 n) p)) := measure_union_le _ _
      _ = μ (f '' S) := by rw [measure_expMap_segDom_diff_segInt hμ p, add_zero]
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨hv.1.2, ?_⟩
    have h1 : edist p (f v) = _ := segInt_subset_segDom hv.1.1
    have hvR := mem_tangentBall_iff_norm.mp hv.2
    rw [Metric.mem_eball, edist_comm, h1]
    exact (ENNReal.ofReal_lt_ofReal_iff ((tnorm_nonneg p v).trans_lt hvR)).mpr hvR

end IntermediateCurvature
