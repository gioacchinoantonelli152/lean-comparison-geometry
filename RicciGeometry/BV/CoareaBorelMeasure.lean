module

public import RicciGeometry.BV.CoareaBorelAux

/-!
# Coarea on Borel sets: measurability and the identity `|Df| = ∫ |Dχ_{f>t}| dt`

For a measurable `f ∈ BV_loc(M)` and `φ t := tvMeasure n μ (χ_{f>t})`:

* `aemeasurable_levelMeasure`: `t ↦ φ t B` is a.e.-measurable for every Borel `B`
  (Dynkin's π-λ argument over the opens, using `measurable_perimeterIn_levelSets`);
* `tvMeasure_apply_eq_lintegral`: `|Df|(B) = ∫⁻ t, φ t B` for every Borel `B`
  (`Λ B := ∫⁻ φ t B` is a measure, equal to `|Df|` on opens by the open-set coarea formula and finite on an
  exhaustion, hence equal on Borel sets by `Measure.ext_of_generateFrom_of_iUnion`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Topology TopologicalSpace
open scoped Manifold ContDiff ENNReal NNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {μ : Measure M} {A B : Set M}

/-- At a level `t` with `χ_{f>t} ∈ BV_loc`, the level measure of an open set is the perimeter. -/
theorem levelMeasure_apply_of_isOpen (hμ : IsRiemannianVolume n M μ) {f : M → ℝ} {t : ℝ}
    (ht : BVLoc n μ (levelInd f t)) {U : Set M} (hU : IsOpen U) :
    levelMeasure n μ f t U = perimeterIn n μ {x | t < f x} U := by
  rw [levelMeasure, tvMeasure_apply hμ ht hU.measurableSet, tvBorel_of_isOpen hU]
  rfl

/-- **Measurability of the level measures.** For a measurable `f ∈ BV_loc` and a Borel set `B`,
`t ↦ |Dχ_{f>t}|(B)` is a.e.-measurable. -/
theorem aemeasurable_levelMeasure (hμ : IsRiemannianVolume n M μ) {f : M → ℝ} (hfm : Measurable f)
    (hf : BVLoc n μ f) (hB : MeasurableSet B) :
    AEMeasurable (fun t : ℝ ↦ levelMeasure n μ f t B) := by
  obtain ⟨V, hVo, hVc, hVmono, hVU, -⟩ := exists_exhaustion_relCompact (n := n) (M := M)
  have hgood := ae_bvLoc_levelInd hμ hfm hf
  have hfin : ∀ᵐ t : ℝ, ∀ j, levelMeasure n μ f t (V j) < ⊤ := by
    filter_upwards [hgood] with t ht j
    rw [levelMeasure_apply_of_isOpen hμ ht (hVo j)]
    exact ht.2 _ (hVo j) (hVc j)
  have key : ∀ B : Set M, MeasurableSet B →
      ∀ j, AEMeasurable (fun t : ℝ ↦ levelMeasure n μ f t (B ∩ V j)) := by
    intro B hB
    refine MeasurableSpace.induction_on_inter
      (C := fun B _ ↦ ∀ j, AEMeasurable (fun t : ℝ ↦ levelMeasure n μ f t (B ∩ V j)))
      (s := {s : Set M | IsOpen s}) (by rw [BorelSpace.measurable_eq (α := M)]; rfl)
      isPiSystem_isOpen ?_ ?_ ?_ ?_ B hB
    · intro j; simp
    · intro U hU j
      have hUV : IsOpen (U ∩ V j) := hU.inter (hVo j)
      refine (measurable_perimeterIn_levelSets hμ hUV hf.1).aemeasurable.congr ?_
      filter_upwards [hgood] with t ht
      exact (levelMeasure_apply_of_isOpen hμ ht hUV).symm
    · intro C hC ih j
      have h1 : (fun t : ℝ ↦ levelMeasure n μ f t (V j) - levelMeasure n μ f t (C ∩ V j)) =ᵐ[volume]
          fun t : ℝ ↦ levelMeasure n μ f t (Cᶜ ∩ V j) := by
        filter_upwards [hfin] with t ht
        rw [show Cᶜ ∩ V j = V j \ (C ∩ V j) by ext x; simp; tauto]
        exact (measure_diff inter_subset_right (hC.inter (hVo j).measurableSet).nullMeasurableSet
          ((measure_mono inter_subset_right).trans_lt (ht j)).ne).symm
      refine AEMeasurable.congr ?_ h1
      have hVj : AEMeasurable (fun t : ℝ ↦ levelMeasure n μ f t (V j)) := by
        have := ih j
        have h2 : (fun t : ℝ ↦ perimeterIn n μ {x | t < f x} (V j)) =ᵐ[volume]
            fun t : ℝ ↦ levelMeasure n μ f t (V j) := by
          filter_upwards [hgood] with t ht using (levelMeasure_apply_of_isOpen hμ ht (hVo j)).symm
        exact (measurable_perimeterIn_levelSets hμ (hVo j) hf.1).aemeasurable.congr h2
      exact hVj.sub (ih j)
    · intro g hdisj hgm ih j
      simp_rw [iUnion_inter]
      have : ∀ t : ℝ, levelMeasure n μ f t (⋃ i, g i ∩ V j) =
          ∑' i, levelMeasure n μ f t (g i ∩ V j) := fun t ↦
        measure_iUnion (hdisj.mono fun i k h ↦ h.mono inter_subset_left inter_subset_left)
          fun i ↦ (hgm i).inter (hVo j).measurableSet
      simp_rw [this]
      exact AEMeasurable.ennreal_tsum fun i ↦ ih i j
  have hunion : ∀ t : ℝ, levelMeasure n μ f t B = ⨆ j, levelMeasure n μ f t (B ∩ V j) := fun t ↦ by
    rw [← Monotone.measure_iUnion (fun i k h ↦ inter_subset_inter_right _ (hVmono h)),
      ← inter_iUnion, hVU, inter_univ]
  simp_rw [hunion]
  exact AEMeasurable.iSup fun j ↦ key B hB j

/-- The measure `B ↦ ∫⁻ t, |Dχ_{f>t}|(B)` (countably additive on Borel sets by monotone convergence and the
a.e.-measurability `aemeasurable_levelMeasure`). -/
def levelIntegralMeasure (hμ : IsRiemannianVolume n M μ) {f : M → ℝ} (hfm : Measurable f)
    (hf : BVLoc n μ f) : Measure M :=
  Measure.ofMeasurable (fun B _ ↦ ∫⁻ t : ℝ, levelMeasure n μ f t B) (by simp)
    (fun B hB hd ↦ by
      simp_rw [measure_iUnion hd hB]
      exact lintegral_tsum fun i ↦ aemeasurable_levelMeasure hμ hfm hf (hB i))

theorem levelIntegralMeasure_apply (hμ : IsRiemannianVolume n M μ) {f : M → ℝ} (hfm : Measurable f)
    (hf : BVLoc n μ f) (hB : MeasurableSet B) :
    levelIntegralMeasure hμ hfm hf B = ∫⁻ t : ℝ, levelMeasure n μ f t B :=
  Measure.ofMeasurable_apply B hB

/-- **Theorem 6.10, measure form for a measurable representative**: `|Df|(B) = ∫⁻ t, |Dχ_{f>t}|(B)` for
every Borel `B`, with `|Dχ_{f>t}|` the measure of Property (1). -/
theorem tvMeasure_apply_eq_lintegral (hμ : IsRiemannianVolume n M μ) {f : M → ℝ}
    (hfm : Measurable f) (hf : BVLoc n μ f) (hB : MeasurableSet B) :
    tvMeasure n μ f B = ∫⁻ t : ℝ, levelMeasure n μ f t B := by
  have hgood := ae_bvLoc_levelInd hμ hfm hf
  have heq : tvMeasure n μ f = levelIntegralMeasure hμ hfm hf := by
    obtain ⟨V, hVo, hVc, -, hVU, -⟩ := exists_exhaustion_relCompact (n := n) (M := M)
    refine Measure.ext_of_generateFrom_of_iUnion {s : Set M | IsOpen s} V
      (by rw [BorelSpace.measurable_eq (α := M)]; rfl) isPiSystem_isOpen hVU hVo ?_ ?_
    · intro i
      rw [tvMeasure_apply hμ hf (hVo i).measurableSet, tvBorel_of_isOpen (hVo i)]
      exact (hf.2 _ (hVo i) (hVc i)).ne
    · intro U hU
      have hU' : IsOpen U := hU
      rw [levelIntegralMeasure_apply hμ hfm hf hU'.measurableSet,
        tvMeasure_apply hμ hf hU'.measurableSet, tvBorel_of_isOpen hU',
        tvOpen_eq_lintegral_perimeterIn hμ hU' hf.1]
      refine lintegral_congr_ae ?_
      filter_upwards [hgood] with t ht
      exact (levelMeasure_apply_of_isOpen hμ ht hU').symm
  rw [heq, levelIntegralMeasure_apply hμ hfm hf hB]

end RicciGeometry
