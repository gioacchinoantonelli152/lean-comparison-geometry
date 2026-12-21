module

public import RicciGeometry.BV.CoareaBorelMeasure

/-!
# Theorem 6.10 (coarea formula) on Borel sets, and its second formula

* `coarea`: for `f ∈ BV_loc(M)` and `B` Borel, `t ↦ P({f > t}, B)` is a.e.-measurable (Lebesgue measurable)
  and `|Df|(B) = ∫⁻ t, P({f > t}, B)`;
* `lintegral_tvMeasure_eq`: `∫ v d|Df| = ∫⁻ t, ∫ v dP({f > t}, ·)` for Borel `v : M → [0, ∞]`.

Here `P({f > t}, B)` is `tvBorel n μ χ_{f>t} B` (Property (1)), and `|Dχ_{f>t}|` in the second formula is
`tvMeasure n μ χ_{f>t}` (the zero measure at the Lebesgue-null set of levels where no such measure exists).
Both are proved first for a measurable `f` and transferred to an arbitrary `f` by a.e.-invariance.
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

/-- `BV_loc` is invariant under a.e.-equality. -/
theorem bvLoc_congr_ae {f g : M → ℝ} (h : f =ᵐ[μ] g) (hf : BVLoc n μ f) : BVLoc n μ g := by
  refine ⟨locallyIntegrableOn_univ.1 ((locallyIntegrableOn_univ.2 hf.1).congr
    (by simpa [Measure.restrict_univ] using h)), fun A hA hAc ↦ ?_⟩
  rw [← tvOpen_congr_ae (ae_restrict_of_ae h)]
  exact hf.2 A hA hAc

/-- Coarea formula for a measurable `f`. -/
theorem coarea_of_measurable (hμ : IsRiemannianVolume n M μ) {f : M → ℝ} (hfm : Measurable f)
    (hf : BVLoc n μ f) (hB : MeasurableSet B) :
    AEMeasurable (fun t : ℝ ↦ tvBorel n μ ({x | t < f x}.indicator (1 : M → ℝ)) B) ∧
      tvBorel n μ f B = ∫⁻ t : ℝ, tvBorel n μ ({x | t < f x}.indicator (1 : M → ℝ)) B := by
  have hgood := ae_bvLoc_levelInd hμ hfm hf
  have h1 : ∀ᵐ t : ℝ, levelMeasure n μ f t B = tvBorel n μ (levelInd f t) B := by
    filter_upwards [hgood] with t ht using tvMeasure_apply hμ ht hB
  refine ⟨(aemeasurable_levelMeasure hμ hfm hf hB).congr h1, ?_⟩
  rw [← tvMeasure_apply hμ hf hB, tvMeasure_apply_eq_lintegral hμ hfm hf hB]
  exact lintegral_congr_ae h1

/-- **Theorem 6.10 (coarea formula).** For `f ∈ BV_loc(M)` and a Borel set `B`, the map
`t ↦ P({f > t}, B)` is (Lebesgue) measurable and `|Df|(B) = ∫_{-∞}^{+∞} P({f > t}, B) dt`. -/
theorem coarea (hμ : IsRiemannianVolume n M μ) {f : M → ℝ} (hf : BVLoc n μ f)
    (hB : MeasurableSet B) :
    AEMeasurable (fun t : ℝ ↦ tvBorel n μ ({x | t < f x}.indicator (1 : M → ℝ)) B) ∧
      tvBorel n μ f B = ∫⁻ t : ℝ, tvBorel n μ ({x | t < f x}.indicator (1 : M → ℝ)) B := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have hae : f =ᵐ[μ] (hf.1.aestronglyMeasurable.aemeasurable).mk f :=
    hf.1.aestronglyMeasurable.aemeasurable.ae_eq_mk
  have hg := coarea_of_measurable hμ (hf.1.aestronglyMeasurable.aemeasurable.measurable_mk)
    (bvLoc_congr_ae hae hf) hB
  have e1 := tvBorel_congr_ae (n := n) hae
  have e2 : ∀ t : ℝ, tvBorel n μ ({x | t < f x}.indicator (1 : M → ℝ)) =
      tvBorel n μ ({x | t < (hf.1.aestronglyMeasurable.aemeasurable).mk f x}.indicator
        (1 : M → ℝ)) := fun t ↦ tvBorel_congr_ae (indicator_levelSet_ae_eq hae t)
  simp_rw [e2, e1]
  exact hg

/-- Second formula of Theorem 6.10 for a measurable `f`, with a.e.-measurability of the inner integral. -/
theorem lintegral_tvMeasure_eq_of_measurable (hμ : IsRiemannianVolume n M μ) {f : M → ℝ}
    (hfm : Measurable f) (hf : BVLoc n μ f) {v : M → ℝ≥0∞} (hv : Measurable v) :
    AEMeasurable (fun t : ℝ ↦ ∫⁻ x, v x ∂(levelMeasure n μ f t)) ∧
      ∫⁻ x, v x ∂(tvMeasure n μ f) = ∫⁻ t : ℝ, ∫⁻ x, v x ∂(levelMeasure n μ f t) := by
  refine Measurable.ennreal_induction
    (motive := fun v ↦ AEMeasurable (fun t : ℝ ↦ ∫⁻ x, v x ∂(levelMeasure n μ f t)) ∧
      ∫⁻ x, v x ∂(tvMeasure n μ f) = ∫⁻ t : ℝ, ∫⁻ x, v x ∂(levelMeasure n μ f t)) ?_ ?_ ?_ hv
  · intro c s hs
    simp_rw [lintegral_indicator_const hs]
    refine ⟨(aemeasurable_levelMeasure hμ hfm hf hs).const_mul c, ?_⟩
    rw [tvMeasure_apply_eq_lintegral hμ hfm hf hs,
      lintegral_const_mul'' c (aemeasurable_levelMeasure hμ hfm hf hs)]
  · intro a b _ ha hb iha ihb
    simp only [Pi.add_apply, lintegral_add_left ha]
    refine ⟨iha.1.add ihb.1, ?_⟩
    rw [lintegral_add_left' iha.1, iha.2, ihb.2]
  · intro g hg hmono ih
    have h1 : ∀ ν : Measure M, ∫⁻ x, ⨆ k, g k x ∂ν = ⨆ k, ∫⁻ x, g k x ∂ν := fun ν ↦
      lintegral_iSup hg hmono
    simp_rw [h1]
    refine ⟨AEMeasurable.iSup fun k ↦ (ih k).1, ?_⟩
    rw [lintegral_iSup' (fun k ↦ (ih k).1)
      (ae_of_all _ fun t k l hkl ↦ lintegral_mono fun x ↦ hmono hkl x)]
    exact iSup_congr fun k ↦ (ih k).2

/-- **Theorem 6.10, second formula.** For `f ∈ BV_loc(M)` and Borel `v : M → [0, ∞]`,
`∫ v d|Df| = ∫_{-∞}^{+∞} ∫ v dP({f > t}, ·) dt`. -/
theorem lintegral_tvMeasure_eq (hμ : IsRiemannianVolume n M μ) {f : M → ℝ} (hf : BVLoc n μ f)
    {v : M → ℝ≥0∞} (hv : Measurable v) :
    ∫⁻ x, v x ∂(tvMeasure n μ f) =
      ∫⁻ t : ℝ, ∫⁻ x, v x ∂(tvMeasure n μ ({x | t < f x}.indicator (1 : M → ℝ))) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have hae : f =ᵐ[μ] (hf.1.aestronglyMeasurable.aemeasurable).mk f :=
    hf.1.aestronglyMeasurable.aemeasurable.ae_eq_mk
  have hg := (lintegral_tvMeasure_eq_of_measurable hμ
    (hf.1.aestronglyMeasurable.aemeasurable.measurable_mk) (bvLoc_congr_ae hae hf) hv).2
  have e1 := tvMeasure_congr_ae (n := n) hae
  have e2 : ∀ t : ℝ, tvMeasure n μ ({x | t < f x}.indicator (1 : M → ℝ)) =
      tvMeasure n μ ({x | t < (hf.1.aestronglyMeasurable.aemeasurable).mk f x}.indicator
        (1 : M → ℝ)) := fun t ↦ tvMeasure_congr_ae (indicator_levelSet_ae_eq hae t)
  simp_rw [e2, e1]
  exact hg

end RicciGeometry
