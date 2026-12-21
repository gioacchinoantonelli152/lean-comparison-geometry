module

public import RicciGeometry.BV.InnerRegularEnergy

/-!
# Countable joining and inner regularity of `|Df|` on open sets

* `tvOpen_iUnion_le_of_exhaustion` (countable joining): for an open exhaustion `V i ⋐ V (i+1)`,
  `|Df|(⋃ V i) ≤ |Df|(V 1) + Σ_i |Df|(V (i+2) ∖ closure (V i))` for `f ∈ L¹_loc`;
* `tvOpen_eq_iSup_relCompact` (inner regularity): `|Df|(A) = sup { |Df|(A') : A' ⋐ A open }` for `A` open,
  `f ∈ L¹_loc` (no finiteness hypothesis on `f`).

Proof of the joining: the approximants `u i` on the annuli are glued by Lipschitz cutoffs
(`glueLim`, see `BV/InnerRegularGlue.lean`), with `L¹` errors on the compact transition sets chosen
summably small; the result is an admissible sequence for `⋃ V i`. Inner regularity follows since the
odd (resp. even) annuli are pairwise disjoint and `|Df|` is additive on disjoint open sets, so the tail of
the series tends to zero.

Reading: `M` connected (the author's convention), `μ` a Riemannian volume (Rademacher).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Topology
open scoped Manifold ContDiff ENNReal NNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {μ : Measure M} {f : M → ℝ}

/-- **Countable joining**: for an open exhaustion `V i`, `closure (V i) ⊆ V (i+1)` compact,
`|Df|(⋃ V i) ≤ |Df|(V 1) + Σ_i |Df|(V (i+2) ∖ closure (V i))` for `f ∈ L¹_loc`. -/
theorem tvOpen_iUnion_le_of_exhaustion (hμ : IsRiemannianVolume n M μ) {V : ℕ → Set M}
    (hVo : ∀ i, IsOpen (V i)) (hVc : ∀ i, IsCompact (closure (V i)))
    (hVs : ∀ i, closure (V i) ⊆ V (i + 1)) (hf : LocallyIntegrable f μ) :
    tvOpen n μ f (⋃ i, V i) ≤
      tvOpen n μ f (V 1) + ∑' i, tvOpen n μ f (V (i + 2) \ closure (V i)) := by
  by_cases hfin : tvOpen n μ f (V 1) + ∑' i, tvOpen n μ f (V (i + 2) \ closure (V i)) = ⊤
  · rw [hfin]; exact le_top
  have hV1 : tvOpen n μ f (V 1) ≠ ⊤ := fun h ↦ hfin (by rw [h]; simp)
  have hsum : ∑' i, tvOpen n μ f (V (i + 2) \ closure (V i)) ≠ ⊤ := fun h ↦ hfin (by rw [h]; simp)
  -- cutoffs
  have hcut : ∀ i, ∃ (φ : M → ℝ) (L : ℝ≥0), LipschitzWith L φ ∧ (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ x in 𝓝ˢ (closure (V i)), φ x = 1) ∧ IsCompact (tsupport φ) ∧ tsupport φ ⊆ V (i + 1) :=
    fun i ↦ exists_lipschitz_cutoff n (hVc i) (hVo (i + 1)) (hVs i)
  choose ψ L hLip hmem hone hcomp hsub using hcut
  have hG : GlueData V ψ L := ⟨hVo, hVs, hLip, hmem, hone, hcomp, hsub⟩
  -- the annuli have finite variation
  have hEfin : ∀ i, tvOpen n μ f (exhaustAnnulus V i) < ⊤ := by
    intro i
    rcases i with _ | k
    · exact lt_top_iff_ne_top.2 hV1
    · refine lt_of_le_of_lt (ENNReal.le_tsum (f := fun i ↦ tvOpen n μ f (V (i + 2) \ closure (V i))) k)
        (lt_top_iff_ne_top.2 hsum)
  set cc : ℕ → ℝ≥0∞ := fun i ↦ 1 + (L i : ℝ≥0∞) + (L (i - 1) : ℝ≥0∞) with hcc
  have hcc1 : ∀ i, 1 ≤ cc i := fun i ↦ by
    simp only [hcc]; exact le_add_right (le_add_right le_rfl)
  have hccL : ∀ i, (L i : ℝ≥0∞) ≤ cc i := fun i ↦ by
    simp only [hcc]
    calc (L i : ℝ≥0∞) ≤ 0 + (L i : ℝ≥0∞) + 0 := by simp
      _ ≤ _ := by gcongr <;> simp
  have hccL' : ∀ i, (L i : ℝ≥0∞) ≤ cc (i + 1) := fun i ↦ by
    simp only [hcc]
    calc (L i : ℝ≥0∞) ≤ 0 + 0 + (L i : ℝ≥0∞) := by simp
      _ ≤ _ := by simp
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε3 : ((ε : ℝ≥0∞) / 3) ≠ 0 :=
    (ENNReal.div_pos (by simpa using hε.ne') (by norm_num)).ne'
  obtain ⟨ε', hε'pos, hε'sum⟩ := ENNReal.exists_pos_sum_of_countable hε3 ℕ
  -- approximants on the annuli
  have hex : ∀ i k : ℕ, ∃ w : M → ℝ, LocallyLipschitzOn (exhaustAnnulus V i) w ∧
      ∫⁻ x in exhaustAnnulus V i, ENNReal.ofReal ‖rgrad (E := 𝔼 n) w x‖ ∂μ <
        tvOpen n μ f (exhaustAnnulus V i) + (ε' i : ℝ≥0∞) ∧
      cc i * ∫⁻ x in cutZ ψ i, ‖w x - f x‖ₑ ∂μ <
        (ε' i : ℝ≥0∞) ⊓ (((k + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
    intro i k
    have hlt : tvOpen n μ f (exhaustAnnulus V i) < tvOpen n μ f (exhaustAnnulus V i) + (ε' i : ℝ≥0∞) :=
      ENNReal.lt_add_right (hEfin i).ne (by simpa using (hε'pos i).ne')
    obtain ⟨u, hu, hut⟩ := exists_isLipApprox_lt hlt
    have hZ := hu.2 (cutZ ψ i) (hG.cutZ_subset_annulus i) (hG.isCompact_cutZ i)
    have hcZ : Tendsto (fun m ↦ cc i * ∫⁻ x in cutZ ψ i, ‖u m x - f x‖ₑ ∂μ) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hZ (Or.inr (by simp [hcc]))
    have hpos : (0 : ℝ≥0∞) < (ε' i : ℝ≥0∞) ⊓ (((k + 1 : ℕ) : ℝ≥0∞))⁻¹ :=
      lt_min (by simpa using hε'pos i) (by simp)
    obtain ⟨m, hm⟩ := (hcZ.eventually (gt_mem_nhds hpos)).exists
    exact ⟨u m, hu.1 m, hut m, hm⟩
  choose U hU1 hU2 hU3 using hex
  -- the glued sequence
  set W : ℕ → M → ℝ := fun k ↦ glueLim V ψ (fun i ↦ U i k) with hW
  have hWL : ∀ k, LocallyLipschitzOn (⋃ i, V i) (W k) := fun k ↦
    hG.locallyLipschitzOn_glueLim (fun i ↦ hU1 i k)
  have hZint : ∀ i k, ∫⁻ x in cutZ ψ i, ‖U i k x - f x‖ₑ ∂μ ≤ (((k + 1 : ℕ) : ℝ≥0∞))⁻¹ := fun i k ↦
    calc ∫⁻ x in cutZ ψ i, ‖U i k x - f x‖ₑ ∂μ ≤ cc i * ∫⁻ x in cutZ ψ i, ‖U i k x - f x‖ₑ ∂μ :=
          le_mul_of_one_le_left bot_le (hcc1 i)
      _ ≤ _ := (hU3 i k).le.trans inf_le_right
  have hconv : ∀ K ⊆ ⋃ i, V i, IsCompact K →
      Tendsto (fun k ↦ ∫⁻ x in K, ‖W k x - f x‖ₑ ∂μ) atTop (𝓝 0) := by
    intro K hKV hK
    obtain ⟨J, hJ⟩ := hK.elim_directed_cover V hVo hKV hG.V_mono.directed_le
    have hmeas : ∀ i k, AEMeasurable ((cutZ ψ i).indicator (fun y ↦ ‖U i k y - f y‖ₑ)) μ := by
      intro i k
      refine (aemeasurable_indicator_iff (hG.isCompact_cutZ i).measurableSet).2 ?_
      have hui : AEMeasurable (U i k) (μ.restrict (cutZ ψ i)) :=
        ((hU1 i k).continuousOn.mono (hG.cutZ_subset_annulus i)).aemeasurable
          (hG.isCompact_cutZ i).measurableSet
      exact (hui.sub (hf.integrableOn_isCompact (hG.isCompact_cutZ i)).aestronglyMeasurable.aemeasurable).enorm
    have hbound : ∀ k, ∫⁻ x in K, ‖W k x - f x‖ₑ ∂μ ≤ ((J + 2 : ℕ) : ℝ≥0∞) * (((k + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
      intro k
      calc ∫⁻ x in K, ‖W k x - f x‖ₑ ∂μ
          ≤ ∫⁻ x in K, ∑ i ∈ Finset.range (J + 2),
              (cutZ ψ i).indicator (fun y ↦ ‖U i k y - f y‖ₑ) x ∂μ :=
            setLIntegral_mono' hK.measurableSet fun x hx ↦
              hG.enorm_glueLim_sub_le (u := fun i ↦ U i k) (hJ hx)
        _ ≤ ∫⁻ x, ∑ i ∈ Finset.range (J + 2),
              (cutZ ψ i).indicator (fun y ↦ ‖U i k y - f y‖ₑ) x ∂μ := setLIntegral_le_lintegral _ _
        _ = ∑ i ∈ Finset.range (J + 2), ∫⁻ x in cutZ ψ i, ‖U i k x - f x‖ₑ ∂μ := by
            rw [lintegral_finsetSum' _ fun i _ ↦ hmeas i k]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact lintegral_indicator (hG.isCompact_cutZ i).measurableSet _
        _ ≤ ∑ i ∈ Finset.range (J + 2), (((k + 1 : ℕ) : ℝ≥0∞))⁻¹ :=
            Finset.sum_le_sum fun i _ ↦ hZint i k
        _ = _ := by simp
    have hlim : Tendsto (fun k : ℕ ↦ ((J + 2 : ℕ) : ℝ≥0∞) * (((k + 1 : ℕ) : ℝ≥0∞))⁻¹) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul
        ((ENNReal.tendsto_inv_nat_nhds_zero).comp (tendsto_add_atTop_nat 1))
        (Or.inr (ENNReal.natCast_ne_top (J + 2)) : _ ∨ _) (a := ((J + 2 : ℕ) : ℝ≥0∞))
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le) hbound
  have happrox : IsLipApprox μ f (⋃ i, V i) W := ⟨hWL, hconv⟩
  -- energy estimate
  have hS : ∀ i k, (L i : ℝ≥0∞) * ∫⁻ x in cutS ψ i, ‖U i k x - U (i + 1) k x‖ₑ ∂μ ≤
      (ε' i : ℝ≥0∞) + (ε' (i + 1) : ℝ≥0∞) := by
    intro i k
    have hSZ := hG.cutS_subset_cutZ i
    have hSZ' := hG.cutS_subset_cutZ_succ i
    have hSa := hG.cutZ_subset_annulus i
    have hSb := hG.cutZ_subset_annulus (i + 1)
    have hum : AEMeasurable (U i k) (μ.restrict (cutS ψ i)) :=
      ((hU1 i k).continuousOn.mono (hG.cutS_subset_cutZ i |>.trans hSa)).aemeasurable
        (hG.isCompact_cutS i).measurableSet
    have hfm : AEMeasurable f (μ.restrict (cutS ψ i)) :=
      (hf.integrableOn_isCompact (hG.isCompact_cutS i)).aestronglyMeasurable.aemeasurable
    have h1 : ∫⁻ x in cutS ψ i, ‖U i k x - U (i + 1) k x‖ₑ ∂μ ≤
        ∫⁻ x in cutZ ψ i, ‖U i k x - f x‖ₑ ∂μ + ∫⁻ x in cutZ ψ (i + 1), ‖U (i + 1) k x - f x‖ₑ ∂μ := by
      refine (lintegral_enorm_sub_le_add hum hfm).trans (add_le_add (lintegral_mono_set hSZ) ?_)
      refine le_trans (le_of_eq ?_) (lintegral_mono_set hSZ')
      exact lintegral_congr fun x ↦ by rw [enorm_sub_rev]
    calc (L i : ℝ≥0∞) * ∫⁻ x in cutS ψ i, ‖U i k x - U (i + 1) k x‖ₑ ∂μ
        ≤ (L i : ℝ≥0∞) * (∫⁻ x in cutZ ψ i, ‖U i k x - f x‖ₑ ∂μ +
            ∫⁻ x in cutZ ψ (i + 1), ‖U (i + 1) k x - f x‖ₑ ∂μ) := mul_le_mul' le_rfl h1
      _ = (L i : ℝ≥0∞) * ∫⁻ x in cutZ ψ i, ‖U i k x - f x‖ₑ ∂μ +
            (L i : ℝ≥0∞) * ∫⁻ x in cutZ ψ (i + 1), ‖U (i + 1) k x - f x‖ₑ ∂μ := mul_add _ _ _
      _ ≤ cc i * ∫⁻ x in cutZ ψ i, ‖U i k x - f x‖ₑ ∂μ +
            cc (i + 1) * ∫⁻ x in cutZ ψ (i + 1), ‖U (i + 1) k x - f x‖ₑ ∂μ :=
          add_le_add (mul_le_mul' (hccL i) le_rfl) (mul_le_mul' (hccL' i) le_rfl)
      _ ≤ (ε' i : ℝ≥0∞) + (ε' (i + 1) : ℝ≥0∞) :=
          add_le_add ((hU3 i k).le.trans inf_le_left) ((hU3 (i + 1) k).le.trans inf_le_left)
  have hE : ∀ k, ∫⁻ x in ⋃ i, V i, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (W k) x‖ ∂μ ≤
      tvOpen n μ f (V 1) + ∑' i, tvOpen n μ f (V (i + 2) \ closure (V i)) + ε := by
    intro k
    refine (hG.lintegral_glueLim_le hμ (u := fun i ↦ U i k) (fun i ↦ hU1 i k)).trans ?_
    have hε'le : ∑' i, (ε' i : ℝ≥0∞) ≤ (ε : ℝ≥0∞) / 3 := hε'sum.le
    have hshift : ∑' i, (ε' (i + 1) : ℝ≥0∞) ≤ ∑' i, (ε' i : ℝ≥0∞) :=
      ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective (fun i ↦ (ε' i : ℝ≥0∞))
    have e1 : ∑' i, ∫⁻ x in exhaustAnnulus V i, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (U i k) x‖ ∂μ ≤
        (tvOpen n μ f (V 1) + ∑' i, tvOpen n μ f (V (i + 2) \ closure (V i))) +
          ∑' i, (ε' i : ℝ≥0∞) := by
      calc _ ≤ ∑' i, (tvOpen n μ f (exhaustAnnulus V i) + (ε' i : ℝ≥0∞)) :=
            ENNReal.tsum_le_tsum fun i ↦ (hU2 i k).le
        _ = ∑' i, tvOpen n μ f (exhaustAnnulus V i) + ∑' i, (ε' i : ℝ≥0∞) := ENNReal.tsum_add
        _ = _ := by rw [tsum_eq_zero_add' ENNReal.summable]; rfl
    have e2 : ∑' i, (L i : ℝ≥0∞) * ∫⁻ x in cutS ψ i, ‖U i k x - U (i + 1) k x‖ₑ ∂μ ≤
        ∑' i, (ε' i : ℝ≥0∞) + ∑' i, (ε' i : ℝ≥0∞) :=
      calc _ ≤ ∑' i, ((ε' i : ℝ≥0∞) + (ε' (i + 1) : ℝ≥0∞)) := ENNReal.tsum_le_tsum fun i ↦ hS i k
        _ = ∑' i, (ε' i : ℝ≥0∞) + ∑' i, (ε' (i + 1) : ℝ≥0∞) := ENNReal.tsum_add
        _ ≤ _ := add_le_add le_rfl hshift
    calc _ ≤ ((tvOpen n μ f (V 1) + ∑' i, tvOpen n μ f (V (i + 2) \ closure (V i))) +
          ∑' i, (ε' i : ℝ≥0∞)) + (∑' i, (ε' i : ℝ≥0∞) + ∑' i, (ε' i : ℝ≥0∞)) := add_le_add e1 e2
      _ ≤ ((tvOpen n μ f (V 1) + ∑' i, tvOpen n μ f (V (i + 2) \ closure (V i))) +
          (ε : ℝ≥0∞) / 3) + ((ε : ℝ≥0∞) / 3 + (ε : ℝ≥0∞) / 3) :=
          add_le_add (add_le_add le_rfl hε'le) (add_le_add hε'le hε'le)
      _ = _ := by
          rw [add_assoc _ ((ε : ℝ≥0∞) / 3), ← add_assoc ((ε : ℝ≥0∞) / 3), ENNReal.add_thirds]
  refine (tvOpen_le_of_isLipApprox happrox).trans (liminf_le_of_frequently_le' ?_)
  exact (Eventually.of_forall hE).frequently

/-- `|Df|(∅) = 0`. -/
theorem tvOpen_empty : tvOpen n μ f ∅ = 0 := by
  refine le_antisymm ?_ bot_le
  refine (tvOpen_le_of_isLipApprox (n := n) (u := fun _ _ ↦ (0 : ℝ))
    ⟨fun _ x hx ↦ absurd hx (notMem_empty x), fun K hK _ ↦ ?_⟩).trans (le_of_eq ?_)
  · have : K = ∅ := subset_empty_iff.1 hK
    subst this; simp
  · simp

/-- Finite additivity of `|Df|` on pairwise disjoint open sets. -/
theorem tvOpen_biUnion_range_of_disjoint {D : ℕ → Set M} (hD : ∀ m, IsOpen (D m))
    (hdisj : Pairwise (Function.onFun Disjoint D)) (N : ℕ) :
    tvOpen n μ f (⋃ m ∈ Finset.range N, D m) = ∑ m ∈ Finset.range N, tvOpen n μ f (D m) := by
  induction N with
  | zero => simp [tvOpen_empty]
  | succ N ih =>
    have hU : IsOpen (⋃ m ∈ Finset.range N, D m) :=
      isOpen_iUnion fun m ↦ isOpen_iUnion fun _ ↦ hD m
    have hdj : Disjoint (⋃ m ∈ Finset.range N, D m) (D N) :=
      Set.disjoint_iUnion₂_left.2 fun m hm ↦ hdisj (by
        have := Finset.mem_range.1 hm; omega)
    rw [Finset.sum_range_succ, ← ih, ← tvOpen_union_of_disjoint hU (hD N) hdj]
    congr 1
    ext x
    simp only [mem_iUnion, mem_union, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨m, hm, hx⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | rfl
      · exact Or.inl ⟨m, h, hx⟩
      · exact Or.inr hx
    · rintro (⟨m, hm, hx⟩ | hx)
      · exact ⟨m, hm.trans (Nat.lt_succ_self _), hx⟩
      · exact ⟨N, Nat.lt_succ_self _, hx⟩

/-- **Inner regularity** of `|Df|` on open sets: for `A` open and `f ∈ L¹_loc`,
`|Df|(A) = sup { |Df|(A') : A' open, closure A' compact, closure A' ⊆ A }`. No finiteness
hypothesis on `f`. -/
theorem tvOpen_eq_iSup_relCompact (hμ : IsRiemannianVolume n M μ) (hf : LocallyIntegrable f μ)
    {A : Set M} (hA : IsOpen A) :
    tvOpen n μ f A = ⨆ (A' : Set M) (_ : IsOpen A') (_ : IsCompact (closure A'))
      (_ : closure A' ⊆ A), tvOpen n μ f A' := by
  refine le_antisymm ?_ (iSup₂_le fun A' _ ↦ iSup₂_le fun _ hA'A ↦
    tvOpen_mono_set (subset_closure.trans hA'A))
  set s := ⨆ (A' : Set M) (_ : IsOpen A') (_ : IsCompact (closure A'))
      (_ : closure A' ⊆ A), tvOpen n μ f A' with hsdef
  have hbd : ∀ A' : Set M, IsOpen A' → IsCompact (closure A') → closure A' ⊆ A →
      tvOpen n μ f A' ≤ s := fun A' h1 h2 h3 ↦
    le_iSup₂_of_le A' h1 (le_iSup₂_of_le h2 h3 le_rfl)
  by_cases hs : s = ⊤
  · rw [hs]; exact le_top
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  obtain ⟨V, hVo, hVc, hVs, hVA, hVU⟩ := exists_open_exhaustion hA
  have hmono : Monotone V := monotone_nat_of_le_succ fun i ↦ subset_closure.trans (hVs i)
  have hVle : ∀ i, tvOpen n μ f (V i) ≤ s := fun i ↦
    hbd _ (hVo i) (hVc i) ((hVs i).trans (hVA _))
  set D : ℕ → Set M := fun i ↦ V (i + 2) \ closure (V i) with hD
  have hDo : ∀ i, IsOpen (D i) := fun i ↦ (hVo _).sdiff isClosed_closure
  have hpar : ∀ r m m' : ℕ, m < m' → Disjoint (D (2 * m + r)) (D (2 * m' + r)) := fun r m m' h ↦
    Set.disjoint_left.2 fun x hx hx' ↦ hx'.2 (subset_closure (hmono (by omega) hx.1))
  have hpart : ∀ r N : ℕ, ∑ m ∈ Finset.range N, tvOpen n μ f (D (2 * m + r)) ≤ s := by
    intro r N
    have hdisj : Pairwise (Function.onFun Disjoint fun m ↦ D (2 * m + r)) := by
      intro m m' hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hpar r m m' h
      · exact (hpar r m' m h).symm
    rw [← tvOpen_biUnion_range_of_disjoint (n := n) (μ := μ) (f := f)
      (D := fun m ↦ D (2 * m + r)) (fun m ↦ hDo _) hdisj N]
    refine (tvOpen_mono_set (n := n) (μ := μ) (f := f) (B := V (2 * N + r)) ?_).trans (hVle _)
    refine iUnion₂_subset fun m hm ↦ fun x hx ↦ hmono ?_ hx.1
    have := Finset.mem_range.1 hm
    show 2 * m + r + 2 ≤ 2 * N + r
    omega
  have hpar_tsum : ∀ r : ℕ, ∑' m, tvOpen n μ f (D (2 * m + r)) ≤ s := fun r ↦ by
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_le fun N ↦ hpart r N
  have hsum : ∑' i, tvOpen n μ f (D i) ≠ ⊤ := by
    rw [← tsum_even_add_odd (f := fun i ↦ tvOpen n μ f (D i)) ENNReal.summable ENNReal.summable]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hs, hs⟩) (add_le_add ?_ ?_)
    · simpa using hpar_tsum 0
    · exact hpar_tsum 1
  have hT := ENNReal.tendsto_sum_nat_add (fun i ↦ tvOpen n μ f (D i)) hsum
  have hT' : Tendsto (fun m : ℕ ↦ ∑' k, tvOpen n μ f (D (m + k))) atTop (𝓝 0) := by
    refine hT.congr fun m ↦ tsum_congr fun k ↦ ?_
    rw [add_comm]
  have hup : ∀ m : ℕ, tvOpen n μ f A ≤ s + ∑' k, tvOpen n μ f (D (m + k)) := by
    intro m
    have hU' : (⋃ i, V (m + i)) = A := by
      refine subset_antisymm (iUnion_subset fun i ↦ hVA _) ?_
      rw [← hVU]
      exact iUnion_subset fun j ↦ (hmono (Nat.le_add_left j m)).trans (subset_iUnion (fun i ↦ V (m + i)) j)
    have := tvOpen_iUnion_le_of_exhaustion (V := fun i ↦ V (m + i)) hμ (fun i ↦ hVo _)
      (fun i ↦ hVc _) (fun i ↦ hVs _) hf
    rw [hU'] at this
    exact this.trans (add_le_add (hVle _) le_rfl)
  have := ge_of_tendsto' (tendsto_const_nhds (x := s) |>.add hT') hup
  simpa using this

end RicciGeometry
