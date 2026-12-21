module

public import RicciGeometry.Analysis.MeyersSerrinLocal

/-!
# Local Meyers-Serrin: partition of unity, exhaustion, `W^{1,2}(Ω) ⊆ H^{1,2}_loc(Ω)`

* `exists_smooth_approx_compact`: for `u ∈ W^{1,2}(Ω)` with weak gradient `V` and compact `K ⊆ Ω`
  there are smooth `w` with `∫⁻_K ‖w - u‖² ≤ ε` and `∫⁻_K ‖∇w - V‖² ≤ ε` (finite smooth partition of
  unity on a compact neighbourhood of `K` subordinate to chart balls, `memW12_smooth_mul`,
  `exists_smooth_approx_of_chart`).
* `isH12LocLimit_of_hasWeakGradOn`: `u ∈ W^{1,2}(Ω)` with weak gradient `V` is in `H^{1,2}_loc(Ω)`
  with gradient `V` (diagonal sequence over a compact exhaustion of `Ω`).
* `isH12LocLimit_of_memW12On`: the same for `MemW12On`, together with the measurability side
  conditions `hVm`, `hVn` of `le_moser_H12`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The lower integral of `‖∑ a_i‖²` is at most `|s|` times the sum of those of `‖a_i‖²`. -/
theorem lintegral_enorm_sq_sum_le {α ι : Type*} [MeasurableSpace α] {T : α → Type*}
    [∀ x, NormedAddCommGroup (T x)] {ν : Measure α} (s : Finset ι) (a : ι → ∀ x, T x)
    (ha : ∀ i ∈ s, AEMeasurable (fun x ↦ ‖a i x‖ₑ ^ 2) ν) :
    ∫⁻ x, ‖∑ i ∈ s, a i x‖ₑ ^ 2 ∂ν ≤ (s.card : ℝ≥0∞) * ∑ i ∈ s, ∫⁻ x, ‖a i x‖ₑ ^ 2 ∂ν := by
  have hpt : ∀ x, ‖∑ i ∈ s, a i x‖ₑ ^ 2 ≤ (s.card : ℝ≥0∞) * ∑ i ∈ s, ‖a i x‖ₑ ^ 2 := by
    intro x
    rw [enorm_sq_eq_ofReal]
    have h1 : ‖∑ i ∈ s, a i x‖ ^ 2 ≤ s.card * ∑ i ∈ s, ‖a i x‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq
    calc ENNReal.ofReal (‖∑ i ∈ s, a i x‖ ^ 2)
        ≤ ENNReal.ofReal (s.card * ∑ i ∈ s, ‖a i x‖ ^ 2) := ENNReal.ofReal_le_ofReal h1
      _ = (s.card : ℝ≥0∞) * ∑ i ∈ s, ‖a i x‖ₑ ^ 2 := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by positivity)]
        simp only [enorm_sq_eq_ofReal]
  calc ∫⁻ x, ‖∑ i ∈ s, a i x‖ₑ ^ 2 ∂ν
      ≤ ∫⁻ x, (s.card : ℝ≥0∞) * ∑ i ∈ s, ‖a i x‖ₑ ^ 2 ∂ν := lintegral_mono hpt
    _ = _ := by
      rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), lintegral_finsetSum' s ha]

section Glue

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- A finite sum of smooth functions is smooth. -/
theorem cmdiff_finset_sum {ι : Type*} (s : Finset ι) {f : ι → M → ℝ}
    (hf : ∀ i ∈ s, CMDiff ∞ (f i)) : CMDiff ∞ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact contMDiff_const
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

variable {μ : Measure M} {Ω : Set M} {u : M → ℝ} {V : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x}

/-- **Approximation on a compact set.** -/
theorem exists_smooth_approx_compact [SigmaCompactSpace M] (hμ : IsRiemannianVolume n M μ)
    (hΩ : IsOpen Ω) (hu : MemLp u 2 (μ.restrict Ω)) (hV : RicciGeometry.HasWeakGradOn μ Ω u V)
    (hV2 : Integrable (fun x ↦ ‖V x‖ ^ 2) (μ.restrict Ω)) {K : Set M} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : M → ℝ, CMDiff ∞ w ∧ ∫⁻ x in K, ‖w x - u x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal ε ∧
      ∫⁻ x in K, ‖rgrad (E := 𝔼 n) w x - V x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal ε := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  obtain ⟨K', hK'c, hKK', hK'Ω⟩ := exists_compact_between hK hΩ hKΩ
  have hex : ∀ p : Ω, ∃ L : Set M, IsCompact L ∧ ({p.1} : Set M) ⊆ interior L ∧
      L ⊆ Ω ∩ (chartAt (𝔼 n) p.1).source := fun p ↦
    exists_compact_between isCompact_singleton (hΩ.inter (chartAt (𝔼 n) p.1).open_source)
      (singleton_subset_iff.2 ⟨p.2, mem_chart_source _ p.1⟩)
  choose L hLc hpL hLs using hex
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, 𝔼 n) hK'c.isClosed
    (fun p : Ω ↦ interior (L p)) (fun p ↦ isOpen_interior)
    (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hK'Ω hx⟩, hpL _ rfl⟩)
  have hρc : ∀ i : Ω, HasCompactSupport (ρ i) := fun i ↦
    (hLc i).of_isClosed_subset (isClosed_tsupport _) ((hρ i).trans interior_subset)
  have hρΩ : ∀ i : Ω, tsupport (ρ i) ⊆ Ω := fun i ↦
    (hρ i).trans (interior_subset.trans fun x hx ↦ (hLs i hx).1)
  have hρs : ∀ i : Ω, tsupport (ρ i) ⊆ (chartAt (𝔼 n) i.1).source := fun i ↦
    (hρ i).trans (interior_subset.trans fun x hx ↦ (hLs i hx).2)
  have hfin : {i : Ω | (Function.support (ρ i) ∩ K').Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_inter_compact hK'c
  set I := hfin.toFinset with hI
  have hsum : ∀ x ∈ K', ∑ i ∈ I, ρ i x = 1 := by
    intro x hx
    rw [← ρ.sum_eq_one hx]
    refine (finsum_eq_sum_of_support_subset (fun i ↦ ρ i x) ?_).symm
    intro i hi
    simp only [hI, Finite.coe_toFinset, Set.mem_ofPred_eq]
    exact ⟨x, hi, hx⟩
  have hsumfun : ∀ x ∈ interior K', (∑ i ∈ I, (ρ i : M → ℝ)) =ᶠ[𝓝 x] fun _ ↦ 1 := fun x hx ↦ by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    rw [Finset.sum_apply]; exact hsum y (interior_subset hy)
  have hgradsum : ∀ x ∈ K, ∑ i ∈ I, rgrad (E := 𝔼 n) (ρ i) x = 0 := by
    intro x hx
    have h1 := (rgrad_finset_sum (n := n) I (f := fun i ↦ (ρ i : M → ℝ)) (y := x)
      fun i _ ↦ ((ρ i).contMDiff x).mdifferentiableAt (by simp)).1
    rw [← h1, rgrad_congr_of_eventuallyEq (hsumfun x (hKK' hx)), rgrad_const]
  have hpiece : ∀ δ : ℝ, 0 < δ → ∀ i : Ω, ∃ w : M → ℝ, CMDiff ∞ w ∧
      ∫⁻ x, ‖w x - ρ i x * u x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal δ ∧
      ∫⁻ x, ‖rgrad (E := 𝔼 n) w x - (ρ i x • V x + u x • rgrad (E := 𝔼 n) (ρ i) x)‖ₑ ^ 2 ∂μ ≤
        ENNReal.ofReal δ ∧
      AEMeasurable (fun x ↦ ‖w x - ρ i x * u x‖ₑ ^ 2) μ ∧
      AEMeasurable (fun x ↦
        ‖rgrad (E := 𝔼 n) w x - (ρ i x • V x + u x • rgrad (E := 𝔼 n) (ρ i) x)‖ₑ ^ 2) μ := by
    intro δ hδ i
    obtain ⟨hf, hW, hW2⟩ := memW12_smooth_mul hμ hΩ hu hV hV2 (ρ i).contMDiff (hρc i) (hρΩ i)
    obtain ⟨w, hws, -, -, h1, h2, h3, h4⟩ := exists_smooth_approx_of_chart (x₀ := i.1) hμ hΩ hf hW
      hW2 (hρc i) (hρΩ i) (hρs i)
      (fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz])
      (fun z hz ↦ by
        simp [image_eq_zero_of_notMem_tsupport hz, PDE.rgrad_eq_zero_of_notMem_tsupport hz]) hδ
    exact ⟨w, hws, h1, h2, h3, h4⟩
  set N := I.card with hN
  have hNδ : ∀ δ : ℝ, δ = ε / ((N : ℝ) * N + 1) →
      (N : ℝ≥0∞) * (N * ENNReal.ofReal δ) ≤ ENNReal.ofReal ε := by
    intro δ hδ
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (N : ℝ) * ((N : ℝ) * δ) = (N * N) / (N * N + 1) * ε := by
      rw [hδ]; field_simp
    rw [this]
    exact mul_le_of_le_one_left hε.le (by rw [div_le_one (by positivity)]; linarith)
  have hδ : 0 < ε / ((N : ℝ) * N + 1) := by positivity
  choose w hws h1 h2 hm1 hm2 using hpiece _ hδ
  have hKK'' : K ⊆ K' := fun x hx ↦ interior_subset (hKK' hx)
  refine ⟨∑ i ∈ I, w i, cmdiff_finset_sum I fun i _ ↦ hws i, ?_, ?_⟩
  · calc ∫⁻ x in K, ‖(∑ i ∈ I, w i) x - u x‖ₑ ^ 2 ∂μ
        = ∫⁻ x in K, ‖∑ i ∈ I, (w i x - ρ i x * u x)‖ₑ ^ 2 ∂μ := by
          refine setLIntegral_congr_fun hK.measurableSet fun x hx ↦ ?_
          have : (∑ i ∈ I, w i) x - u x = ∑ i ∈ I, (w i x - ρ i x * u x) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum x (hKK'' hx), one_mul,
              Finset.sum_apply]
          rw [this]
      _ ≤ ∫⁻ x, ‖∑ i ∈ I, (w i x - ρ i x * u x)‖ₑ ^ 2 ∂μ := setLIntegral_le_lintegral _ _
      _ ≤ N * ∑ i ∈ I, ∫⁻ x, ‖w i x - ρ i x * u x‖ₑ ^ 2 ∂μ :=
          lintegral_enorm_sq_sum_le I (fun i x ↦ w i x - ρ i x * u x) (fun i _ ↦ hm1 i)
      _ ≤ N * ∑ i ∈ I, ENNReal.ofReal (ε / ((N : ℝ) * N + 1)) := by
          gcongr with i hi; exact h1 i
      _ = N * (N * ENNReal.ofReal (ε / ((N : ℝ) * N + 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal ε := hNδ _ rfl
  · calc ∫⁻ x in K, ‖rgrad (E := 𝔼 n) (∑ i ∈ I, w i) x - V x‖ₑ ^ 2 ∂μ
        = ∫⁻ x in K, ‖∑ i ∈ I, (rgrad (E := 𝔼 n) (w i) x -
            (ρ i x • V x + u x • rgrad (E := 𝔼 n) (ρ i) x))‖ₑ ^ 2 ∂μ := by
          refine setLIntegral_congr_fun hK.measurableSet fun x hx ↦ ?_
          have : rgrad (E := 𝔼 n) (∑ i ∈ I, w i) x - V x = ∑ i ∈ I, (rgrad (E := 𝔼 n) (w i) x -
              (ρ i x • V x + u x • rgrad (E := 𝔼 n) (ρ i) x)) := by
            rw [(rgrad_finset_sum (n := n) I (f := w) (y := x)
              fun i _ ↦ ((hws i) x).mdifferentiableAt (by simp)).1, Finset.sum_sub_distrib,
              Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.smul_sum, hsum x (hKK'' hx),
              hgradsum x hx, one_smul, smul_zero, add_zero]
          rw [this]
      _ ≤ ∫⁻ x, ‖∑ i ∈ I, (rgrad (E := 𝔼 n) (w i) x -
            (ρ i x • V x + u x • rgrad (E := 𝔼 n) (ρ i) x))‖ₑ ^ 2 ∂μ :=
          setLIntegral_le_lintegral _ _
      _ ≤ N * ∑ i ∈ I, ∫⁻ x, ‖rgrad (E := 𝔼 n) (w i) x -
            (ρ i x • V x + u x • rgrad (E := 𝔼 n) (ρ i) x)‖ₑ ^ 2 ∂μ :=
          lintegral_enorm_sq_sum_le I (fun i x ↦ rgrad (E := 𝔼 n) (w i) x -
            (ρ i x • V x + u x • rgrad (E := 𝔼 n) (ρ i) x)) (fun i _ ↦ hm2 i)
      _ ≤ N * ∑ i ∈ I, ENNReal.ofReal (ε / ((N : ℝ) * N + 1)) := by
          gcongr with i hi; exact h2 i
      _ = N * (N * ENNReal.ofReal (ε / ((N : ℝ) * N + 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal ε := hNδ _ rfl

/-- A compact exhaustion of an open set. -/
theorem exists_compact_exhaustion_open [SigmaCompactSpace M] [LocallyCompactSpace M]
    (hΩ : IsOpen Ω) :
    ∃ K : ℕ → Set M, (∀ m, IsCompact (K m)) ∧ (∀ m, K m ⊆ Ω) ∧ Monotone K ∧
      ∀ C : Set M, IsCompact C → C ⊆ Ω → ∃ m, C ⊆ K m := by
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  have : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  let E : CompactExhaustion Ω := default
  refine ⟨fun m ↦ Subtype.val '' E m, fun m ↦ (E.isCompact m).image continuous_subtype_val,
    fun m ↦ Subtype.coe_image_subset _ _, fun a b hab ↦ image_mono (E.subset hab),
    fun C hC hCΩ ↦ ?_⟩
  have hC' : IsCompact ((Subtype.val : Ω → M) ⁻¹' C) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.2 hCΩ]
    exact hC
  obtain ⟨m, hm⟩ := E.exists_superset_of_isCompact hC'
  exact ⟨m, fun x hx ↦ ⟨⟨x, hCΩ hx⟩, hm hx, rfl⟩⟩

/-- **Local Meyers-Serrin** (`W^{1,2}(Ω) ⊆ H^{1,2}_loc(Ω)`): if `u ∈ L²(Ω)` has the weak gradient
`V` on the open set `Ω` with `‖V‖² ∈ L¹(Ω)`, then `u ∈ H^{1,2}_loc(Ω)` with gradient `V`. -/
theorem isH12LocLimit_of_hasWeakGradOn [SigmaCompactSpace M] (hμ : IsRiemannianVolume n M μ)
    (hΩ : IsOpen Ω) (hu : MemLp u 2 (μ.restrict Ω)) (hV : RicciGeometry.HasWeakGradOn μ Ω u V)
    (hV2 : Integrable (fun x ↦ ‖V x‖ ^ 2) (μ.restrict Ω)) : IsH12LocLimit μ Ω u V := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  obtain ⟨Km, hKc, hKΩ, hmono, hexh⟩ := exists_compact_exhaustion_open (M := M) hΩ
  choose w hw hI1 hI2 using fun m : ℕ ↦
    exists_smooth_approx_compact hμ hΩ hu hV hV2 (hKc m) (hKΩ m)
      (ε := 1 / ((m : ℝ) + 1)) (by positivity)
  have hlim : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨w, hw, fun K hK hKΩ' ↦ ?_⟩
  obtain ⟨m0, hm0⟩ := hexh K hK hKΩ'
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ((eventually_ge_atTop m0).mono fun m hm ↦ ?_),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ((eventually_ge_atTop m0).mono fun m hm ↦ ?_)⟩
  · exact (lintegral_mono_set (hm0.trans (hmono hm))).trans (hI1 m)
  · exact (lintegral_mono_set (hm0.trans (hmono hm))).trans (hI2 m)

/-- The pairings of a weak gradient with test fields are a.e.-strongly measurable on `Ω`
(the side condition `hVm` of `le_moser_H12`). -/
theorem aestronglyMeasurable_inner_of_hasWeakGradOn (hV : RicciGeometry.HasWeakGradOn μ Ω u V)
    {X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} (hX : IsTestFieldOn Ω X) :
    AEStronglyMeasurable (fun x ↦ ⟪V x, X x⟫) (μ.restrict Ω) :=
  (hV X hX).1.aestronglyMeasurable.restrict

/-- `‖V‖` is a.e.-measurable on `Ω` when `‖V‖² ∈ L¹(Ω)` (the side condition `hVn` of
`le_moser_H12`). -/
theorem aemeasurable_enorm_of_integrable_sq
    (hV2 : Integrable (fun x ↦ ‖V x‖ ^ 2) (μ.restrict Ω)) :
    AEMeasurable (fun x ↦ ‖V x‖ₑ) (μ.restrict Ω) := by
  have h : AEMeasurable (fun x ↦ ‖V x‖) (μ.restrict Ω) :=
    hV2.1.aemeasurable.sqrt.congr
      (Eventually.of_forall fun x ↦ Real.sqrt_sq (norm_nonneg _))
  exact h.ennreal_ofReal.congr (Eventually.of_forall fun x ↦ ofReal_norm _)

/-- **`W^{1,2}(Ω) ⊆ H^{1,2}_loc(Ω)` for `MemW12On`** (LMS): the weak gradient `V` of `u ∈ W^{1,2}(Ω)`
is the `H^{1,2}_loc`-gradient of `u`, and satisfies the measurability side conditions of
`le_moser_H12`. -/
theorem isH12LocLimit_of_memW12On [SigmaCompactSpace M] (hμ : IsRiemannianVolume n M μ)
    (hΩ : IsOpen Ω) (h : MemW12On (n := n) μ Ω u) :
    ∃ V : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x, RicciGeometry.HasWeakGradOn μ Ω u V ∧
      Integrable (fun x ↦ ‖V x‖ ^ 2) (μ.restrict Ω) ∧ IsH12LocLimit μ Ω u V ∧
      (∀ X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x, IsTestFieldOn Ω X →
        AEStronglyMeasurable (fun x ↦ ⟪V x, X x⟫) (μ.restrict Ω)) ∧
      AEMeasurable (fun x ↦ ‖V x‖ₑ) (μ.restrict Ω) := by
  obtain ⟨hu, V, hV, hV2⟩ := h
  exact ⟨V, hV, hV2, isH12LocLimit_of_hasWeakGradOn hμ hΩ hu hV hV2,
    fun X hX ↦ aestronglyMeasurable_inner_of_hasWeakGradOn hV hX,
    aemeasurable_enorm_of_integrable_sq hV2⟩

end Glue

end RicciGeometry
