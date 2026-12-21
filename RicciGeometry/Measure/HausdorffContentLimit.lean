module

public import RicciGeometry.Measure.HausdorffContent

/-!
# Upper semicontinuity of Hausdorff content under Kuratowski limits

Abstract setting. `Z` is a metric space and `S : ℕ → Set Z` a sequence of sets contained in a
compact set `L` (in a blow-up realization: `S j = Ψ_j '' K_j`, inside a closed ball of the proper
common space `Z`). `limsetOf S` is the set of subsequential limit points of points `w_k ∈ S (ψ k)`.

* `isCompact_limsetOf`: `limsetOf S` is compact.
* `eventually_subset_of_isOpen`, `eventually_subset_cthickening`, `exists_seq_subset_cthickening`:
  eventually `S j ⊆ cthickening ε_j (limsetOf S)` with `ε_j → 0`.
* `limsetOf_subset_image_closedBall`: if `S j ⊆ cthickening ε (Ψ '' closedBall o (R + ε))`
  eventually for each `ε`, then `limsetOf S ⊆ Ψ '' closedBall o R`.
* `eventually_hausdorffContent_le`, `limsup_hausdorffContent_le`:
  `limsup H^s_∞ (S j) ≤ H^s_∞ (limsetOf S)` (`0 ≤ s`).
* `hausdorffMeasure_limsetOf_ne_zero`: if `H^s_∞ (S j) ≥ c > 0` infinitely often, `μH[s] (limsetOf S) ≠ 0`.
* `hausdorffMeasure_preimage_ne_zero_of_isometry`: pull back along an isometric embedding.

Only monotonicity of content is used (no `content A = content (closure A)`).
-/

@[expose] public section

open MeasureTheory Measure Set Filter Metric OuterMeasure
open scoped ENNReal NNReal Topology

namespace RicciGeometry

section Limset

variable {Z : Type*} [MetricSpace Z]

/-- The set of subsequential limit points of points of `S (ψ k)`, `ψ` strictly monotone. -/
def limsetOf (S : ℕ → Set Z) : Set Z :=
  {z | ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ w : ℕ → Z, (∀ k, w k ∈ S (ψ k)) ∧ Tendsto w atTop (𝓝 z)}

theorem mem_limsetOf_iff {S : ℕ → Set Z} {z : Z} :
    z ∈ limsetOf S ↔ ∀ N : ℕ, z ∈ closure (⋃ j ≥ N, S j) := by
  constructor
  · rintro ⟨ψ, hψ, w, hw, ht⟩ N
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    exact mem_iUnion₂.2 ⟨ψ k, hk.trans (hψ.id_le k), hw k⟩
  · intro h
    have hf : ∀ n : ℕ, ∃ᶠ k in atTop, ∃ w ∈ S k, dist w z < 1 / ((n : ℝ) + 1) := by
      intro n
      rw [frequently_atTop]
      intro a
      obtain ⟨b, hb, hd⟩ := Metric.mem_closure_iff.1 (h a) (1 / ((n : ℝ) + 1)) (by positivity)
      obtain ⟨j, hj, hbj⟩ := mem_iUnion₂.1 hb
      exact ⟨j, hj, b, hbj, by rwa [dist_comm]⟩
    obtain ⟨φ, hφ, hP⟩ := extraction_forall_of_frequently hf
    choose w hw hd using hP
    refine ⟨φ, hφ, w, hw, ?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat

theorem isClosed_limsetOf (S : ℕ → Set Z) : IsClosed (limsetOf S) := by
  have : limsetOf S = ⋂ N : ℕ, closure (⋃ j ≥ N, S j) := by
    ext z; simp [mem_limsetOf_iff]
  rw [this]
  exact isClosed_iInter fun _ ↦ isClosed_closure

theorem limsetOf_subset_of_forall_subset {S : ℕ → Set Z} {L : Set Z} (hL : IsClosed L)
    (hS : ∀ j, S j ⊆ L) : limsetOf S ⊆ L := by
  rintro z ⟨ψ, hψ, w, hw, ht⟩
  exact hL.mem_of_tendsto ht (Eventually.of_forall fun k ↦ hS _ (hw k))

theorem isCompact_limsetOf {S : ℕ → Set Z} {L : Set Z} (hL : IsCompact L) (hS : ∀ j, S j ⊆ L) :
    IsCompact (limsetOf S) :=
  hL.of_isClosed_subset (isClosed_limsetOf S)
    (limsetOf_subset_of_forall_subset hL.isClosed hS)

/-- Compactness: sets in a compact region are eventually inside any open neighbourhood of the
limit set. -/
theorem eventually_subset_of_isOpen {S : ℕ → Set Z} {L : Set Z} (hL : IsCompact L)
    (hS : ∀ j, S j ⊆ L) {V : Set Z} (hV : IsOpen V) (hK : limsetOf S ⊆ V) :
    ∀ᶠ j in atTop, S j ⊆ V := by
  by_contra h
  rw [Filter.not_eventually] at h
  obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop h
  have hP' : ∀ n, ∃ w ∈ S (φ n), w ∉ V := fun n ↦ not_subset.1 (hP n)
  choose w hw1 hw2 using hP'
  obtain ⟨a, -, θ, hθ, ht⟩ := hL.tendsto_subseq (fun n ↦ hS _ (hw1 n))
  have ha : a ∈ limsetOf S :=
    ⟨φ ∘ θ, hφ.comp hθ, w ∘ θ, fun k ↦ hw1 _, ht⟩
  exact hV.isClosed_compl.mem_of_tendsto ht (Eventually.of_forall fun k ↦ hw2 _) (hK ha)

theorem eventually_subset_cthickening {S : ℕ → Set Z} {L : Set Z} (hL : IsCompact L)
    (hS : ∀ j, S j ⊆ L) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, S j ⊆ cthickening ε (limsetOf S) :=
  (eventually_subset_of_isOpen hL hS isOpen_thickening
    (self_subset_thickening hε _)).mono fun _ h ↦ h.trans (thickening_subset_cthickening _ _)

theorem exists_seq_subset_cthickening {S : ℕ → Set Z} {L : Set Z} (hL : IsCompact L)
    (hS : ∀ j, S j ⊆ L) :
    ∃ ε : ℕ → ℝ, (∀ j, 0 < ε j) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, S j ⊆ cthickening (ε j) (limsetOf S) := by
  classical
  have hP : ∀ m : ℕ, ∀ᶠ i in atTop, S i ⊆ cthickening (1 / ((m : ℝ) + 1)) (limsetOf S) :=
    fun m ↦ eventually_subset_cthickening hL hS (by positivity)
  have hQ : ∀ m, ∃ N, ∀ i ≥ N, ∀ k : ℕ, k ≤ m → S i ⊆ cthickening (1 / ((k : ℝ) + 1)) (limsetOf S) :=
    fun m ↦ eventually_atTop.1 ((eventually_all_finite (Set.finite_Iic m)).2 fun k _ ↦ hP k)
  choose N hN using hQ
  let m : ℕ → ℕ := fun i ↦ Nat.findGreatest
    (fun m ↦ ∀ k : ℕ, k ≤ m → S i ⊆ cthickening (1 / ((k : ℝ) + 1)) (limsetOf S)) i
  have hm : Tendsto m atTop atTop := by
    refine tendsto_atTop_atTop.2 fun M ↦ ⟨max M (N M), fun i hi ↦ ?_⟩
    exact Nat.le_findGreatest (le_of_max_le_left hi) (hN M i (le_of_max_le_right hi))
  refine ⟨fun i ↦ 1 / ((m i : ℝ) + 1), fun i ↦ by positivity, ?_, ?_⟩
  · exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hm
  · refine eventually_atTop.2 ⟨N 0, fun i hi ↦ ?_⟩
    exact Nat.findGreatest_spec (P := fun m ↦ ∀ k : ℕ, k ≤ m →
      S i ⊆ cthickening (1 / ((k : ℝ) + 1)) (limsetOf S)) (Nat.zero_le i) (hN 0 i hi) _ le_rfl

/-- If the sets are eventually in the `ε`-thickening of `T`, so is their limit set. -/
theorem limsetOf_subset_cthickening {S : ℕ → Set Z} {T : Set Z} {ε : ℝ}
    (h : ∀ᶠ j in atTop, S j ⊆ cthickening ε T) : limsetOf S ⊆ cthickening ε T := by
  rintro z ⟨ψ, hψ, w, hw, ht⟩
  refine (isClosed_cthickening (E := T)).mem_of_tendsto ht ?_
  filter_upwards [hψ.tendsto_atTop.eventually h] with k hk
  exact hk (hw k)

theorem limsetOf_subset_of_forall_cthickening {S : ℕ → Set Z} {T : Set Z} (hT : IsClosed T)
    (h : ∀ ε > 0, ∀ᶠ j in atTop, S j ⊆ cthickening ε T) : limsetOf S ⊆ T := by
  intro z hz
  rw [← hT.closure_eq, closure_eq_iInter_cthickening]
  simp only [mem_iInter]
  exact fun ε hε ↦ limsetOf_subset_cthickening (h ε hε) hz

/-- **Gluing with a realization.** If, eventually, `S j ⊆ cthickening ε (Ψ '' closedBall o (R + ε))`
for each `ε > 0` (clause 2 of Definition 9.6 plus `S j ⊆ Ψ_j '' closedBall a_j R`), the limit set lies
in `Ψ '' closedBall o R`. -/
theorem limsetOf_subset_image_closedBall {C : Type*} [MetricSpace C] [ProperSpace C]
    {S : ℕ → Set Z} {Ψ : C → Z} (hΨ : Isometry Ψ) (o : C) (R : ℝ)
    (h : ∀ ε > 0, ∀ᶠ j in atTop, S j ⊆ cthickening ε (Ψ '' closedBall o (R + ε))) :
    limsetOf S ⊆ Ψ '' closedBall o R := by
  intro z hz
  have hc : ∀ n : ℕ, ∃ y ∈ closedBall o (R + 1 / ((n : ℝ) + 1)), dist z (Ψ y) ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hz' := limsetOf_subset_cthickening (h _ hn) hz
    have hcomp : IsCompact (Ψ '' closedBall o (R + 1 / ((n : ℝ) + 1))) :=
      (isCompact_closedBall _ _).image hΨ.continuous
    rw [hcomp.cthickening_eq_biUnion_closedBall hn.le] at hz'
    obtain ⟨_, ⟨y, hy, rfl⟩, hyd⟩ := mem_iUnion₂.1 hz'
    exact ⟨y, hy, by simpa [dist_comm] using hyd⟩
  choose y hy hd using hc
  have hyc : ∀ n, y n ∈ closedBall o (R + 1) := fun n ↦ by
    refine closedBall_subset_closedBall ?_ (hy n)
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith
  obtain ⟨a, -, θ, hθ, ht⟩ := (isCompact_closedBall o (R + 1)).tendsto_subseq hyc
  have hzt : Tendsto (fun k ↦ Ψ (y (θ k))) atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hθ.tendsto_atTop)
    simpa [dist_comm] using hd (θ k)
  have hΨt : Tendsto (fun k ↦ Ψ (y (θ k))) atTop (𝓝 (Ψ a)) :=
    (hΨ.continuous.tendsto a).comp ht
  have hza : Ψ a = z := tendsto_nhds_unique hΨt hzt
  refine ⟨a, ?_, hza⟩
  have hlim : Tendsto (fun k ↦ dist o (y (θ k))) atTop (𝓝 (dist o a)) :=
    tendsto_const_nhds.dist ht
  have hb : ∀ k, dist o (y (θ k)) ≤ R + 1 / ((θ k : ℝ) + 1) := fun k ↦ mem_closedBall'.1 (hy (θ k)) |> fun h ↦ by
    simpa [dist_comm] using h
  have hlim2 : Tendsto (fun k ↦ R + 1 / ((θ k : ℝ) + 1)) atTop (𝓝 (R + 0)) :=
    tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp hθ.tendsto_atTop)
  rw [mem_closedBall, dist_comm]
  simpa using le_of_tendsto_of_tendsto hlim hlim2 (Eventually.of_forall hb)

end Limset

section Content

variable {Z : Type*} [MetricSpace Z]

/-- A cover of cost `< c` in the `⨆ Nonempty` normalization. -/
theorem exists_cover_of_hausdorffContent_lt {s : ℝ} (A : Set Z) {c : ℝ≥0∞}
    (h : hausdorffContent Z s A < c) :
    ∃ t : ℕ → Set Z, A ⊆ ⋃ n, t n ∧ ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s < c := by
  unfold hausdorffContent at h
  simp only [OuterMeasure.mkMetric'.pre, OuterMeasure.boundedBy_apply, extend] at h
  simp only [iInf_lt_iff] at h
  obtain ⟨t, ht, hlt⟩ := h
  refine ⟨t, ht, lt_of_eq_of_lt (tsum_congr fun n ↦ ?_) hlt⟩
  simp

theorem exists_thickening_rpow_le {s : ℝ} (hs : 0 ≤ s) (E : Set Z) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ δ : ℝ≥0, 0 < δ ∧
      Metric.ediam (thickening (δ : ℝ) E) ^ s ≤ Metric.ediam E ^ s + η := by
  by_cases htop : Metric.ediam E ^ s = ⊤
  · exact ⟨1, one_pos, by simp [htop]⟩
  have hc : Tendsto (fun δ : ℝ≥0 ↦ (Metric.ediam E + 2 * (δ : ℝ≥0∞)) ^ s) (𝓝 0)
      (𝓝 (Metric.ediam E ^ s)) := by
    have h1 : Continuous fun δ : ℝ≥0 ↦ (Metric.ediam E + 2 * (δ : ℝ≥0∞)) ^ s :=
      ENNReal.continuous_rpow_const.comp
        (continuous_const.add ((ENNReal.continuous_const_mul (by simp : (2 : ℝ≥0∞) ≠ ⊤)).comp ENNReal.continuous_coe))
    simpa using h1.tendsto 0
  have hlt : Metric.ediam E ^ s < Metric.ediam E ^ s + η := ENNReal.lt_add_right htop hη
  have hev := hc.eventually (gt_mem_nhds hlt)
  have hpos : ∀ᶠ δ : ℝ≥0 in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, h1, h2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and hpos).exists
  refine ⟨δ, h2, ?_⟩
  exact ((ENNReal.rpow_le_rpow (ediam_thickening_le δ) hs).trans h1.le)

/-- **Upper semicontinuity of the content.** -/
theorem eventually_hausdorffContent_le {s : ℝ} (hs : 0 ≤ s) {S : ℕ → Set Z} {L : Set Z}
    (hL : IsCompact L) (hS : ∀ j, S j ⊆ L) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∀ᶠ j in atTop, hausdorffContent Z s (S j) ≤ hausdorffContent Z s (limsetOf S) + η := by
  by_cases htop : hausdorffContent Z s (limsetOf S) = ⊤
  · exact Eventually.of_forall fun j ↦ by simp [htop]
  have hη2 : η / 2 ≠ 0 := (ENNReal.half_pos hη).ne'
  obtain ⟨t, ht, hcost⟩ := exists_cover_of_hausdorffContent_lt (s := s) (limsetOf S)
    (ENNReal.lt_add_right htop hη2)
  obtain ⟨e, hepos, hesum⟩ := ENNReal.exists_pos_sum_of_countable' hη2 ℕ
  have hδ : ∀ n, ∃ δ : ℝ≥0, 0 < δ ∧
      ⨆ _ : (thickening (δ : ℝ) (t n)).Nonempty, Metric.ediam (thickening (δ : ℝ) (t n)) ^ s ≤
        (⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s) + e n := by
    intro n
    by_cases hn : (t n).Nonempty
    · obtain ⟨δ, hδ0, hδ⟩ := exists_thickening_rpow_le hs (t n) (hepos n).ne'
      refine ⟨δ, hδ0, ?_⟩
      have hn' : (thickening (δ : ℝ) (t n)).Nonempty := hn.mono (self_subset_thickening (by exact_mod_cast hδ0) _)
      simpa [hn, hn'] using hδ
    · refine ⟨1, one_pos, ?_⟩
      rw [Set.not_nonempty_iff_eq_empty] at hn
      simp [hn]
  choose δ hδ0 hδle using hδ
  set V : Set Z := ⋃ n, thickening (δ n : ℝ) (t n) with hV
  have hVo : IsOpen V := isOpen_iUnion fun n ↦ isOpen_thickening
  have hKV : limsetOf S ⊆ V := ht.trans (iUnion_mono fun n ↦
    self_subset_thickening (by exact_mod_cast hδ0 n) _)
  filter_upwards [eventually_subset_of_isOpen hL hS hVo hKV] with j hj
  have h1 : hausdorffContent Z s (S j) ≤ ∑' n, ⨆ _ : (thickening (δ n : ℝ) (t n)).Nonempty,
      Metric.ediam (thickening (δ n : ℝ) (t n)) ^ s := by
    refine (hausdorffContent_mono s hj).trans ((measure_iUnion_le _).trans ?_)
    refine tsum_le_tsum fun n ↦ ?_
    by_cases hn : (thickening (δ n : ℝ) (t n)).Nonempty
    · simpa [hn] using hausdorffContent_le_gauge s (thickening (δ n : ℝ) (t n))
    · rw [Set.not_nonempty_iff_eq_empty] at hn
      simp [hn]
  refine h1.trans ((tsum_le_tsum hδle).trans ?_)
  rw [tsum_add]
  calc _ ≤ (hausdorffContent Z s (limsetOf S) + η / 2) + η / 2 :=
        add_le_add hcost.le hesum.le
    _ = _ := by rw [add_assoc, ENNReal.add_halves]

theorem limsup_hausdorffContent_le {s : ℝ} (hs : 0 ≤ s) {S : ℕ → Set Z} {L : Set Z}
    (hL : IsCompact L) (hS : ∀ j, S j ⊆ L) :
    limsup (fun j ↦ hausdorffContent Z s (S j)) atTop ≤ hausdorffContent Z s (limsetOf S) := by
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  exact limsup_le_of_le (by isBoundedDefault)
    (eventually_hausdorffContent_le hs hL hS (η := (η : ℝ≥0∞)) (by exact_mod_cast hη.ne'))

theorem le_hausdorffContent_limsetOf_of_frequently {s : ℝ} (hs : 0 ≤ s) {S : ℕ → Set Z}
    {L : Set Z} (hL : IsCompact L) (hS : ∀ j, S j ⊆ L) {c : ℝ≥0∞}
    (hc : ∃ᶠ j in atTop, c ≤ hausdorffContent Z s (S j)) :
    c ≤ hausdorffContent Z s (limsetOf S) := by
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  obtain ⟨j, hj1, hj2⟩ := (hc.and_eventually
    (eventually_hausdorffContent_le hs hL hS (η := (η : ℝ≥0∞)) (by exact_mod_cast hη.ne'))).exists
  exact hj1.trans hj2

/-- **Positivity of the limit set**. -/
theorem hausdorffMeasure_limsetOf_ne_zero [MeasurableSpace Z] [BorelSpace Z] {s : ℝ} (hs : 0 ≤ s)
    {S : ℕ → Set Z} {L : Set Z} (hL : IsCompact L) (hS : ∀ j, S j ⊆ L) {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hc : ∃ᶠ j in atTop, c ≤ hausdorffContent Z s (S j)) : μH[s] (limsetOf S) ≠ 0 := by
  intro h
  have := (hausdorffContent_eq_zero_iff hs _).2 h
  exact hc0 (le_antisymm ((le_hausdorffContent_limsetOf_of_frequently hs hL hS hc).trans
    this.le) bot_le)

/-- Realization form: `S j = Ψ j '' K j` with `Ψ j` isometric embeddings of metric spaces `A j`;
the hypothesis is on the contents of `K j` computed in `A j`. -/
theorem hausdorffMeasure_limsetOf_image_ne_zero {A : ℕ → Type*} [∀ j, MetricSpace (A j)]
    [MeasurableSpace Z] [BorelSpace Z] {s : ℝ} (hs : 0 ≤ s) {Ψ : ∀ j, A j → Z}
    (hΨ : ∀ j, Isometry (Ψ j)) {K : ∀ j, Set (A j)} {L : Set Z} (hL : IsCompact L)
    (hS : ∀ j, Ψ j '' K j ⊆ L) {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hc : ∃ᶠ j in atTop, c ≤ hausdorffContent (A j) s (K j)) :
    μH[s] (limsetOf fun j ↦ Ψ j '' K j) ≠ 0 :=
  hausdorffMeasure_limsetOf_ne_zero hs hL hS hc0 (hc.mono fun j hj ↦
    by rwa [hausdorffContent_image_isometry hs (hΨ j)])

/-- Pull back along an isometric embedding `Ψ : C → Z` whose range contains `K`. -/
theorem hausdorffMeasure_preimage_ne_zero_of_isometry {C : Type*} [MetricSpace C]
    [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace C] [BorelSpace C] {s : ℝ} (hs : 0 ≤ s)
    {Ψ : C → Z} (hΨ : Isometry Ψ) {K : Set Z} (hK : K ⊆ range Ψ) (h : μH[s] K ≠ 0) :
    μH[s] (Ψ ⁻¹' K) ≠ 0 := by
  rwa [← hΨ.hausdorffMeasure_image (Or.inl hs), image_preimage_eq_of_subset hK]

/-- Glue: a compact subset of the range of a proper isometric embedding has compact preimage. -/
theorem isCompact_preimage_of_isometry {C : Type*} [MetricSpace C] [ProperSpace C] {Ψ : C → Z}
    (hΨ : Isometry Ψ) {K : Set Z} (hK : IsCompact K) (hKr : K ⊆ range Ψ) :
    IsCompact (Ψ ⁻¹' K) := by
  rw [hΨ.isEmbedding.isCompact_iff, image_preimage_eq_of_subset hKr]
  exact hK

end Content

end RicciGeometry
