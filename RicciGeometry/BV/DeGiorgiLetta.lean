module

public import RicciGeometry.BV.InnerRegular

/-!
# Property (1) of Definition 6.8: `|Df|` is a Borel measure (De Giorgi–Letta)

* `tvBorel n μ f B := inf { |Df|(A) : B ⊆ A, A open }` for every set `B`;
* `exists_measure_eq_tvBorel` (**Property (1)**): for `f ∈ BV_loc(M)` there is a Borel measure `ν` with
  `ν B = tvBorel n μ f B` for every Borel set `B`;
* `tvMeasure n μ f`: the measure of Property (1) (by choice; `0` if there is none), `tvMeasure_apply`;
* `tvBorel_add_le`: the measure form `|D(f+g)|(B) ≤ |Df|(B) + |Dg|(B)` of Property (3).

Proof: for `f ∈ BV_loc` the set function `K ↦ |Df|(K)` on compacts is a Mathlib `Content`
(`sup_le'` by the joining lemma `tvOpen_union_le`, `sup_disjoint'` by disjoint additivity), its inner
content on open sets is `|Df|` (inner regularity `tvOpen_eq_iSup_relCompact`), and
`Content.measure` is the required Borel measure (`Content.outerMeasure_eq_iInf`).

Reading: `M` connected (the author's convention), `μ` a Riemannian volume (Rademacher).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Topology TopologicalSpace
open scoped Manifold ContDiff ENNReal NNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {M : Type u} [EMetricSpace M] [MeasurableSpace M]

variable (n : ℕ) [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- **Property (1)** of Definition 6.8 (p. 33), the outer extension of `|Df|` to arbitrary sets:
`|Df|(B) := inf { |Df|(A) : B ⊆ A, A open }` (every `f` and every set `B`). -/
def tvBorel (μ : Measure M) (f : M → ℝ) (B : Set M) : ℝ≥0∞ :=
  ⨅ (A : Set M) (_ : IsOpen A) (_ : B ⊆ A), tvOpen n μ f A

variable {n}
variable [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [BorelSpace M] [ConnectedSpace M]
  {μ : Measure M} {A B : Set M}

theorem tvBorel_le_tvOpen {f : M → ℝ} (hA : IsOpen A) (hBA : B ⊆ A) :
    tvBorel n μ f B ≤ tvOpen n μ f A :=
  (iInf₂_le (f := fun A (_ : IsOpen A) ↦ ⨅ (_ : B ⊆ A), tvOpen n μ f A) A hA).trans (iInf_le _ hBA)

theorem tvBorel_of_isOpen {f : M → ℝ} (hB : IsOpen B) : tvBorel n μ f B = tvOpen n μ f B :=
  le_antisymm (tvBorel_le_tvOpen hB subset_rfl)
    (le_iInf₂ fun A _ ↦ le_iInf fun hBA ↦ tvOpen_mono_set hBA)

theorem tvOpen_le_tvBorel {f : M → ℝ} (hA : IsOpen A) (hAB : A ⊆ B) :
    tvOpen n μ f A ≤ tvBorel n μ f B :=
  le_iInf₂ fun A' _ ↦ le_iInf fun hBA' ↦ tvOpen_mono_set (hAB.trans hBA')

theorem tvBorel_mono {f : M → ℝ} {B B' : Set M} (h : B ⊆ B') :
    tvBorel n μ f B ≤ tvBorel n μ f B' :=
  le_iInf₂ fun A hA ↦ le_iInf fun hB' ↦ tvBorel_le_tvOpen hA (h.trans hB')

/-- An open set with value close to `|Df|(B)`. -/
theorem exists_isOpen_lt_tvBorel {f : M → ℝ} {ε : ℝ≥0∞} (hB : tvBorel n μ f B ≠ ⊤) (hε : ε ≠ 0) :
    ∃ A : Set M, IsOpen A ∧ B ⊆ A ∧ tvOpen n μ f A < tvBorel n μ f B + ε := by
  have := ENNReal.lt_add_right hB hε
  simp only [tvBorel, iInf_lt_iff] at this
  obtain ⟨A, hA, hBA, h⟩ := this
  exact ⟨A, hA, hBA, h⟩

/-- Subadditivity of `tvBorel` for compact sets (needs the joining lemma). -/
theorem tvBorel_union_le (hμ : IsRiemannianVolume n M μ) {f : M → ℝ} (hf : LocallyIntegrable f μ)
    {K₁ K₂ : Set M} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) :
    tvBorel n μ f (K₁ ∪ K₂) ≤ tvBorel n μ f K₁ + tvBorel n μ f K₂ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have key : ∀ A₁ A₂ : Set M, IsOpen A₁ → K₁ ⊆ A₁ → IsOpen A₂ → K₂ ⊆ A₂ →
      tvBorel n μ f (K₁ ∪ K₂) ≤ tvOpen n μ f A₁ + tvOpen n μ f A₂ := by
    intro A₁ A₂ hA₁ hK₁A hA₂ hK₂A
    obtain ⟨V₁, hV₁, hKV₁, hV₁A, hV₁c⟩ := exists_open_between_and_isCompact_closure hK₁ hA₁ hK₁A
    obtain ⟨V₂, hV₂, hKV₂, hV₂A, hV₂c⟩ := exists_open_between_and_isCompact_closure hK₂ hA₂ hK₂A
    refine (tvBorel_le_tvOpen (hV₁.union hV₂) (union_subset_union hKV₁ hKV₂)).trans ?_
    exact tvOpen_union_le hμ hA₁ hA₂ hV₁ hV₂ hV₁c hV₁A hV₂c hV₂A hf
  by_cases h1 : tvBorel n μ f K₁ = ⊤
  · rw [h1]; simp
  by_cases h2 : tvBorel n μ f K₂ = ⊤
  · rw [h2]; simp
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε2 : ((ε : ℝ≥0∞) / 2) ≠ 0 := (ENNReal.div_pos (by simpa using hε.ne') (by norm_num)).ne'
  obtain ⟨A₁, hA₁, hK₁A, hlt₁⟩ := exists_isOpen_lt_tvBorel (μ := μ) (f := f) h1 hε2
  obtain ⟨A₂, hA₂, hK₂A, hlt₂⟩ := exists_isOpen_lt_tvBorel (μ := μ) (f := f) h2 hε2
  calc _ ≤ tvOpen n μ f A₁ + tvOpen n μ f A₂ := key A₁ A₂ hA₁ hK₁A hA₂ hK₂A
    _ ≤ (tvBorel n μ f K₁ + (ε : ℝ≥0∞) / 2) + (tvBorel n μ f K₂ + (ε : ℝ≥0∞) / 2) :=
        add_le_add hlt₁.le hlt₂.le
    _ = tvBorel n μ f K₁ + tvBorel n μ f K₂ + ε := by
        calc _ = tvBorel n μ f K₁ + tvBorel n μ f K₂ + ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by ring
          _ = _ := by rw [ENNReal.add_halves]

/-- Additivity of `tvBorel` on disjoint compact sets. -/
theorem tvBorel_union_of_disjoint {f : M → ℝ} {K₁ K₂ : Set M} (hK₁ : IsCompact K₁)
    (hK₂ : IsCompact K₂) (hd : Disjoint K₁ K₂) (hμ : IsRiemannianVolume n M μ)
    (hf : LocallyIntegrable f μ) :
    tvBorel n μ f (K₁ ∪ K₂) = tvBorel n μ f K₁ + tvBorel n μ f K₂ := by
  refine le_antisymm (tvBorel_union_le hμ hf hK₁ hK₂) (le_iInf₂ fun A hA ↦ le_iInf fun hKA ↦ ?_)
  obtain ⟨W₁, W₂, hW₁, hW₂, hK₁W, hK₂W, hW⟩ := SeparatedNhds.of_isCompact_isCompact hK₁ hK₂ hd
  have h1 : tvBorel n μ f K₁ ≤ tvOpen n μ f (A ∩ W₁) :=
    tvBorel_le_tvOpen (hA.inter hW₁) (subset_inter (subset_union_left.trans hKA) hK₁W)
  have h2 : tvBorel n μ f K₂ ≤ tvOpen n μ f (A ∩ W₂) :=
    tvBorel_le_tvOpen (hA.inter hW₂) (subset_inter (subset_union_right.trans hKA) hK₂W)
  calc tvBorel n μ f K₁ + tvBorel n μ f K₂ ≤ tvOpen n μ f (A ∩ W₁) + tvOpen n μ f (A ∩ W₂) :=
        add_le_add h1 h2
    _ = tvOpen n μ f ((A ∩ W₁) ∪ (A ∩ W₂)) :=
        (tvOpen_union_of_disjoint (hA.inter hW₁) (hA.inter hW₂)
          (hW.mono inter_subset_right inter_subset_right)).symm
    _ ≤ tvOpen n μ f A := tvOpen_mono_set (union_subset inter_subset_left inter_subset_left)

/-- A compact set has finite `tvBorel` for `f ∈ BV_loc`. -/
theorem tvBorel_lt_top_of_isCompact {f : M → ℝ} (hf : BVLoc n μ f) {K : Set M} (hK : IsCompact K) :
    tvBorel n μ f K < ⊤ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  obtain ⟨V, hV, hKV, -, hVc⟩ := exists_open_between_and_isCompact_closure hK isOpen_univ (subset_univ _)
  exact (tvBorel_le_tvOpen hV hKV).trans_lt (hf.2 V hV hVc)

/-- The content `K ↦ |Df|(K)` on compact sets, for `f ∈ BV_loc(M)`. -/
def tvContent (hμ : IsRiemannianVolume n M μ) {f : M → ℝ} (hf : BVLoc n μ f) : Content M where
  toFun K := (tvBorel n μ f K).toNNReal
  mono' K₁ K₂ h := ENNReal.toNNReal_mono (tvBorel_lt_top_of_isCompact hf K₂.isCompact).ne
    (tvBorel_mono h)
  sup_disjoint' K₁ K₂ hd _ _ := by
    have := tvBorel_union_of_disjoint K₁.isCompact K₂.isCompact hd hμ hf.1
    simp only [Compacts.coe_sup]
    rw [this, ENNReal.toNNReal_add (tvBorel_lt_top_of_isCompact hf K₁.isCompact).ne
      (tvBorel_lt_top_of_isCompact hf K₂.isCompact).ne]
  sup_le' K₁ K₂ := by
    have h1 := (tvBorel_lt_top_of_isCompact hf K₁.isCompact).ne
    have h2 := (tvBorel_lt_top_of_isCompact hf K₂.isCompact).ne
    simp only [Compacts.coe_sup]
    rw [← ENNReal.toNNReal_add h1 h2]
    exact ENNReal.toNNReal_mono (ENNReal.add_ne_top.2 ⟨h1, h2⟩)
      (tvBorel_union_le hμ hf.1 K₁.isCompact K₂.isCompact)

theorem tvContent_apply (hμ : IsRiemannianVolume n M μ) {f : M → ℝ} (hf : BVLoc n μ f)
    (K : Compacts M) : (tvContent hμ hf) K = tvBorel n μ f K := by
  show ((tvBorel n μ f K).toNNReal : ℝ≥0∞) = _
  exact ENNReal.coe_toNNReal (tvBorel_lt_top_of_isCompact hf K.isCompact).ne

theorem innerContent_tvContent (hμ : IsRiemannianVolume n M μ) {f : M → ℝ} (hf : BVLoc n μ f)
    (U : Opens M) : (tvContent hμ hf).innerContent U = tvOpen n μ f U := by
  refine le_antisymm (iSup₂_le fun K hK ↦ ?_) ?_
  · rw [tvContent_apply]
    exact tvBorel_le_tvOpen U.isOpen hK
  · rw [tvOpen_eq_iSup_relCompact hμ hf.1 U.isOpen]
    refine iSup₂_le fun A' hA' ↦ iSup₂_le fun hc hA'U ↦ ?_
    refine le_trans ?_ ((tvContent hμ hf).le_innerContent ⟨closure A', hc⟩ U hA'U)
    rw [tvContent_apply]
    exact tvOpen_le_tvBorel hA' subset_closure

/-- **Property (1)** (De Giorgi–Letta): for `f ∈ BV_loc(M)`, `|Df|(B) := inf { |Df|(A) : B ⊆ A, A open }`
defines a Borel measure: there is a measure `ν` with `ν B = tvBorel n μ f B` for every Borel set `B`. -/
theorem exists_measure_eq_tvBorel (hμ : IsRiemannianVolume n M μ) {f : M → ℝ} (hf : BVLoc n μ f) :
    ∃ ν : Measure M, ∀ B : Set M, MeasurableSet B → ν B = tvBorel n μ f B := by
  refine ⟨(tvContent hμ hf).measure, fun B hB ↦ ?_⟩
  rw [Content.measure_apply _ hB, Content.outerMeasure_eq_iInf]
  refine iInf_congr fun U ↦ iInf_congr fun hU ↦ iInf_congr fun hBU ↦ ?_
  exact innerContent_tvContent hμ hf ⟨U, hU⟩

variable (n) in
open Classical in
/-- The measure `|Df|` of Property (1) (chosen; `0` when there is no such measure). -/
def tvMeasure (μ : Measure M) (f : M → ℝ) : Measure M :=
  if h : ∃ ν : Measure M, ∀ B : Set M, MeasurableSet B → ν B = tvBorel n μ f B then h.choose else 0

theorem tvMeasure_apply (hμ : IsRiemannianVolume n M μ) {f : M → ℝ} (hf : BVLoc n μ f)
    (hB : MeasurableSet B) : tvMeasure n μ f B = tvBorel n μ f B := by
  have h := exists_measure_eq_tvBorel hμ hf
  unfold tvMeasure
  rw [dif_pos h]
  exact h.choose_spec B hB

/-- The measure form of subadditivity (Property (3)): `|D(f+g)|(B) ≤ |Df|(B) + |Dg|(B)` for Borel `B`
and `f, g ∈ L¹_loc` (the proof does not use that `B` is Borel). -/
theorem tvBorel_add_le (hμ : IsRiemannianVolume n M μ) {f g : M → ℝ} (hf : LocallyIntegrable f μ)
    (hg : LocallyIntegrable g μ) (_hB : MeasurableSet B) :
    tvBorel n μ (f + g) B ≤ tvBorel n μ f B + tvBorel n μ g B := by
  by_cases h1 : tvBorel n μ f B = ⊤
  · rw [h1]; simp
  by_cases h2 : tvBorel n μ g B = ⊤
  · rw [h2]; simp
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε2 : ((ε : ℝ≥0∞) / 2) ≠ 0 := (ENNReal.div_pos (by simpa using hε.ne') (by norm_num)).ne'
  obtain ⟨A₁, hA₁, hBA₁, hlt₁⟩ := exists_isOpen_lt_tvBorel (μ := μ) (f := f) h1 hε2
  obtain ⟨A₂, hA₂, hBA₂, hlt₂⟩ := exists_isOpen_lt_tvBorel (μ := μ) (f := g) h2 hε2
  calc tvBorel n μ (f + g) B ≤ tvOpen n μ (f + g) (A₁ ∩ A₂) :=
        tvBorel_le_tvOpen (hA₁.inter hA₂) (subset_inter hBA₁ hBA₂)
    _ ≤ tvOpen n μ f (A₁ ∩ A₂) + tvOpen n μ g (A₁ ∩ A₂) :=
        tvOpen_add_le hμ (hA₁.inter hA₂) hf hg
    _ ≤ tvOpen n μ f A₁ + tvOpen n μ g A₂ :=
        add_le_add (tvOpen_mono_set inter_subset_left) (tvOpen_mono_set inter_subset_right)
    _ ≤ (tvBorel n μ f B + (ε : ℝ≥0∞) / 2) + (tvBorel n μ g B + (ε : ℝ≥0∞) / 2) :=
        add_le_add hlt₁.le hlt₂.le
    _ = tvBorel n μ f B + tvBorel n μ g B + ε := by
        calc _ = tvBorel n μ f B + tvBorel n μ g B + ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by ring
          _ = _ := by rw [ENNReal.add_halves]

end RicciGeometry
