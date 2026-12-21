module

public import RicciGeometry.Comparison.BallMassBound
public import RicciGeometry.Analysis.Poincare
public import IntermediateCurvature.Foundations.RiemannianVolumeCover

/-!
# Countable maximal `1`-separated nets and bounded overlap

Used in the proofs of Theorem 15.3 (p. 87) and Theorem 15.12 (p. 90) of the lecture notes.

* `exists_countable_maximal_separated`: in a separable pseudo-extended-metric space there is a
  countable set `S` with `1 ≤ edist s s'` for distinct `s, s' ∈ S` and `∀ x, ∃ s ∈ S, edist x s < 1`;
* `secondCountableTopology_of_connected'`: a connected manifold with an extended metric is second
  countable (hence separable);
* `exists_countable_separated_cover` (manifold form): the same for a connected manifold;
* `overlapConst n k = 5ⁿ cosh(√(−k (5/2)²))ⁿ⁻¹`;
* `tsum_indicator_eball_le_overlapConst`: for a `1`-separated set `S` in a complete Riemannian
  manifold with `Ric ≥ (n−1)k`, `k ≤ 0`, every point lies in at most `overlapConst n k` of the
  balls `B_1(s)`, `s ∈ S`, stated as `∑' s : S, (B_1(s)).indicator 1 x ≤ ofReal (overlapConst n k)`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle TopologicalSpace
open scoped ENNReal Manifold ContDiff

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **N1.** In a separable pseudo-extended-metric space there is a countable `1`-separated set
meeting every open ball of radius `1`. -/
theorem exists_countable_maximal_separated (α : Type*) [PseudoEMetricSpace α] [SeparableSpace α] :
    ∃ S : Set α, S.Countable ∧ (∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → 1 ≤ edist s s') ∧
      ∀ x : α, ∃ s ∈ S, edist x s < 1 := by
  obtain ⟨S, hS, hmax⟩ := zorn_subset {S : Set α | S.Pairwise fun s s' ↦ 1 ≤ edist s s'}
    fun c hc hch ↦ ⟨⋃₀ c, (Set.pairwise_sUnion hch.directedOn).2 fun s hs ↦ hc hs, fun _ hs ↦ subset_sUnion_of_mem hs⟩
  have hS' : S.Pairwise fun s s' ↦ 1 ≤ edist s s' := hS
  refine ⟨S, ?_, fun s hs s' hs' h ↦ hS' hs hs' h, fun x ↦ ?_⟩
  · have hd : S.PairwiseDisjoint fun s ↦ eball s (1 / 2) := by
      intro s hs s' hs' hne
      refine Set.disjoint_left.2 fun z hz hz' ↦ ?_
      have h1 := hS' hs hs' hne
      have : edist s s' < 1 := by
        calc edist s s' ≤ edist s z + edist z s' := edist_triangle _ _ _
          _ < 1 / 2 + 1 / 2 := by
            rw [edist_comm s z]
            exact ENNReal.add_lt_add (mem_eball.1 hz) (mem_eball.1 hz')
          _ = 1 := ENNReal.add_halves 1
      exact absurd h1 (not_le.2 this)
    exact hd.countable_of_isOpen (fun _ _ ↦ isOpen_eball)
      (fun s _ ↦ ⟨s, mem_eball_self (by norm_num)⟩)
  · by_contra hx
    push Not at hx
    have hxS : x ∉ S := fun h ↦ absurd (hx x h) (by simp)
    have hin : insert x S ∈ {S : Set α | S.Pairwise fun s s' ↦ 1 ≤ edist s s'} := by
      refine hS'.insert fun s hs _ ↦ ⟨hx s hs, ?_⟩
      rw [edist_comm]; exact hx s hs
    exact hxS (hmax hin (subset_insert x S) (mem_insert x S))

/-- A connected manifold with an extended metric is second countable. -/
theorem secondCountableTopology_of_connected' {n : ℕ} (M : Type*) [EMetricSpace M]
    [ChartedSpace (𝔼 n) M] [ConnectedSpace M] : SecondCountableTopology M := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  exact EMetric.secondCountable_of_sigmaCompact M

/-- **N1, manifold form.** A connected manifold carries a countable `1`-separated set `S` with
`M = ⋃_{s ∈ S} B_1(s)`. -/
theorem exists_countable_separated_cover {n : ℕ} (M : Type*) [EMetricSpace M]
    [ChartedSpace (𝔼 n) M] [ConnectedSpace M] :
    ∃ S : Set M, S.Countable ∧ (∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → 1 ≤ edist s s') ∧
      ∀ x : M, ∃ s ∈ S, x ∈ eball s 1 := by
  have := secondCountableTopology_of_connected' (n := n) M
  obtain ⟨S, h1, h2, h3⟩ := exists_countable_maximal_separated M
  exact ⟨S, h1, h2, fun x ↦ (h3 x).imp fun s hs ↦ ⟨hs.1, hs.2⟩⟩

/-- The overlap constant `5ⁿ cosh(√(−k (5/2)²))ⁿ⁻¹` (`measure_eball_le_mul_measure_eball_of_edist_le`
with `s = 3/2`, `d = 1`, `r = 1/2`). -/
def overlapConst (n : ℕ) (k : ℝ) : ℝ :=
  5 ^ n * Real.cosh √(-k * (5 / 2) ^ 2) ^ (n - 1)

theorem overlapConst_pos (n : ℕ) (k : ℝ) : 0 < overlapConst n k := by
  unfold overlapConst; positivity

theorem overlapConst_antitoneOn (n : ℕ) {k k' : ℝ} (h : k' ≤ k) :
    overlapConst n k ≤ overlapConst n k' := by
  unfold overlapConst
  have := cosh_sqrt_mono (L := -k * (5 / 2) ^ 2) (L' := -k' * (5 / 2) ^ 2) (by nlinarith)
  gcongr

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- **N2, finite form.** If `F` is a finite `1`-separated set of centres of balls containing `x`,
then `#F ≤ overlapConst n k`. -/
theorem card_le_overlapConst [CompleteSpace M] (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    (x : M) {F : Finset M} (hF : (F : Set M).Pairwise fun s s' ↦ 1 ≤ edist s s')
    (hx : ∀ s ∈ F, x ∈ eball s 1) : (F.card : ℝ≥0∞) ≤ ENNReal.ofReal (overlapConst n k) := by
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set m := μ (eball x (ENNReal.ofReal (3 / 2))) with hm
  have hm0 : m ≠ 0 := (measure_eball_pos hμ x (by norm_num)).ne'
  have hmt : m ≠ ⊤ :=
    ((measure_mono eball_subset_closedEBall).trans_lt
      (isCompact_closedEBall_of_complete n x ENNReal.ofReal_ne_top).measure_lt_top).ne
  have hlow : ∀ s ∈ F, m ≤ ENNReal.ofReal (overlapConst n k) *
      μ (eball s (1 / 2)) := by
    intro s hs
    have h := measure_eball_le_mul_measure_eball_of_edist_le hn hk hRic hμ (x := x) (y := s)
      (s := 3 / 2) (d := 1) (r := 1 / 2) (by norm_num) (by norm_num)
      (by rw [ENNReal.ofReal_one]; exact (mem_eball.1 (hx s hs)).le)
      (by norm_num) (by norm_num)
    have e : ENNReal.ofReal (Real.cosh √(-k * (3 / 2 + 1) ^ 2) ^ (n - 1) *
        ((3 / 2 + 1) / (1 / 2)) ^ n) = ENNReal.ofReal (overlapConst n k) := by
      unfold overlapConst
      rw [show (3 / 2 + 1 : ℝ) = 5 / 2 by norm_num, show ((5 / 2 : ℝ) / (1 / 2)) = 5 by norm_num]
      ring_nf
    rw [e] at h
    have h' : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    rw [h']; exact h
  have hdisj : (F : Set M).PairwiseDisjoint fun s ↦ eball s (1 / 2) := by
    intro s hs s' hs' hne
    refine Set.disjoint_left.2 fun z hz hz' ↦ ?_
    have h1 := hF hs hs' hne
    have : edist s s' < 1 := by
      calc edist s s' ≤ edist s z + edist z s' := edist_triangle _ _ _
        _ < 1 / 2 + 1 / 2 := by
          rw [edist_comm s z]
          exact ENNReal.add_lt_add (mem_eball.1 hz) (mem_eball.1 hz')
        _ = 1 := ENNReal.add_halves 1
    exact absurd h1 (not_le.2 this)
  have hsub : ∀ s ∈ F, eball s (1 / 2) ⊆ eball x (ENNReal.ofReal (3 / 2)) := by
    intro s hs z hz
    have h2 : edist x s < 1 := mem_eball.1 (hx s hs)
    rw [mem_eball] at hz ⊢
    calc edist z x ≤ edist z s + edist s x := edist_triangle _ _ _
      _ < 1 / 2 + 1 := by
        rw [edist_comm s x]; exact ENNReal.add_lt_add hz h2
      _ = ENNReal.ofReal (3 / 2) := by
        rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, ENNReal.ofReal_add (by norm_num) (by norm_num),
          ENNReal.ofReal_div_of_pos (by norm_num)]
        simp
  have hsum : ∑ s ∈ F, μ (eball s (1 / 2)) ≤ m := by
    rw [← measure_biUnion_finset hdisj fun s _ ↦ isOpen_eball.measurableSet]
    exact measure_mono (iUnion₂_subset hsub)
  calc (F.card : ℝ≥0∞) = (F.card : ℝ≥0∞) * m / m := by
        rw [ENNReal.mul_div_cancel_right hm0 hmt]
    _ = (∑ s ∈ F, m) / m := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (∑ s ∈ F, ENNReal.ofReal (overlapConst n k) * μ (eball s (1 / 2))) / m := by
        gcongr with s hs; exact hlow s hs
    _ = ENNReal.ofReal (overlapConst n k) * (∑ s ∈ F, μ (eball s (1 / 2))) / m := by
        rw [← Finset.mul_sum]
    _ ≤ ENNReal.ofReal (overlapConst n k) * m / m := by gcongr
    _ = ENNReal.ofReal (overlapConst n k) := ENNReal.mul_div_cancel_right hm0 hmt

/-- **N2.** For a `1`-separated set `S` in a complete Riemannian manifold with `Ric ≥ (n−1)k`,
`k ≤ 0`, each point lies in at most `overlapConst n k` of the balls `B_1(s)`, `s ∈ S`. -/
theorem tsum_indicator_eball_le_overlapConst [CompleteSpace M] (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {S : Set M} (hS : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → 1 ≤ edist s s') (x : M) :
    ∑' s : S, (eball (s : M) 1).indicator (1 : M → ℝ≥0∞) x ≤ ENNReal.ofReal (overlapConst n k) := by
  classical
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun G ↦ ?_
  have hle : ∑ s ∈ G, (eball (s : M) 1).indicator (1 : M → ℝ≥0∞) x =
      ((G.filter fun s : S ↦ x ∈ eball (s : M) 1).card : ℝ≥0∞) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases h : x ∈ eball (s : M) 1 <;> simp [h, Set.indicator_of_mem, Set.indicator_of_notMem]
  rw [hle]
  have := card_le_overlapConst hn hk hRic hμ x
    (F := (G.filter fun s : S ↦ x ∈ eball (s : M) 1).image Subtype.val)
    (fun a ha b hb hab ↦ by
      simp only [Finset.coe_image, mem_image] at ha hb
      obtain ⟨a', _, rfl⟩ := ha; obtain ⟨b', _, rfl⟩ := hb
      exact hS _ a'.2 _ b'.2 hab)
    (by intro s hs; simp only [Finset.mem_image, Finset.mem_filter] at hs
        obtain ⟨s', ⟨_, h⟩, rfl⟩ := hs; exact h)
  rwa [Finset.card_image_of_injective _ Subtype.val_injective] at this

end RicciGeometry
