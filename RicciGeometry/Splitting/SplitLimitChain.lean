module

public import RicciGeometry.Splitting.SplitLimit
public import RicciGeometry.Splitting.SplitLimitLength

/-!
# The level set `u⁻¹(0)` with its chain metric

The proof of Theorem 17.1 (notes p. 111) takes `Z := u_∞⁻¹(0)` with the restricted metric, which
need not be a length space. Repair: `Z` is the completion of `u⁻¹(0)` with the **chain
metric** `d_ch(a, b) = inf Σ d(c_i, c_{i+1})` over chains in `u⁻¹(0)` whose links are *good*
(`d(o, c_i) + d(o, c_{i+1}) + d(c_i, c_{i+1}) < 4`, i.e. the link's segments stay in `B_2(o)`).

* `SplitLimitHyp.segment_mem_level` — **convexity**: a segment between two points of `u⁻¹(0)`
  forming a good pair stays in `u⁻¹(0)` (Lemma 17.2 in the limit, step by step along the
  segment);
* `LevelPt o u` — the points of `u⁻¹(0)` reachable from `o` by good chains, with the chain metric
  (a metric space);
* `LevelPt.levelDist_eq_dist` — on good pairs the chain metric is the metric of `Y`;
* `SplitLimitHyp.hasApproxMidpoints` — the chain metric has approximate midpoints.
-/

@[expose] public section

noncomputable section

open Set Metric

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {Y : Type u} [MetricSpace Y] {k : ℕ}

/-- Distances to the base point along a segment. -/
theorem dist_base_segment_le {o a a' : Y} {γ : ℝ → Y} (h0 : γ 0 = a) (h1 : γ (dist a a') = a')
    (hγ : ∀ s ∈ Icc 0 (dist a a'), ∀ t ∈ Icc 0 (dist a a'), dist (γ s) (γ t) = |s - t|)
    {t : ℝ} (ht : t ∈ Icc 0 (dist a a')) :
    dist o (γ t) ≤ dist o a + t ∧ dist o (γ t) ≤ dist o a' + (dist a a' - t) := by
  have hD0 : 0 ≤ dist a a' := dist_nonneg
  have e1 : dist a (γ t) = t := by
    rw [← h0, hγ 0 ⟨le_rfl, hD0⟩ t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
  have e2 : dist (γ t) a' = dist a a' - t := by
    rw [← h1, hγ t ht _ ⟨hD0, le_rfl⟩, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
    rw [h1]
  have t1 := dist_triangle o a (γ t)
  have t2 := dist_triangle o a' (γ t)
  rw [dist_comm a' (γ t)] at t2
  constructor <;> linarith

namespace SplitLimitHyp

variable {o : Y} {u : Y → 𝔼 k} {L : ℝ} (H : SplitLimitHyp o u L)
include H

/-- **Convexity of the level set.** A segment between two points `a, a'` of `u⁻¹(0)` with
`d(o, a) + d(o, a') + d(a, a') < 4` lies in `u⁻¹(0)`. -/
theorem segment_mem_level {a a' : Y} (ha : u a = 0) (ha' : u a' = 0)
    (h : dist o a + dist o a' + dist a a' < 4) {γ : ℝ → Y} (h0 : γ 0 = a)
    (h1 : γ (dist a a') = a')
    (hγ : ∀ s ∈ Icc 0 (dist a a'), ∀ t ∈ Icc 0 (dist a a'), dist (γ s) (γ t) = |s - t|)
    {t : ℝ} (ht : t ∈ Icc 0 (dist a a')) : u (γ t) = 0 := by
  set ℓ := dist a a' with hℓ
  set κ := (dist o a + dist o a' + ℓ) / 2 with hκ
  set st := (2 - κ) / 2 with hst
  have hst0 : 0 < st := by rw [hst, hκ]; linarith
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hst1 : st ≤ 1 := by rw [hst]; linarith
  have hbd : ∀ s ∈ Icc 0 ℓ, dist o (γ s) ≤ κ := by
    intro s hs
    obtain ⟨b1, b2⟩ := dist_base_segment_le (o := o) h0 h1 hγ hs
    rw [hκ]; linarith
  have ha'2 : dist o a' < 2 := by
    have := dist_triangle o a a'
    linarith [dist_nonneg (x := o) (y := a)]
  have key : ∀ n : ℕ, ∀ t ∈ Icc 0 ℓ, t ≤ n * st → u (γ t) = 0 := by
    intro n
    induction n with
    | zero =>
      intro t ht htn
      have : t = 0 := by simp at htn; linarith [ht.1]
      rw [this, h0, ha]
    | succ n ih =>
      intro t ht htn
      set t0 := max 0 (t - st) with ht0def
      have ht0a : 0 ≤ t0 := le_max_left _ _
      have ht0b : t0 ≤ t := max_le ht.1 (by linarith)
      have ht0c : t - st ≤ t0 := le_max_right _ _
      have ht0 : t0 ∈ Icc 0 ℓ := ⟨ht0a, ht0b.trans ht.2⟩
      have hu0 : u (γ t0) = 0 := by
        refine ih t0 ht0 (max_le (by positivity) ?_)
        push_cast at htn; linarith
      have d0 : dist (γ t0) (γ t) = t - t0 := by
        rw [hγ _ ht0 _ ht, abs_of_nonpos (by linarith)]; ring
      have b0 := hbd _ ht0
      have bt := hbd _ ht
      have hm : ‖u (γ t)‖ ≤ t - t0 := by
        have := H.norm_sub_le_dist (a := γ t0) (b := γ t) (by rw [d0]; linarith)
        rwa [hu0, zero_sub, norm_neg, d0] at this
      obtain ⟨m', -, hd, hum'⟩ := H.surj (γ t) (by linarith) 0
        (by rw [zero_sub, norm_neg]; linarith)
      rw [hum', sub_zero] at hd
      have hom' : dist o m' < 2 := by
        have := dist_triangle o (γ t) m'
        linarith
      have P1 := H.pyth (γ t0) m' (γ t) (by linarith) hom' (by linarith) (by rw [hu0, hum'])
        (by rw [hum', zero_sub, norm_neg, hd, dist_comm])
      have P2 := H.pyth a' m' (γ t) ha'2 hom' (by linarith) (by rw [ha', hum'])
        (by rw [hum', zero_sub, norm_neg, hd, dist_comm])
      rw [dist_comm m' (γ t), ← hd, d0] at P1
      rw [dist_comm m' (γ t), ← hd] at P2
      have hta' : dist (γ t) a' = ℓ - t := by
        rw [← h1, hγ t ht ℓ ⟨by linarith [ht.1, ht.2], le_rfl⟩, abs_of_nonpos (by linarith [ht.2])]
        ring
      have ht0a' : dist (γ t0) a' = ℓ - t0 := by
        rw [← h1, hγ t0 ht0 ℓ ⟨by linarith [ht.1, ht.2], le_rfl⟩,
          abs_of_nonpos (by linarith [ht.2])]
        ring
      rw [dist_comm a' (γ t), hta'] at P2
      have tri := dist_triangle (γ t0) m' a'
      rw [ht0a'] at tri
      by_contra hne
      have hpos : 0 < ‖u (γ t)‖ := norm_pos_iff.2 hne
      have l1 : dist (γ t0) m' < t - t0 := by
        nlinarith [dist_nonneg (x := γ t0) (y := m')]
      have l2 : dist m' a' < ℓ - t := by
        rw [dist_comm]
        nlinarith [dist_nonneg (x := a') (y := m'), ht.2]
      linarith
  obtain ⟨n, hn⟩ := exists_nat_ge (t / st)
  exact key n t ht (by rwa [div_le_iff₀ hst0] at hn)

end SplitLimitHyp

/-! ### Good chains in the level set -/

section Chains

variable (o : Y) (u : Y → 𝔼 k)

/-- A good chain from `a` to `b` in `u⁻¹(0)`. -/
def IsLevelChain (a b : Y) (N : ℕ) (c : ℕ → Y) : Prop :=
  c 0 = a ∧ c N = b ∧ (∀ i ≤ N, u (c i) = 0) ∧
    ∀ i < N, dist o (c i) + dist o (c (i + 1)) + dist (c i) (c (i + 1)) < 4

/-- The length of a chain. -/
def chainLen (N : ℕ) (c : ℕ → Y) : ℝ := ∑ i ∈ Finset.range N, dist (c i) (c (i + 1))

/-- The lengths of the good chains from `a` to `b`. -/
def levelChainSet (a b : Y) : Set ℝ :=
  {s | ∃ N c, IsLevelChain o u a b N c ∧ chainLen N c = s}

/-- The chain distance. -/
def levelDist (a b : Y) : ℝ := sInf (levelChainSet o u a b)

variable {o u}

theorem dist_le_chainLen {a b : Y} {N : ℕ} {c : ℕ → Y} (h : IsLevelChain o u a b N c) :
    dist a b ≤ chainLen N c := by
  have := dist_le_range_sum_dist c N
  rwa [h.1, h.2.1] at this

theorem bddBelow_levelChainSet (a b : Y) : BddBelow (levelChainSet o u a b) :=
  ⟨dist a b, by rintro s ⟨N, c, hc, rfl⟩; exact dist_le_chainLen hc⟩

theorem dist_le_levelDist {a b : Y} (h : (levelChainSet o u a b).Nonempty) :
    dist a b ≤ levelDist o u a b :=
  le_csInf h (by rintro s ⟨N, c, hc, rfl⟩; exact dist_le_chainLen hc)

theorem levelDist_le {a b : Y} {N : ℕ} {c : ℕ → Y} (h : IsLevelChain o u a b N c) :
    levelDist o u a b ≤ chainLen N c :=
  csInf_le (bddBelow_levelChainSet a b) ⟨N, c, h, rfl⟩

theorem isLevelChain_refl {a : Y} (ha : u a = 0) : IsLevelChain o u a a 0 (fun _ ↦ a) :=
  ⟨rfl, rfl, fun _ _ ↦ ha, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

theorem chainLen_zero (c : ℕ → Y) : chainLen 0 c = 0 := by simp [chainLen]

theorem isLevelChain_pair {a b : Y} (ha : u a = 0) (hb : u b = 0)
    (h : dist o a + dist o b + dist a b < 4) :
    IsLevelChain o u a b 1 (fun i ↦ if i = 0 then a else b) := by
  refine ⟨rfl, rfl, fun i _ ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases hi : i = 0 <;> simp [hi, ha, hb]
  · obtain rfl : i = 0 := by omega
    simpa using h

theorem chainLen_pair (a b : Y) : chainLen 1 (fun i ↦ if i = 0 then a else b) = dist a b := by
  simp [chainLen]

theorem IsLevelChain.reverse {a b : Y} {N : ℕ} {c : ℕ → Y} (h : IsLevelChain o u a b N c) :
    IsLevelChain o u b a N (fun i ↦ c (N - i)) ∧ chainLen N (fun i ↦ c (N - i)) = chainLen N c := by
  obtain ⟨h0, hN, hz, hg⟩ := h
  refine ⟨⟨by simpa using hN, by simpa using h0, fun i _ ↦ hz _ (by omega), fun i hi ↦ ?_⟩, ?_⟩
  · have := hg (N - (i + 1)) (by omega)
    rw [show N - (i + 1) + 1 = N - i by omega] at this
    rw [dist_comm (c (N - i))]
    linarith
  · unfold chainLen
    rw [← Finset.sum_range_reflect (fun j ↦ dist (c j) (c (j + 1))) N]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    show dist (c (N - i)) (c (N - (i + 1))) = dist (c (N - 1 - i)) (c (N - 1 - i + 1))
    rw [show N - 1 - i + 1 = N - i by omega, show N - (i + 1) = N - 1 - i by omega, dist_comm]

/-- Concatenation of chains. -/
def chainConcat (N : ℕ) (c c' : ℕ → Y) : ℕ → Y := fun i ↦ if i ≤ N then c i else c' (i - N)

omit [MetricSpace Y] in
theorem chainConcat_of_le {N : ℕ} {c c' : ℕ → Y} {i : ℕ} (hi : i ≤ N) :
    chainConcat N c c' i = c i := by simp [chainConcat, hi]

omit [MetricSpace Y] in
theorem chainConcat_of_ge {N : ℕ} {c c' : ℕ → Y} (h : c N = c' 0) {i : ℕ} (hi : N ≤ i) :
    chainConcat N c c' i = c' (i - N) := by
  by_cases hi' : i ≤ N
  · obtain rfl : i = N := le_antisymm hi' hi
    simp [chainConcat, h]
  · simp [chainConcat, hi']

theorem IsLevelChain.concat {a b d : Y} {N M : ℕ} {c c' : ℕ → Y}
    (h : IsLevelChain o u a b N c) (h' : IsLevelChain o u b d M c') :
    IsLevelChain o u a d (N + M) (chainConcat N c c') ∧
      chainLen (N + M) (chainConcat N c c') = chainLen N c + chainLen M c' := by
  have hb : c N = c' 0 := h.2.1.trans h'.1.symm
  have hl : ∀ i, i ≤ N → chainConcat N c c' i = c i := fun i hi ↦ chainConcat_of_le hi
  have hr : ∀ i, N ≤ i → chainConcat N c c' i = c' (i - N) := fun i hi ↦ chainConcat_of_ge hb hi
  refine ⟨⟨by rw [hl 0 (Nat.zero_le _)]; exact h.1, by
      rw [hr _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact h'.2.1, fun i hi ↦ ?_,
      fun i hi ↦ ?_⟩, ?_⟩
  · rcases le_total i N with hiN | hiN
    · rw [hl i hiN]; exact h.2.2.1 i hiN
    · rw [hr i hiN]; exact h'.2.2.1 _ (by omega)
  · rcases lt_or_ge i N with hiN | hiN
    · rw [hl i hiN.le, hl (i + 1) hiN]; exact h.2.2.2 i hiN
    · rw [hr i hiN, hr (i + 1) (by omega), show i + 1 - N = i - N + 1 by omega]
      exact h'.2.2.2 _ (by omega)
  · unfold chainLen
    rw [Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [hl i hi.le, hl (i + 1) hi]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hr (N + i) (by omega), hr (N + i + 1) (by omega), Nat.add_sub_cancel_left,
        show N + i + 1 - N = i + 1 by omega]

theorem levelChainSet_symm (a b : Y) : levelChainSet o u a b = levelChainSet o u b a := by
  ext s
  constructor
  · rintro ⟨N, c, hc, rfl⟩
    exact ⟨N, _, hc.reverse.1, hc.reverse.2⟩
  · rintro ⟨N, c, hc, rfl⟩
    exact ⟨N, _, hc.reverse.1, hc.reverse.2⟩

end Chains

/-! ### The level set with the chain metric -/

/-- The points of `u⁻¹(0)` reachable from `o` by good chains. -/
@[ext]
structure LevelPt (o : Y) (u : Y → 𝔼 k) : Type u where
  pt : Y
  zero : u pt = 0
  reach : (levelChainSet o u o pt).Nonempty

namespace LevelPt

variable {o : Y} {u : Y → 𝔼 k}

theorem nonempty (a b : LevelPt o u) : (levelChainSet o u a.pt b.pt).Nonempty := by
  obtain ⟨s, N, c, hc, -⟩ := a.reach
  obtain ⟨s', N', c', hc', -⟩ := b.reach
  exact ⟨_, _, _, (hc.reverse.1.concat hc').1, rfl⟩

theorem levelDist_self (a : LevelPt o u) : levelDist o u a.pt a.pt = 0 := by
  refine le_antisymm ?_ ?_
  · have := levelDist_le (isLevelChain_refl (o := o) a.zero)
    rwa [chainLen_zero] at this
  · exact dist_nonneg.trans (dist_le_levelDist (nonempty a a))

theorem levelDist_triangle (a b c : LevelPt o u) :
    levelDist o u a.pt c.pt ≤ levelDist o u a.pt b.pt + levelDist o u b.pt c.pt := by
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  obtain ⟨s₁, ⟨N, c₁, h₁, rfl⟩, hs₁⟩ := Real.lt_sInf_add_pos (nonempty a b) (half_pos hη)
  obtain ⟨s₂, ⟨M, c₂, h₂, rfl⟩, hs₂⟩ := Real.lt_sInf_add_pos (nonempty b c) (half_pos hη)
  have hcat := h₁.concat h₂
  have := levelDist_le hcat.1
  rw [hcat.2] at this
  unfold levelDist at this ⊢
  linarith

/-- The chain metric. -/
instance instMetricSpace : MetricSpace (LevelPt o u) where
  dist a b := levelDist o u a.pt b.pt
  dist_self a := levelDist_self a
  dist_comm a b := by
    show sInf _ = sInf _
    rw [levelChainSet_symm]
  dist_triangle := levelDist_triangle
  eq_of_dist_eq_zero := by
    intro a b h
    have := dist_le_levelDist (nonempty a b)
    have h' : dist a.pt b.pt = 0 := le_antisymm (this.trans (le_of_eq h)) dist_nonneg
    exact LevelPt.ext (dist_eq_zero.1 h')

theorem dist_eq (a b : LevelPt o u) : dist a b = levelDist o u a.pt b.pt := rfl

theorem dist_pt_le (a b : LevelPt o u) : dist a.pt b.pt ≤ dist a b :=
  dist_le_levelDist (nonempty a b)

/-- On good pairs the chain metric is the metric of `Y`. -/
theorem dist_eq_of_good {a b : LevelPt o u}
    (h : dist o a.pt + dist o b.pt + dist a.pt b.pt < 4) : dist a b = dist a.pt b.pt := by
  refine le_antisymm ?_ (dist_pt_le a b)
  have := levelDist_le (isLevelChain_pair (o := o) a.zero b.zero h)
  rwa [chainLen_pair] at this

/-- The base point. -/
def base (o : Y) (u : Y → 𝔼 k) (h : u o = 0) : LevelPt o u :=
  ⟨o, h, ⟨_, _, _, isLevelChain_refl (o := o) h, rfl⟩⟩

/-- A point of `u⁻¹(0) ∩ B_2(o)` as a point of `LevelPt`. -/
def ofNear {q : Y} (h : u o = 0) (hq : u q = 0) (hoq : dist o q < 2) : LevelPt o u :=
  ⟨q, hq, ⟨_, _, _, isLevelChain_pair (o := o) h hq (by rw [dist_self, zero_add]; linarith), rfl⟩⟩

end LevelPt

namespace SplitLimitHyp

variable {o : Y} {u : Y → 𝔼 k} {L : ℝ} (H : SplitLimitHyp o u L)
include H

/-- **The chain metric has approximate midpoints** (midpoints of the links are in `u⁻¹(0)` by
convexity). -/
theorem hasApproxMidpoints : HasApproxMidpoints (LevelPt o u) := by
  intro a b η hη
  set D := dist a b with hD
  obtain ⟨S, ⟨N, c, hc, rfl⟩, hS⟩ := Real.lt_sInf_add_pos (LevelPt.nonempty a b)
    (by positivity : 0 < 2 * η)
  replace hS : chainLen N c < D + 2 * η := hS
  have hD0 : 0 ≤ D := dist_nonneg
  obtain ⟨h0, hN, hz, hg⟩ := hc
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have hab : a = b := LevelPt.ext (h0.symm.trans hN)
    subst hab
    exact ⟨a, by rw [dist_self]; positivity, by rw [dist_self]; positivity⟩
  set P : ℕ → ℝ := fun j ↦ chainLen j c with hP
  have hPmono : ∀ j, P j ≤ P (j + 1) := fun j ↦ by
    simp only [hP, chainLen, Finset.sum_range_succ]; linarith [dist_nonneg (x := c j) (y := c (j + 1))]
  have hP0 : P 0 = 0 := chainLen_zero c
  set S := chainLen N c with hSdef
  have hS0 : 0 ≤ S := (dist_nonneg).trans (dist_le_chainLen ⟨h0, hN, hz, hg⟩)
  have hex : ∃ j, S / 2 ≤ P (j + 1) := ⟨N - 1, by
    rw [show N - 1 + 1 = N by omega]; simp only [hP]; linarith⟩
  classical
  set j := Nat.find hex with hjdef
  have hj1 : S / 2 ≤ P (j + 1) := Nat.find_spec hex
  have hjN : j < N := by
    have := Nat.find_min' hex (show S / 2 ≤ P (N - 1 + 1) by
      rw [show N - 1 + 1 = N by omega]; simp only [hP]; linarith)
    omega
  have hPj : P j ≤ S / 2 := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · rw [hj0, hP0]; linarith
    · have := Nat.find_min hex (show j - 1 < j by omega)
      rw [show j - 1 + 1 = j by omega] at this
      linarith
  have hlink : P (j + 1) = P j + dist (c j) (c (j + 1)) := by
    simp only [hP, chainLen, Finset.sum_range_succ]
  set ℓ := dist (c j) (c (j + 1)) with hℓ
  set τ := S / 2 - P j with hτ
  have hτ0 : 0 ≤ τ := by linarith
  have hτℓ : τ ≤ ℓ := by linarith
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := H.geod (c j) (c (j + 1))
  have hτmem : τ ∈ Icc 0 ℓ := ⟨hτ0, hτℓ⟩
  set m := γ τ with hm
  have hgood := hg j hjN
  have hum : u m = 0 := H.segment_mem_level (hz j hjN.le) (hz (j + 1) hjN) hgood hγ0 hγ1 hγ hτmem
  obtain ⟨b1, b2⟩ := dist_base_segment_le (o := o) hγ0 hγ1 hγ hτmem
  have hdm1 : dist (c j) m = τ := by
    rw [← hγ0, hγ 0 ⟨le_rfl, dist_nonneg⟩ τ hτmem, zero_sub, abs_neg, abs_of_nonneg hτ0]
  have hdm2 : dist m (c (j + 1)) = ℓ - τ := by
    rw [← hγ1, hγ τ hτmem _ ⟨dist_nonneg, le_rfl⟩, abs_of_nonpos (by linarith)]
    linarith
  -- the chain `a → c j → m`
  have hpre : IsLevelChain o u a.pt (c j) j c :=
    ⟨h0, rfl, fun i hi ↦ hz i (by omega), fun i hi ↦ hg i (by omega)⟩
  have hpair1 := isLevelChain_pair (o := o) (hz j hjN.le) hum
    (show dist o (c j) + dist o m + dist (c j) m < 4 by rw [hdm1]; linarith)
  have hcat1 := hpre.concat hpair1
  rw [chainLen_pair, hdm1] at hcat1
  -- the chain `m → c (j + 1) → b`
  have hpair2 := isLevelChain_pair (o := o) hum (hz (j + 1) hjN)
    (show dist o m + dist o (c (j + 1)) + dist m (c (j + 1)) < 4 by rw [hdm2]; linarith)
  have hsuf : IsLevelChain o u (c (j + 1)) b.pt (N - (j + 1)) (fun i ↦ c (j + 1 + i)) :=
    ⟨by simp, by show c (j + 1 + (N - (j + 1))) = b.pt
                 rw [show j + 1 + (N - (j + 1)) = N by omega]; exact hN,
      fun i hi ↦ hz _ (by omega), fun i hi ↦ by
        have := hg (j + 1 + i) (by omega)
        rwa [show j + 1 + i + 1 = j + 1 + (i + 1) by ring] at this⟩
  have hsufLen : chainLen (N - (j + 1)) (fun i ↦ c (j + 1 + i)) = S - P (j + 1) := by
    have e := Finset.sum_range_add (fun i ↦ dist (c i) (c (i + 1))) (j + 1) (N - (j + 1))
    rw [show j + 1 + (N - (j + 1)) = N by omega] at e
    simp only [hSdef, hP, chainLen, e]
    simp only [add_assoc]
    ring
  have hcat2 := hpair2.concat hsuf
  rw [chainLen_pair, hdm2, hsufLen] at hcat2
  -- `m` as a point of the level set
  obtain ⟨s₀, N₀, c₀, h₀, -⟩ := a.reach
  have hreach := h₀.concat hcat1.1
  set mp : LevelPt o u := ⟨m, hum, ⟨_, _, _, hreach.1, rfl⟩⟩
  refine ⟨mp, ?_, ?_⟩
  · have := levelDist_le hcat1.1
    rw [hcat1.2] at this
    show levelDist o u a.pt m ≤ D / 2 + η
    linarith
  · have := levelDist_le hcat2.1
    rw [hcat2.2] at this
    show levelDist o u m b.pt ≤ D / 2 + η
    linarith

end SplitLimitHyp

end RicciGeometry
