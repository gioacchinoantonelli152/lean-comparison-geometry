module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Data.Nat.Find

/-!
# Doubling and metric doubling (lecture notes §9.2, p. 51)

Lecture notes, Definitions 9.2 and 9.3 and Lemma 9.4 (p. 51).

The carrier is a pseudo-extended-metric space `X`; the open ball `B_r(x)` (`r : ℝ`) is
`Metric.eball x (ENNReal.ofReal r)`, which is `Metric.ball x r` in a metric space
(`Metric.eball_ofReal`). Measures take values in `ℝ≥0∞`; a real constant `C` acts through
`ENNReal.ofReal C`.

* `IsDoubling m` (Def 9.2): `∃ C > 0, ∀ x, ∀ r > 0, m(B_{2r}(x)) ≤ C m(B_r(x))`;
* `IsLocallyDoubling m` (Def 9.2): `∀ R > 0, ∃ C(R), ∀ x, ∀ r ∈ (0, R), m(B_{2r}(x)) ≤ C(R) m(B_r(x))`;
* `IsMetricallyDoubling X` (Def 9.3): `∃ C > 0` such that every ball `B_r(x)` is covered by at
  most `C` balls of radius `r/2`;
* `IsLocallyMetricallyDoubling X` (Def 9.3): `∀ R > 0, ∃ C(R)` such that every ball `B_r(x)` with
  `0 < r < R` is covered by at most `C(R)` balls of radius `r/2`;
* `exists_finset_cover_of_doubling`: the quantitative core of the proof of Lemma 9.4: if the
  doubling inequality with constant `K` holds at the radii `s ∈ (0, 2r]`, `m(B_{r/8}(y)) > 0` for
  every `y` and `m(B_{2r}(x)) < ∞`, then `B_r(x)` is covered by at most `K⁵` balls of radius `r/2`
  centred at a maximal `r/2`-separated family in `B_r(x)`;
* `IsDoubling.isMetricallyDoubling` (Lemma 9.4, global; constant `C⁵`);
* `IsLocallyDoubling.isLocallyMetricallyDoubling` (Lemma 9.4, local; constant `max C(2R) 0 ⁵`
  at scale `R`).

The "metric measure space" of the notes is a metric space with a Borel measure; the lemmas
assume `[OpensMeasurableSpace X]` (balls are measurable).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal

namespace RicciGeometry

section Definitions

/-- **Doubling measure** (lecture notes, Def 9.2, p. 51). `(X, d, m)` is doubling if there is
`C > 0` with `m(B_{2r}(x)) ≤ C m(B_r(x))` for every `x ∈ X` and every `r > 0` (open balls). -/
def IsDoubling {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] (m : Measure X) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : X, ∀ r : ℝ, 0 < r →
    m (eball x (ENNReal.ofReal (2 * r))) ≤ ENNReal.ofReal C * m (eball x (ENNReal.ofReal r))

/-- **Locally doubling measure** (lecture notes, Def 9.2, p. 51). For every `R > 0` there is
`C(R)` with `m(B_{2r}(x)) ≤ C(R) m(B_r(x))` for every `x ∈ X` and every `0 < r < R`. -/
def IsLocallyDoubling {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] (m : Measure X) :
    Prop :=
  ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ x : X, ∀ r : ℝ, 0 < r → r < R →
    m (eball x (ENNReal.ofReal (2 * r))) ≤ ENNReal.ofReal C * m (eball x (ENNReal.ofReal r))

/-- **Metrically doubling space** (lecture notes, Def 9.3, p. 51). There is `C > 0` such that
every ball `B_r(x)` (`r > 0`) is covered by at most `C` balls of radius `r/2`. -/
def IsMetricallyDoubling (X : Type*) [PseudoEMetricSpace X] : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : X, ∀ r : ℝ, 0 < r → ∃ s : Finset X, (s.card : ℝ) ≤ C ∧
    eball x (ENNReal.ofReal r) ⊆ ⋃ y ∈ s, eball y (ENNReal.ofReal (r / 2))

/-- **Locally metrically doubling space** (lecture notes, Def 9.3, p. 51). For every `R > 0`
there is `C(R)` such that every ball `B_r(x)` with `0 < r < R` is covered by at most `C(R)` balls
of radius `r/2`. -/
def IsLocallyMetricallyDoubling (X : Type*) [PseudoEMetricSpace X] : Prop :=
  ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ x : X, ∀ r : ℝ, 0 < r → r < R → ∃ s : Finset X,
    (s.card : ℝ) ≤ C ∧ eball x (ENNReal.ofReal r) ⊆ ⋃ y ∈ s, eball y (ENNReal.ofReal (r / 2))

end Definitions

section Covering

variable {X : Type*} [PseudoEMetricSpace X]

/-- `B_a(x) ⊆ B_b(y)` when `d(x, y) < d` and `a + d ≤ b`. -/
lemma eball_ofReal_subset_of_edist_lt {x y : X} {a d b : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hxy : edist x y < ENNReal.ofReal d) (h : a + d ≤ b) :
    eball x (ENNReal.ofReal a) ⊆ eball y (ENNReal.ofReal b) := by
  intro z hz
  rw [mem_eball] at hz ⊢
  calc edist z y ≤ edist z x + edist x y := edist_triangle _ _ _
    _ < ENNReal.ofReal a + ENNReal.ofReal d := ENNReal.add_lt_add hz hxy
    _ = ENNReal.ofReal (a + d) := (ENNReal.ofReal_add ha hd).symm
    _ ≤ ENNReal.ofReal b := ENNReal.ofReal_le_ofReal h

variable [MeasurableSpace X] {m : Measure X} {K : ℝ≥0∞} {r : ℝ}

/-- Five doublings: `m(B_{4r}(y)) ≤ K⁵ m(B_{r/8}(y))`. -/
lemma measure_eball_four_mul_le (hr : 0 < r)
    (hK : ∀ y : X, ∀ s : ℝ, 0 < s → s ≤ 2 * r →
      m (eball y (ENNReal.ofReal (2 * s))) ≤ K * m (eball y (ENNReal.ofReal s))) (y : X) :
    m (eball y (ENNReal.ofReal (4 * r))) ≤ K ^ 5 * m (eball y (ENNReal.ofReal (r / 8))) := by
  have h1 := hK y (2 * r) (by positivity) le_rfl
  have h2 := hK y r hr (by linarith)
  have h3 := hK y (r / 2) (by positivity) (by linarith)
  have h4 := hK y (r / 4) (by positivity) (by linarith)
  have h5 := hK y (r / 8) (by positivity) (by linarith)
  rw [show 2 * (2 * r) = 4 * r by ring] at h1
  rw [show 2 * (r / 2) = r by ring] at h3
  rw [show 2 * (r / 4) = r / 2 by ring] at h4
  rw [show 2 * (r / 8) = r / 4 by ring] at h5
  calc m (eball y (ENNReal.ofReal (4 * r)))
      ≤ K * (K * (K * (K * (K * m (eball y (ENNReal.ofReal (r / 8))))))) := by
        refine h1.trans ?_
        gcongr
        refine h2.trans ?_
        gcongr
        refine h3.trans ?_
        gcongr
        refine h4.trans ?_
        gcongr
    _ = K ^ 5 * m (eball y (ENNReal.ofReal (r / 8))) := by ring

variable [OpensMeasurableSpace X]

/-- Packing bound in the proof of Lemma 9.4: an `r/2`-separated finite family in `B_r(x)` has at
most `K⁵` elements. -/
lemma card_le_of_pairwise_separated (hr : 0 < r)
    (hK : ∀ y : X, ∀ s : ℝ, 0 < s → s ≤ 2 * r →
      m (eball y (ENNReal.ofReal (2 * s))) ≤ K * m (eball y (ENNReal.ofReal s)))
    (x : X) (hpos : ∀ y : X, 0 < m (eball y (ENNReal.ofReal (r / 8))))
    (hfin : m (eball x (ENNReal.ofReal (2 * r))) ≠ ∞) {s : Finset X}
    (hs : ∀ y ∈ s, edist y x < ENNReal.ofReal r)
    (hsep : (s : Set X).Pairwise fun a b ↦ ENNReal.ofReal (r / 2) ≤ edist a b) :
    (s.card : ℝ≥0∞) ≤ K ^ 5 := by
  set A := m (eball x (ENNReal.ofReal (2 * r))) with hA
  have hA0 : A ≠ 0 := by
    refine (lt_of_lt_of_le (hpos x) (measure_mono ?_)).ne'
    exact eball_ofReal_subset_of_edist_lt (by positivity) hr.le
      (by rw [edist_self]; exact ENNReal.ofReal_pos.2 hr) (by linarith)
  have hdisj : PairwiseDisjoint (s : Set X) fun i ↦ eball i (ENNReal.ofReal (r / 8)) := by
    intro i hi j hj hij
    rw [Function.onFun, Set.disjoint_left]
    intro z hzi hzj
    rw [mem_eball] at hzi hzj
    have hsepij := hsep hi hj hij
    have : edist i j < ENNReal.ofReal (r / 2) :=
      calc edist i j ≤ edist i z + edist z j := edist_triangle _ _ _
        _ = edist z i + edist z j := by rw [edist_comm i z]
        _ < ENNReal.ofReal (r / 8) + ENNReal.ofReal (r / 8) := ENNReal.add_lt_add hzi hzj
        _ = ENNReal.ofReal (r / 8 + r / 8) := (ENNReal.ofReal_add (by positivity)
              (by positivity)).symm
        _ < ENNReal.ofReal (r / 2) := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
              (by linarith)
    exact absurd hsepij (not_le.2 this)
  have hsum : ∑ i ∈ s, m (eball i (ENNReal.ofReal (r / 8))) ≤ A := by
    rw [← measure_biUnion_finset hdisj fun i _ ↦ isOpen_eball.measurableSet]
    refine measure_mono (iUnion₂_subset fun i hi ↦ ?_)
    exact eball_ofReal_subset_of_edist_lt (by positivity) hr.le (hs i hi) (by linarith)
  have hle : ∀ i ∈ s, A ≤ K ^ 5 * m (eball i (ENNReal.ofReal (r / 8))) := by
    intro i hi
    refine le_trans (measure_mono ?_) (measure_eball_four_mul_le hr hK i)
    refine eball_ofReal_subset_of_edist_lt (by positivity) hr.le ?_ (by linarith)
    rw [edist_comm]
    exact hs i hi
  have hmain : (s.card : ℝ≥0∞) * A ≤ K ^ 5 * A :=
    calc (s.card : ℝ≥0∞) * A = ∑ _i ∈ s, A := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ s, K ^ 5 * m (eball i (ENNReal.ofReal (r / 8))) := Finset.sum_le_sum hle
      _ = K ^ 5 * ∑ i ∈ s, m (eball i (ENNReal.ofReal (r / 8))) := by rw [Finset.mul_sum]
      _ ≤ K ^ 5 * A := by gcongr
  exact (ENNReal.mul_le_mul_iff_left hA0 hfin).1 hmain

/-- **Quantitative core of Lemma 9.4.** If the doubling inequality with constant `K < ∞` holds at
every centre and every radius `s ∈ (0, 2r]`, the balls of radius `r/8` have positive measure and
`m(B_{2r}(x)) < ∞`, then `B_r(x)` is covered by at most `K⁵` balls of radius `r/2` (centred at a
maximal `r/2`-separated family in `B_r(x)`). -/
theorem exists_finset_cover_of_doubling (hKtop : K ≠ ∞) (hr : 0 < r)
    (hK : ∀ y : X, ∀ s : ℝ, 0 < s → s ≤ 2 * r →
      m (eball y (ENNReal.ofReal (2 * s))) ≤ K * m (eball y (ENNReal.ofReal s)))
    (x : X) (hpos : ∀ y : X, 0 < m (eball y (ENNReal.ofReal (r / 8))))
    (hfin : m (eball x (ENNReal.ofReal (2 * r))) ≠ ∞) :
    ∃ s : Finset X, (s.card : ℝ≥0∞) ≤ K ^ 5 ∧
      eball x (ENNReal.ofReal r) ⊆ ⋃ y ∈ s, eball y (ENNReal.ofReal (r / 2)) := by
  classical
  set Good : Finset X → Prop := fun s ↦ (∀ y ∈ s, edist y x < ENNReal.ofReal r) ∧
    (s : Set X).Pairwise fun a b ↦ ENNReal.ofReal (r / 2) ≤ edist a b with hGood
  have hbound : ∀ s, Good s → (s.card : ℝ≥0∞) ≤ K ^ 5 := fun s hs ↦
    card_le_of_pairwise_separated hr hK x hpos hfin hs.1 hs.2
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.pow_ne_top hKtop (n := 5))
  have hcardN : ∀ s, Good s → s.card ≤ N := fun s hs ↦
    Nat.cast_le.1 ((hbound s hs).trans hN.le)
  set P : ℕ → Prop := fun n ↦ ∃ s : Finset X, Good s ∧ s.card = n with hP
  have hP0 : P 0 := ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  obtain ⟨s, hs, hsk⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le N) hP0
  refine ⟨s, hbound s hs, fun y hy ↦ ?_⟩
  by_contra hcov
  have hny : ∀ i ∈ s, ENNReal.ofReal (r / 2) ≤ edist y i := fun i hi ↦
    not_lt.1 fun h ↦ hcov (mem_iUnion₂.2 ⟨i, hi, h⟩)
  have hr2 : (0 : ℝ≥0∞) < ENNReal.ofReal (r / 2) := ENNReal.ofReal_pos.2 (by positivity)
  have hys : y ∉ s := fun h ↦ by
    have := hny y h
    rw [edist_self] at this
    exact absurd this (not_le.2 hr2)
  have hgood : Good (insert y s) := by
    refine ⟨fun z hz ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.1 hz with rfl | hz
      · exact hy
      · exact hs.1 z hz
    · rw [Finset.coe_insert, Set.pairwise_insert]
      refine ⟨hs.2, fun b hb _ ↦ ⟨hny b hb, ?_⟩⟩
      rw [edist_comm]
      exact hny b hb
  have hcard : (insert y s).card = s.card + 1 := Finset.card_insert_of_notMem hys
  have hle := Nat.le_findGreatest (P := P) (hcardN _ hgood) ⟨insert y s, hgood, rfl⟩
  rw [hcard, hsk] at hle
  omega

/-- Real form of a cardinality bound `#s ≤ (ofReal C)⁵`. -/
lemma natCast_le_pow_five_of_le {C : ℝ} (hC : 0 ≤ C) {n : ℕ}
    (h : (n : ℝ≥0∞) ≤ ENNReal.ofReal C ^ 5) : (n : ℝ) ≤ C ^ 5 := by
  rw [← ENNReal.ofReal_pow hC] at h
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at h'

/-- **Lemma 9.4 (global)** (lecture notes, p. 51). A doubling metric measure space `(X, d, m)`
with `0 < m(B_r(x)) < ∞` for every `x ∈ X` and `r > 0` is metrically doubling (with constant
`C⁵`, `C` the doubling constant). -/
theorem IsDoubling.isMetricallyDoubling {m : Measure X} (hD : IsDoubling m)
    (hm : ∀ x : X, ∀ r : ℝ, 0 < r →
      0 < m (eball x (ENNReal.ofReal r)) ∧ m (eball x (ENNReal.ofReal r)) < ∞) :
    IsMetricallyDoubling X := by
  obtain ⟨C, hC0, hC⟩ := hD
  refine ⟨C ^ 5, by positivity, fun x r hr ↦ ?_⟩
  obtain ⟨s, hcard, hcov⟩ := exists_finset_cover_of_doubling (K := ENNReal.ofReal C)
    ENNReal.ofReal_ne_top hr (fun y s hs _ ↦ hC y s hs) x
    (fun y ↦ (hm y (r / 8) (by positivity)).1) (hm x (2 * r) (by positivity)).2.ne
  exact ⟨s, natCast_le_pow_five_of_le hC0.le hcard, hcov⟩

/-- **Lemma 9.4 (local)** (lecture notes, p. 51). A locally doubling metric measure space
`(X, d, m)` with `0 < m(B_r(x)) < ∞` for every `x ∈ X` and `r > 0` is locally metrically doubling
(at scale `R`, with constant `(max C(2R) 0)⁵`, `C(2R)` the doubling constant at scale `2R`). -/
theorem IsLocallyDoubling.isLocallyMetricallyDoubling {m : Measure X} (hD : IsLocallyDoubling m)
    (hm : ∀ x : X, ∀ r : ℝ, 0 < r →
      0 < m (eball x (ENNReal.ofReal r)) ∧ m (eball x (ENNReal.ofReal r)) < ∞) :
    IsLocallyMetricallyDoubling X := by
  intro R hR
  obtain ⟨C, hC⟩ := hD (2 * R) (by positivity)
  have hCC : ENNReal.ofReal C = ENNReal.ofReal (max C 0) := by
    rcases le_total C 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
    · rw [max_eq_left h]
  refine ⟨(max C 0) ^ 5, fun x r hr hrR ↦ ?_⟩
  obtain ⟨s, hcard, hcov⟩ := exists_finset_cover_of_doubling (K := ENNReal.ofReal (max C 0))
    ENNReal.ofReal_ne_top hr (fun y s hs hs2 ↦ hCC ▸ hC y s hs (by linarith)) x
    (fun y ↦ (hm y (r / 8) (by positivity)).1) (hm x (2 * r) (by positivity)).2.ne
  exact ⟨s, natCast_le_pow_five_of_le (le_max_right C 0) hcard, hcov⟩

end Covering

end RicciGeometry
