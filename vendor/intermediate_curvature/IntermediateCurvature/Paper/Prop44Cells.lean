module

public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Prop 4.4, cells

**`exists_cells`** (metric/measure only): given a measurable `H` of finite positive measure, a map
`b : X → ℝᵏ` continuous on an open `U ⊇ H` with `‖b‖ ≤ B` on `H`, and scales `0 < ρ ≤ 1` on `H`,
there are finitely many centres `q_j ∈ H` and pairwise disjoint measurable cells
`E_j ⊆ H ∩ b⁻¹ B(b q_j, ρ(q_j)/2)` covering half of `H` in measure, with `∑ ρ(q_j)ᵏ ≤ 20ᵏ (B+1)ᵏ`.

Proof: Vitali (`Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall`, `τ = 4`) for the
balls `B̄(b q, ρ q/10)` in `ℝᵏ`; the selected family is countable (disjoint balls with nonempty
interior); the preimage cells `H ∩ b⁻¹ B(b q', ρ q'/2)` cover `H`; continuity of measure gives a
finite subfamily covering half of `H`; disjointify; the Lebesgue volume of the disjoint balls,
all inside `B̄(0, B + 1)`, bounds `∑ (ρ/10)ᵏ ≤ (B+1)ᵏ`.
-/

@[expose] public section

noncomputable section

open Set Filter Metric MeasureTheory Module
open scoped ENNReal Topology

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Volume packing in `ℝᵏ`: finitely many pairwise disjoint closed balls `B̄(c i, s i)`, `s i ≥ 0`,
contained in `B̄(0, R)`, satisfy `∑ s iᵏ ≤ Rᵏ`. -/
theorem sum_pow_le_of_pairwiseDisjoint_closedBall {k : ℕ} {ι : Type*} (S : Finset ι)
    (c : ι → 𝔼 k) (s : ι → ℝ) (hs : ∀ i ∈ S, 0 ≤ s i) {R : ℝ} (hR : 0 ≤ R)
    (hdisj : (S : Set ι).PairwiseDisjoint fun i ↦ closedBall (c i) (s i))
    (hsub : ∀ i ∈ S, closedBall (c i) (s i) ⊆ closedBall (0 : 𝔼 k) R) :
    ∑ i ∈ S, s i ^ k ≤ R ^ k := by
  set V : ℝ≥0∞ := volume (closedBall (0 : 𝔼 k) 1)
  have hV0 : V ≠ 0 := (measure_closedBall_pos volume (0 : 𝔼 k) one_pos).ne'
  have hVt : V ≠ ⊤ := (isCompact_closedBall (0 : 𝔼 k) 1).measure_lt_top.ne
  have hfin : finrank ℝ (𝔼 k) = k := finrank_euclideanSpace_fin
  have hvol : ∀ x : 𝔼 k, ∀ r : ℝ, 0 ≤ r → volume (closedBall x r) = ENNReal.ofReal (r ^ k) * V :=
    fun x r hr ↦ by rw [Measure.addHaar_closedBall' volume x hr, hfin]
  have key : (∑ i ∈ S, ENNReal.ofReal (s i ^ k)) * V ≤ ENNReal.ofReal (R ^ k) * V := by
    rw [Finset.sum_mul, ← hvol 0 R hR]
    calc ∑ i ∈ S, ENNReal.ofReal (s i ^ k) * V
        = ∑ i ∈ S, volume (closedBall (c i) (s i)) :=
          Finset.sum_congr rfl fun i hi ↦ (hvol (c i) (s i) (hs i hi)).symm
      _ = volume (⋃ i ∈ S, closedBall (c i) (s i)) :=
          (measure_biUnion_finset hdisj fun i _ ↦ measurableSet_closedBall).symm
      _ ≤ volume (closedBall (0 : 𝔼 k) R) := measure_mono (iUnion₂_subset hsub)
  have key' := (ENNReal.mul_le_mul_iff_left hV0 hVt).1 key
  rw [← ENNReal.ofReal_sum_of_nonneg fun i hi ↦ pow_nonneg (hs i hi) k] at key'
  exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hR k)).1 key'

/-- From a countable cover of `H` by measurable subsets of `H`, extract a finite subfamily covering
half of `H` in measure. -/
theorem exists_finset_measure_half {X : Type*} [MeasurableSpace X] (ν : Measure X) {H : Set X}
    (hHν : ν H ≠ ⊤) (hne : ν H ≠ 0) {u : Set X} (hu : u.Countable) (F : X → Set X)
    (hFH : ∀ q, F q ⊆ H) (hcov : H ⊆ ⋃ q ∈ u, F q) :
    ∃ S : Finset X, (S : Set X) ⊆ u ∧ ν H ≤ 2 * ν (⋃ q ∈ S, F q) := by
  classical
  have hHne : H.Nonempty := nonempty_of_measure_ne_zero hne
  have hune : u.Nonempty := by
    obtain ⟨x, hx⟩ := hHne
    obtain ⟨q, hq, -⟩ := mem_iUnion₂.1 (hcov hx)
    exact ⟨q, hq⟩
  obtain ⟨e, rfl⟩ := hu.exists_eq_range hune
  set A : ℕ → Set X := fun N ↦ ⋃ i ∈ Finset.range N, F (e i)
  have hmono : Monotone A := fun N N' hNN' ↦
    biUnion_subset_biUnion_left (by simpa using Finset.range_mono hNN')
  have hUA : (⋃ N, A N) = ⋃ i, F (e i) := by
    ext x
    simp only [A, mem_iUnion, Finset.mem_range]
    exact ⟨fun ⟨_, i, _, hx⟩ ↦ ⟨i, hx⟩, fun ⟨i, hx⟩ ↦ ⟨i + 1, i, Nat.lt_succ_self i, hx⟩⟩
  have hUH : (⋃ i, F (e i)) = H := by
    refine Subset.antisymm (iUnion_subset fun i ↦ hFH _) fun x hx ↦ ?_
    obtain ⟨q, ⟨i, rfl⟩, hxq⟩ := mem_iUnion₂.1 (hcov hx)
    exact mem_iUnion.2 ⟨i, hxq⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := ν) hmono
  rw [hUA, hUH] at hlim
  obtain ⟨N, hN⟩ := (hlim.eventually_const_lt (ENNReal.half_lt_self hne hHν)).exists
  refine ⟨(Finset.range N).image e, by simp, ?_⟩
  have hAN : (⋃ q ∈ (Finset.range N).image e, F q) = A N := by
    ext x; simp [A]
  rw [hAN]
  calc ν H = ν H / 2 + ν H / 2 := (ENNReal.add_halves _).symm
    _ ≤ ν (A N) + ν (A N) := add_le_add hN.le hN.le
    _ = 2 * ν (A N) := (two_mul _).symm

/-- **Cells** (Prop 4.4, P4). -/
theorem exists_cells {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (ν : Measure X) {k : ℕ} {H : Set X} (hH : MeasurableSet H)
    (hHν : ν H ≠ ⊤) (hne : ν H ≠ 0) {b : X → 𝔼 k} {U : Set X} (hU : IsOpen U) (hHU : H ⊆ U)
    (hb : ContinuousOn b U) {ρ : X → ℝ} (hρ : ∀ q ∈ H, 0 < ρ q ∧ ρ q ≤ 1)
    {B : ℝ} (hbH : ∀ q ∈ H, ‖b q‖ ≤ B) :
    ∃ (N : ℕ) (q : Fin N → X) (E : Fin N → Set X), 1 ≤ N ∧ (∀ j, q j ∈ H) ∧
      (∀ j, MeasurableSet (E j)) ∧ Pairwise (Function.onFun Disjoint E) ∧
      (∀ j, E j ⊆ H ∩ b ⁻¹' ball (b (q j)) (ρ (q j) / 2)) ∧ ν H ≤ 2 * ν (⋃ j, E j) ∧
      ∑ j, ρ (q j) ^ k ≤ 20 ^ k * (B + 1) ^ k := by
  classical
  have hHne : H.Nonempty := nonempty_of_measure_ne_zero hne
  have hB : 0 ≤ B := by
    obtain ⟨x, hx⟩ := hHne
    exact (norm_nonneg _).trans (hbH x hx)
  -- Vitali in `ℝᵏ`
  obtain ⟨u, huH, hudisj, hucov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall H b (fun q ↦ ρ q / 10)
      (1 / 10) (fun q hq ↦ by linarith [(hρ q hq).2]) 4 (by norm_num)
  have hucount : u.Countable := hudisj.countable_of_nonempty_interior fun q hq ↦ by
    refine ⟨b q, ?_⟩
    rw [mem_interior]
    exact ⟨ball (b q) (ρ q / 10), ball_subset_closedBall, isOpen_ball,
      mem_ball_self (by linarith [(hρ q (huH hq)).1])⟩
  set F : X → Set X := fun q ↦ H ∩ b ⁻¹' ball (b q) (ρ q / 2) with hFdef
  have hFm : ∀ q, MeasurableSet (F q) := fun q ↦ by
    have hopen := hb.isOpen_inter_preimage hU (isOpen_ball (x := b q) (ε := ρ q / 2))
    have : F q = H ∩ (U ∩ b ⁻¹' ball (b q) (ρ q / 2)) := by
      ext x
      simp only [F, mem_inter_iff]
      exact ⟨fun h ↦ ⟨h.1, hHU h.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
    rw [this]
    exact hH.inter hopen.measurableSet
  have hcov : H ⊆ ⋃ q ∈ u, F q := by
    intro x hx
    obtain ⟨q, hq, hsub⟩ := hucov x hx
    have hρq := hρ q (huH hq)
    have hxb : b x ∈ closedBall (b q) (4 * (ρ q / 10)) :=
      hsub (mem_closedBall_self (by linarith [(hρ x hx).1]))
    refine mem_iUnion₂.2 ⟨q, hq, hx, ?_⟩
    rw [mem_preimage, mem_ball]
    rw [mem_closedBall] at hxb
    linarith [hρq.1]
  obtain ⟨S, hSu, hShalf⟩ :=
    exists_finset_measure_half ν hHν hne hucount F (fun q ↦ inter_subset_left) hcov
  -- disjointify along an enumeration of `S`
  set N := S.card
  set qq : Fin N → X := fun j ↦ (S.equivFin.symm j : X)
  set g : ℕ → Set X := fun i ↦ if h : i < N then F (qq ⟨i, h⟩) else ∅
  set E : Fin N → Set X := fun j ↦ disjointed g j
  have hqqS : ∀ j, qq j ∈ S := fun j ↦ (S.equivFin.symm j).2
  have hUE : (⋃ j, E j) = ⋃ q ∈ S, F q := by
    have h1 : (⋃ j, E j) = ⋃ i, disjointed g i := by
      apply Subset.antisymm
      · exact iUnion_subset fun j ↦ subset_iUnion (fun i ↦ disjointed g i) (j : ℕ)
      · refine iUnion_subset fun i ↦ ?_
        by_cases hi : i < N
        · exact subset_iUnion (fun j : Fin N ↦ E j) ⟨i, hi⟩
        · intro x hx
          have := disjointed_subset g i hx
          simp [g, hi] at this
    rw [h1, iUnion_disjointed]
    ext x
    simp only [mem_iUnion, g]
    constructor
    · rintro ⟨i, hx⟩
      by_cases hi : i < N
      · rw [dite_eq_left hi] at hx
        exact ⟨_, hqqS _, hx⟩
      · rw [dite_eq_right hi] at hx; exact hx.elim
    · rintro ⟨q, hq, hx⟩
      refine ⟨(S.equivFin ⟨q, hq⟩ : ℕ), ?_⟩
      rw [dite_eq_left (S.equivFin ⟨q, hq⟩).2]
      simpa [qq] using hx
  have hNpos : 1 ≤ N := by
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    have hS : S = ∅ := Finset.card_eq_zero.1 h0
    subst hS
    simp at hShalf
    exact hne hShalf
  refine ⟨N, qq, E, hNpos, fun j ↦ huH (hSu (hqqS j)), fun j ↦ ?_, ?_, fun j ↦ ?_, ?_, ?_⟩
  · exact MeasurableSet.disjointed (fun i ↦ by
      by_cases hi : i < N
      · simp only [g, dite_eq_left hi]; exact hFm _
      · simp only [g, dite_eq_right hi]; exact MeasurableSet.empty) _
  · intro i j hij
    exact disjoint_disjointed g (fun h ↦ hij (Fin.ext h))
  · intro x hx
    have := disjointed_subset g j hx
    simpa [g, j.2, F] using this
  · rw [hUE]; exact hShalf
  · -- volume packing
    have hsum : ∑ q ∈ S, (ρ q / 10) ^ k ≤ (B + 1) ^ k := by
      refine sum_pow_le_of_pairwiseDisjoint_closedBall S b (fun q ↦ ρ q / 10)
        (fun q hq ↦ by linarith [(hρ q (huH (hSu hq))).1]) (by linarith)
        (hudisj.subset hSu) fun q hq ↦ ?_
      have hq := huH (hSu hq)
      intro y hy
      rw [mem_closedBall] at hy ⊢
      rw [dist_zero_right]
      have : ‖y‖ ≤ ‖b q‖ + dist y (b q) := by
        rw [dist_eq_norm]; linarith [norm_le_insert' y (b q)]
      linarith [hbH q hq, (hρ q hq).2]
    have hreindex : ∑ j, ρ (qq j) ^ k = ∑ q ∈ S, ρ q ^ k := by
      rw [← Finset.sum_coe_sort S]
      exact Fintype.sum_equiv S.equivFin.symm _ _ fun j ↦ rfl
    rw [hreindex]
    have h10 : ∑ q ∈ S, ρ q ^ k = 10 ^ k * ∑ q ∈ S, (ρ q / 10) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num))]
    rw [h10]
    calc 10 ^ k * ∑ q ∈ S, (ρ q / 10) ^ k ≤ 10 ^ k * (B + 1) ^ k :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ 20 ^ k * (B + 1) ^ k :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
            (by positivity)

end IntermediateCurvature
