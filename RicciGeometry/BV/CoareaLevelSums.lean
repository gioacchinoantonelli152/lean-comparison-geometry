module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Level sums for the coarea formula, "≤" half

Elementary facts used to approximate `f` by `-κ + (1/κ) Σ_j χ_{f > t_j}` (`κ = m + 1`):

* `exists_mem_Ioc_mul_le`: for any `g : ℝ → [0, ∞]` and an interval `(p, p + w]` there is `t` in it with
  `w g(t) ≤ ∫_{(p, p+w]} g + ρ` (no measurability of `g`, no finiteness);
* `exists_levels_sum_le`: choose such `t_j` in the consecutive intervals `(a + j w, a + j w + w]`, `j < N`, so that
  `Σ_{j<N} w g(t_j) ≤ ∫ g + N ρ`;
* `abs_levelSum_sub_le`: for `t_j ∈ (-κ + j/κ, -κ + (j+1)/κ]` and `N = 2 κ²`, the function
  `y ↦ -κ + (1/κ) #{j < N | t_j < y}` is within `1/κ` of `y` for `|y| ≤ κ` and within `1/κ + |y|` always.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Finset
open scoped ENNReal

namespace RicciGeometry

/-- On an interval `(p, p + w]` some `t` has `w g(t) ≤ ∫_{(p,p+w]} g + ρ`. -/
theorem exists_mem_Ioc_mul_le (g : ℝ → ℝ≥0∞) {p w ρ : ℝ} (hw : 0 < w) (hρ : 0 < ρ) :
    ∃ t ∈ Ioc p (p + w), ENNReal.ofReal w * g t ≤ (∫⁻ x in Ioc p (p + w), g x) + ENNReal.ofReal ρ := by
  by_contra h
  simp only [not_exists, not_and, not_le] at h
  set S := ∫⁻ x in Ioc p (p + w), g x with hSdef
  have hmem : p + w ∈ Ioc p (p + w) := ⟨by linarith, le_rfl⟩
  have hS : S ≠ ⊤ := by
    intro hS
    have := h _ hmem
    rw [hS, top_add] at this
    exact not_top_lt this
  have h1 : ∫⁻ x in Ioc p (p + w), (S + ENNReal.ofReal ρ) ≤
      ∫⁻ x in Ioc p (p + w), ENNReal.ofReal w * g x :=
    setLIntegral_mono' measurableSet_Ioc fun x hx ↦ (h x hx).le
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc,
    add_sub_cancel_left, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
  rw [← hSdef, mul_comm _ (ENNReal.ofReal w), mul_add] at h1
  have hwS : ENNReal.ofReal w * S ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS
  have h2 : ENNReal.ofReal w * S + ENNReal.ofReal w * ENNReal.ofReal ρ ≤ ENNReal.ofReal w * S + 0 :=
    h1.trans_eq (add_zero _).symm
  have h3 := (ENNReal.add_le_add_iff_left hwS).1 h2
  have h4 : ENNReal.ofReal w * ENNReal.ofReal ρ = 0 := le_antisymm h3 bot_le
  rw [mul_eq_zero, ENNReal.ofReal_eq_zero, ENNReal.ofReal_eq_zero] at h4
  rcases h4 with h4 | h4 <;> linarith

/-- Levels `t_j ∈ (a + j w, a + j w + w]` with `Σ_{j<N} w g(t_j) ≤ ∫ g + N ρ`. -/
theorem exists_levels_sum_le (g : ℝ → ℝ≥0∞) {a w ρ : ℝ} (hw : 0 < w) (hρ : 0 < ρ) (N : ℕ) :
    ∃ t : ℕ → ℝ, (∀ j : ℕ, t j ∈ Ioc (a + j * w) (a + j * w + w)) ∧
      ∑ j ∈ range N, ENNReal.ofReal w * g (t j) ≤ (∫⁻ x, g x) + N * ENNReal.ofReal ρ := by
  choose t ht hle using fun j : ℕ ↦ exists_mem_Ioc_mul_le g (p := a + j * w) hw hρ
  refine ⟨t, ht, ?_⟩
  refine (Finset.sum_le_sum fun j _ ↦ hle j).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  gcongr
  rw [← lintegral_biUnion_finset (s := range N) (t := fun j : ℕ ↦ Ioc (a + j * w) (a + j * w + w))]
  · exact setLIntegral_le_lintegral _ _
  · intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with h | h
    · have : ((i : ℝ) + 1) ≤ j := by exact_mod_cast h
      nlinarith [hxi.2, hxj.1]
    · have : ((j : ℝ) + 1) ≤ i := by exact_mod_cast h
      nlinarith [hxi.1, hxj.2]
  · intro j _; exact measurableSet_Ioc

/-- Counting estimate for the level sums. -/
theorem abs_levelSum_sub_le (m : ℕ) (t : ℕ → ℝ)
    (ht : ∀ j : ℕ, t j ∈ Ioc (-((m : ℝ) + 1) + j * (1 / ((m : ℝ) + 1)))
      (-((m : ℝ) + 1) + j * (1 / ((m : ℝ) + 1)) + 1 / ((m : ℝ) + 1))) (y : ℝ) :
    |-((m : ℝ) + 1) + ∑ j ∈ range (2 * (m + 1) ^ 2), 1 / ((m : ℝ) + 1) * (if t j < y then 1 else 0) - y|
        ≤ 1 / ((m : ℝ) + 1) + |y| ∧
      (|y| ≤ (m : ℝ) + 1 →
        |-((m : ℝ) + 1) + ∑ j ∈ range (2 * (m + 1) ^ 2),
          1 / ((m : ℝ) + 1) * (if t j < y then 1 else 0) - y| ≤ 1 / ((m : ℝ) + 1)) := by
  set κ : ℝ := (m : ℝ) + 1 with hκ
  have hκ0 : 0 < κ := by positivity
  have hN : ((2 * (m + 1) ^ 2 : ℕ) : ℝ) = 2 * κ ^ 2 := by push_cast; ring
  have hinv : 0 < 1 / κ := by positivity
  have hjk : ∀ j : ℕ, (j : ℝ) = κ * (j * (1 / κ)) := fun j ↦ by field_simp
  rw [← Finset.mul_sum]
  by_cases hlo : y ≤ -κ
  · have h0 : ∑ j ∈ range (2 * (m + 1) ^ 2), (if t j < y then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h1 := (ht j).1
      have : (0 : ℝ) ≤ j * (1 / κ) := by positivity
      simp only [if_neg (show ¬ t j < y by linarith)]
    rw [h0, mul_zero, add_zero]
    refine ⟨?_, fun h ↦ ?_⟩
    · rw [abs_le]; constructor <;> cases abs_cases y <;> linarith [abs_nonneg y]
    · have : y = -κ := by
        have := (abs_le.1 h).1
        linarith
      rw [this]; simp; positivity
  by_cases hhi : κ < y
  · have h0 : ∑ j ∈ range (2 * (m + 1) ^ 2), (if t j < y then (1 : ℝ) else 0) =
        2 * κ ^ 2 := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ))]
      · simp [hN]
      · intro j hj
        have hj' : (j : ℝ) + 1 ≤ 2 * κ ^ 2 := by
          rw [← hN]; exact_mod_cast Finset.mem_range.1 hj
        have h1 := (ht j).2
        have h2 : (j : ℝ) * (1 / κ) + 1 / κ ≤ 2 * κ := by
          have : ((j : ℝ) + 1) * (1 / κ) ≤ 2 * κ ^ 2 * (1 / κ) :=
            mul_le_mul_of_nonneg_right hj' hinv.le
          have e : 2 * κ ^ 2 * (1 / κ) = 2 * κ := by field_simp
          linarith
        simp only [if_pos (show t j < y by linarith)]
    rw [h0]
    have e : 1 / κ * (2 * κ ^ 2) = 2 * κ := by field_simp
    rw [e]
    refine ⟨?_, fun h ↦ absurd (abs_le.1 h).2 (by linarith)⟩
    rw [show -κ + 2 * κ - y = κ - y by ring, abs_of_neg (by linarith)]
    cases abs_cases y <;> linarith
  · rw [not_le] at hlo
    rw [not_lt] at hhi
    have hr0 : 0 < κ * (y + κ) := by nlinarith
    have hrN : κ * (y + κ) ≤ 2 * κ ^ 2 := by nlinarith
    set C := (range (2 * (m + 1) ^ 2)).filter (fun j ↦ t j < y) with hC
    have hsum : ∑ j ∈ range (2 * (m + 1) ^ 2), (if t j < y then (1 : ℝ) else 0) = C.card := by
      rw [hC, Finset.sum_boole]
    have hup : C ⊆ range ⌈κ * (y + κ)⌉₊ := by
      intro j hj
      rw [hC, Finset.mem_filter] at hj
      rw [Finset.mem_range, Nat.lt_ceil]
      have h1 := (ht j).1
      have h2 : (j : ℝ) * (1 / κ) < y + κ := by linarith [hj.2]
      rw [hjk j]
      exact mul_lt_mul_of_pos_left h2 hκ0
    have hdown : range ⌈κ * (y + κ) - 1⌉₊ ⊆ C := by
      intro j hj
      rw [Finset.mem_range, Nat.lt_ceil] at hj
      have hjN : j ∈ range (2 * (m + 1) ^ 2) := by
        rw [Finset.mem_range]
        have : (j : ℝ) < ((2 * (m + 1) ^ 2 : ℕ) : ℝ) := by rw [hN]; linarith
        exact_mod_cast this
      rw [hC, Finset.mem_filter]
      refine ⟨hjN, ?_⟩
      have h1 := (ht j).2
      have h2 : ((j : ℝ) + 1) * (1 / κ) < y + κ := by
        have : ((j : ℝ) + 1) < κ * (y + κ) := by linarith
        have h3 := mul_lt_mul_of_pos_right this hinv
        have e : κ * (y + κ) * (1 / κ) = y + κ := by field_simp
        linarith
      linarith
    have hc1 : (C.card : ℝ) < κ * (y + κ) + 1 :=
      (Nat.cast_le.2 ((Finset.card_le_card hup).trans_eq (Finset.card_range _))).trans_lt
        (Nat.ceil_lt_add_one hr0.le)
    have hc2 : κ * (y + κ) - 1 ≤ C.card :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by simpa using Finset.card_le_card hdown))
    have key : -κ + 1 / κ * (C.card : ℝ) - y = ((C.card : ℝ) - κ * (y + κ)) / κ := by
      field_simp; ring
    have hmid : |-κ + 1 / κ * (C.card : ℝ) - y| ≤ 1 / κ := by
      rw [key, abs_div, abs_of_pos hκ0]
      refine div_le_div_of_nonneg_right ?_ hκ0.le
      rw [abs_le]; constructor <;> linarith
    rw [hsum]
    exact ⟨hmid.trans (by linarith [abs_nonneg y]), fun _ ↦ hmid⟩

end RicciGeometry
