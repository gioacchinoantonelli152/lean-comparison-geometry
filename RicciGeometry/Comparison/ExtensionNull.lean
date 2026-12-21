module

public import RicciGeometry.Comparison.ExtensionCount
public import RicciGeometry.Comparison.ExtensionNullAux
public import RicciGeometry.Comparison.TangentConeDimensionEuclid
public import RicciGeometry.Measure.HausdorffContent

/-!
# The exceptional set of approximate extendability is `μH[s]`-null

Cheeger-Colding I, Prop 3.2; De Philippis-Gigli, Lemma 3.4 and Prop 3.5 (Step 3 with the corrected
constant `2^{-i} ≤ ε ε'/2`). For `IsRicciLimit n X o` with `n ≥ 2` and real `s > n - 1`:

* `hausdorffContent_deepNoExtSet_le`: `H^s_∞(deepNoExtSet o a b η τ) ≤ K τ^{-n} η^{1-n} (2 τ η)^s`;
* `hausdorffMeasure_extNullLimsup_eq_zero`: `μH[s] (extNullLimsup o a b τ) = 0`;
* `hausdorffMeasure_nonApproxExtendable_eq_zero`:
  `μH[s] {z | z ≠ o ∧ ¬ IsApproxExtendable o z} = 0`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal Topology

universe u w

namespace RicciGeometry

open IntermediateCurvature

/-- **Content bound.** A maximal `τ η`-separated subset of `deepNoExtSet` is finite by the count of
`card_le_of_separated_deepNoExtSet`, and the closed `τ η`-balls around it cover. -/
theorem hausdorffContent_deepNoExtSet_le (n : ℕ) (hn : 2 ≤ n) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) {s : ℝ} (hs : 0 ≤ s) :
    ∃ K : ℝ, ∀ {X : Type w} [MetricSpace X] [ProperSpace X] (o : X),
      IsRicciLimit.{u, w} n X o → ∀ η τ : ℝ, 0 < η → η ≤ a / 4 → 0 < τ → τ ≤ 1 →
        hausdorffContent X s (deepNoExtSet o a b η τ) ≤
          ENNReal.ofReal (K / (τ ^ n * η ^ (n - 1)) * (2 * τ * η) ^ s) := by
  obtain ⟨K, hK⟩ := card_le_of_separated_deepNoExtSet.{u, w} n hn ha hab
  refine ⟨K, fun {X} _ _ o h η τ hη hηa hτ hτ1 ↦ ?_⟩
  have hτη : 0 < τ * η := mul_pos hτ hη
  have hp : 0 < τ ^ n * η ^ (n - 1) := by positivity
  obtain ⟨S, hSA, hSsep, hcov⟩ := exists_finset_separated_cover' (deepNoExtSet o a b η τ) hτη.le
    (K / (τ ^ n * η ^ (n - 1))) (fun F hF hsep ↦
      (le_div_iff₀ hp).2 (hK o h η τ hη hηa hτ hτ1 F hF fun y hy y' hy' hne ↦
        (hsep y hy y' hy' hne).le))
  have hg : 0 ≤ (2 * τ * η) ^ s := by positivity
  have hball : ∀ y : X, hausdorffContent X s (closedBall y (τ * η)) ≤
      ENNReal.ofReal ((2 * τ * η) ^ s) := fun y ↦ by
    refine (hausdorffContent_le_gauge s _).trans ?_
    have : Metric.ediam (closedBall y (τ * η)) ≤ ENNReal.ofReal (2 * τ * η) :=
      Metric.ediam_le_of_forall_dist_le fun x hx x' hx' ↦ by
        have := dist_triangle_right x x' y
        rw [mem_closedBall] at hx hx'
        linarith
    calc Metric.ediam (closedBall y (τ * η)) ^ s ≤ ENNReal.ofReal (2 * τ * η) ^ s :=
          ENNReal.rpow_le_rpow this hs
      _ = _ := ENNReal.ofReal_rpow_of_nonneg (by positivity) hs
  calc hausdorffContent X s (deepNoExtSet o a b η τ)
      ≤ hausdorffContent X s (⋃ y ∈ S, closedBall y (τ * η)) := hausdorffContent_mono s hcov
    _ ≤ ∑ y ∈ S, hausdorffContent X s (closedBall y (τ * η)) := measure_biUnion_finset_le _ _
    _ ≤ S.card • ENNReal.ofReal ((2 * τ * η) ^ s) :=
        Finset.sum_le_card_nsmul _ _ _ fun y _ ↦ hball y
    _ = ENNReal.ofReal (S.card * (2 * τ * η) ^ s) := by
        rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).2 (hK o h η τ hη hηa hτ hτ1 S hSA
          fun y hy y' hy' hne ↦ (hSsep y hy y' hy' hne).le)) hg

/-- `((1/2)^k)^s / ((1/2)^k)^(n-1) = q^k` with `q = (1/2)^s / (1/2)^(n-1)`. -/
theorem half_pow_ratio (s : ℝ) (n k : ℕ) :
    (((1 / 2 : ℝ) ^ k) ^ s) / ((1 / 2 : ℝ) ^ k) ^ (n - 1) =
      ((1 / 2 : ℝ) ^ s / (1 / 2 : ℝ) ^ (n - 1)) ^ k := by
  rw [← Real.rpow_pow_comm (by norm_num) s k, pow_right_comm]
  exact (div_pow ((1 / 2 : ℝ) ^ s) ((1 / 2 : ℝ) ^ (n - 1)) k).symm

/-- **`μH[s] L_τ = 0`** (De Philippis-Gigli, Lemma 3.4, with `H^s_∞`). -/
theorem hausdorffMeasure_extNullLimsup_eq_zero (n : ℕ) (hn : 2 ≤ n) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) {s : ℝ} (hs : (n : ℝ) - 1 < s) {X : Type w} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] (o : X) (h : IsRicciLimit.{u, w} n X o) {τ : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) : μH[s] (extNullLimsup o a b τ) = 0 := by
  have hs0 : 0 ≤ s := by
    have : (1 : ℝ) ≤ n - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    linarith
  rw [← hausdorffContent_eq_zero_iff hs0]
  obtain ⟨K, hK⟩ := hausdorffContent_deepNoExtSet_le.{u, w} n hn ha hab hs0
  obtain ⟨j₀, hj₀⟩ := exists_pow_lt_of_lt_one (show 0 < a / 4 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  set q : ℝ := (1 / 2 : ℝ) ^ s / (1 / 2 : ℝ) ^ (n - 1) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    rw [hq, div_lt_one (by positivity)]
    have h1 : (((n - 1 : ℕ) : ℝ)) < s := by
      rw [Nat.cast_sub (by omega)]; simpa using hs
    have := Real.rpow_lt_rpow_of_exponent_gt (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num) h1
    rwa [Real.rpow_natCast] at this
  set c : ℝ := max (K * (2 * τ) ^ s / τ ^ n) 0 with hc
  have hc0 : 0 ≤ c := le_max_right _ _
  -- the content of the `k`-th deep set
  have hD : ∀ k : ℕ, j₀ ≤ k → hausdorffContent X s (deepNoExtSet o a b ((1 / 2 : ℝ) ^ k) τ) ≤
      ENNReal.ofReal (c * q ^ k) := by
    intro k hk
    have hη0 : 0 < (1 / 2 : ℝ) ^ k := by positivity
    have hηa : (1 / 2 : ℝ) ^ k ≤ a / 4 :=
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans hj₀.le)
    refine (hK o h _ τ hη0 hηa hτ hτ1).trans (ENNReal.ofReal_le_ofReal ?_)
    have e : K / (τ ^ n * ((1 / 2 : ℝ) ^ k) ^ (n - 1)) * (2 * τ * (1 / 2 : ℝ) ^ k) ^ s =
        (K * (2 * τ) ^ s / τ ^ n) * q ^ k := by
      rw [← half_pow_ratio s n k, Real.mul_rpow (by positivity) hη0.le]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hbound : ∀ J : ℕ, j₀ ≤ J → hausdorffContent X s (extNullLimsup o a b τ) ≤
      ENNReal.ofReal (c * q ^ J / (1 - q)) := by
    intro J hJ
    have hsub : extNullLimsup o a b τ ⊆ ⋃ m : ℕ, deepNoExtSet o a b ((1 / 2 : ℝ) ^ (J + m)) τ := by
      intro z hz
      obtain ⟨k, hk, hzk⟩ := mem_extNullLimsup.1 hz J
      exact mem_iUnion.2 ⟨k - J, by rwa [Nat.add_sub_of_le hk]⟩
    have hsum : HasSum (fun m : ℕ ↦ c * q ^ J * q ^ m) (c * q ^ J / (1 - q)) := by
      have := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (c * q ^ J)
      rwa [← div_eq_mul_inv] at this
    calc hausdorffContent X s (extNullLimsup o a b τ)
        ≤ hausdorffContent X s (⋃ m : ℕ, deepNoExtSet o a b ((1 / 2 : ℝ) ^ (J + m)) τ) :=
          hausdorffContent_mono s hsub
      _ ≤ ∑' m : ℕ, hausdorffContent X s (deepNoExtSet o a b ((1 / 2 : ℝ) ^ (J + m)) τ) :=
          measure_iUnion_le _
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (c * q ^ J * q ^ m) :=
          tsum_le_tsum fun m ↦ by
            refine (hD (J + m) (by omega)).trans (le_of_eq ?_)
            rw [pow_add]; ring_nf
      _ = ENNReal.ofReal (c * q ^ J / (1 - q)) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsum.summable, hsum.tsum_eq]
  have hlim : Tendsto (fun J : ℕ ↦ ENNReal.ofReal (c * q ^ J / (1 - q))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun J : ℕ ↦ c * q ^ J / (1 - q)) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul c).div_const (1 - q)
      simpa using this
    simpa using ENNReal.tendsto_ofReal h0
  exact le_antisymm (ge_of_tendsto hlim
    (eventually_atTop.2 ⟨j₀, fun J hJ ↦ hbound J hJ⟩)) bot_le

/-- **The exceptional set is null.** For `IsRicciLimit n X o`, `n ≥ 2` and `s > n - 1`, the points
`z ≠ o` that are not approximately extendable from `o` form a `μH[s]`-null set. -/
theorem hausdorffMeasure_nonApproxExtendable_eq_zero (n : ℕ) (hn : 2 ≤ n) {s : ℝ}
    (hs : (n : ℝ) - 1 < s) {X : Type w} [MetricSpace X] [ProperSpace X] [MeasurableSpace X]
    [BorelSpace X] (o : X) (h : IsRicciLimit.{u, w} n X o) :
    μH[s] {z : X | z ≠ o ∧ ¬ IsApproxExtendable o z} = 0 := by
  have hX : IsGeodesicSpace X := h.isGeodesicSpace
  refine measure_mono_null (t := ⋃ m : ℕ, ⋃ i : ℕ, extNullLimsup o (1 / ((m : ℝ) + 2))
    ((m : ℝ) + 2) ((1 / 2 : ℝ) ^ i)) ?_ (measure_iUnion_null fun m ↦ measure_iUnion_null fun i ↦ ?_)
  · rintro z ⟨hzo, hna⟩
    have hd : 0 < dist o z := dist_pos.2 hzo.symm
    obtain ⟨m, hm⟩ := exists_nat_gt (max (2 / dist o z) (dist o z + 1))
    have hm1 := (le_max_left _ _).trans_lt hm
    have hm2 := (le_max_right _ _).trans_lt hm
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    by_contra hz
    refine hna (isApproxExtendable_of_not_mem hX (a := 1 / ((m : ℝ) + 2)) (b := (m : ℝ) + 2)
      (by positivity) ?_ ?_
      (fun hh ↦ hz (mem_iUnion.2 ⟨m, hh⟩)))
    · rw [div_lt_iff₀ hd] at hm1
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith
    · have : 1 / ((m : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
  · have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have ha : 0 < 1 / ((m : ℝ) + 2) := by positivity
    refine hausdorffMeasure_extNullLimsup_eq_zero.{u, w} n hn ha ?_ hs o h (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num))
    rw [div_lt_iff₀ (by positivity)]
    nlinarith

end RicciGeometry
