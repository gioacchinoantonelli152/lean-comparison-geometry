module

public import RicciGeometry.Analysis.SobolevMazya
public import Mathlib.MeasureTheory.Integral.Average

/-!
# Dyadic layer cake for Theorem 14.5

Abstract measure-space form. Let `ν` be a finite measure, `y` measurable and bounded above by
`s₀ 2^N`, and suppose the level inequalities
`(s₀ 2^k)^q ν{y ≥ s₀ 2^{k+1}} ≤ E (∫ 1_{s₀ 2^k ≤ y ≤ s₀ 2^{k+1}} g)^q` hold for all `k`.
Then `∫ (y⁺)^q ≤ (2 s₀)^q ν(X) + 8^q E (∫ g)^q`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset Set

namespace RicciGeometry

theorem add_rpow_le_rpow_add_real {q : ℝ} (hq : 1 ≤ q) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ q + b ^ q ≤ (a + b) ^ q := by
  have := NNReal.add_rpow_le_rpow_add ⟨a, ha⟩ ⟨b, hb⟩ hq
  exact_mod_cast this

theorem sum_rpow_le_rpow_sum {q : ℝ} (hq : 1 ≤ q) (N : ℕ) {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k) :
    ∑ k ∈ range N, x k ^ q ≤ (∑ k ∈ range N, x k) ^ q := by
  induction N with
  | zero => simp [Real.zero_rpow (by linarith : q ≠ 0)]
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ]
    have h := add_rpow_le_rpow_add_real hq (a := ∑ k ∈ range N, x k) (b := x N)
      (sum_nonneg fun k _ ↦ hx k) (hx N)
    linarith

theorem integral_max_rpow_le_layer {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] {q : ℝ} (hq : 1 ≤ q) {s₀ : ℝ} (hs₀ : 0 < s₀) {y g : X → ℝ}
    (hy : Measurable y) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hgi : Integrable g ν) {N : ℕ}
    (hyN : ∀ᵐ x ∂ν, y x ≤ s₀ * 2 ^ N) {E : ℝ} (hE : 0 ≤ E)
    (hlev : ∀ k : ℕ, (s₀ * 2 ^ k) ^ q * ν.real {x | s₀ * 2 ^ (k + 1) ≤ y x} ≤
      E * (∫ x, (if s₀ * 2 ^ k ≤ y x ∧ y x ≤ s₀ * 2 ^ (k + 1) then (1 : ℝ) else 0) * g x ∂ν) ^ q) :
    ∫ x, (max (y x) 0) ^ q ∂ν ≤ (2 * s₀) ^ q * ν.real univ + 8 ^ q * E * (∫ x, g x ∂ν) ^ q := by
  have hq0 : 0 < q := by linarith
  set t₀ := 2 * s₀ with ht₀d
  have ht₀ : 0 < t₀ := by positivity
  set z : X → ℝ := fun x ↦ max (y x) 0 with hzd
  have hzm : Measurable z := hy.max measurable_const
  have hz0 : ∀ x, 0 ≤ z x := fun x ↦ le_max_right _ _
  have hzN : ∀ᵐ x ∂ν, z x ≤ t₀ * 2 ^ N := by
    filter_upwards [hyN] with x hx
    refine max_le ?_ (by positivity)
    have h2 : 0 ≤ s₀ * 2 ^ N := by positivity
    rw [ht₀d]; linarith
  have hind : ∀ (s : Set X) (c : ℝ), MeasurableSet s → Integrable (s.indicator fun _ ↦ c) ν :=
    fun s c hs ↦ (integrable_const c).indicator hs
  set Ω : ℕ → Set X := fun k ↦ {x | t₀ * 2 ^ k < z x} with hΩd
  have hΩm : ∀ k, MeasurableSet (Ω k) := fun k ↦ measurableSet_lt measurable_const hzm
  set Ω₀ : Set X := {x | 0 < z x} with hΩ₀d
  have hΩ₀m : MeasurableSet Ω₀ := measurableSet_lt measurable_const hzm
  have hzqi : Integrable (fun x ↦ z x ^ q) ν := by
    have hb : ∀ᵐ x ∂ν, ‖z x ^ q‖ ≤ (t₀ * 2 ^ N) ^ q := by
      filter_upwards [hzN] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hz0 x) _)]
      exact Real.rpow_le_rpow (hz0 x) hx hq0.le
    exact (integrable_const ((t₀ * 2 ^ N) ^ q)).mono' (hzm.pow_const q).aestronglyMeasurable hb
  have hlayer : ∫ x, z x ^ q ∂ν ≤
      ν.real Ω₀ * t₀ ^ q + ∑ k ∈ range N, ν.real (Ω k) * (t₀ * 2 ^ (k + 1)) ^ q := by
    have hpt : ∀ᵐ x ∂ν, z x ^ q ≤ Ω₀.indicator (fun _ ↦ t₀ ^ q) x +
        ∑ k ∈ range N, (Ω k).indicator (fun _ ↦ (t₀ * 2 ^ (k + 1)) ^ q) x := by
      filter_upwards [hzN] with x hx
      have h := rpow_le_layer hq0 ht₀ (hz0 x) hx
      simpa only [Set.indicator_apply, hΩd, hΩ₀d, Set.mem_setOf_eq] using h
    have hint : Integrable (fun x ↦ Ω₀.indicator (fun _ ↦ t₀ ^ q) x +
        ∑ k ∈ range N, (Ω k).indicator (fun _ ↦ (t₀ * 2 ^ (k + 1)) ^ q) x) ν :=
      (hind _ _ hΩ₀m).add (integrable_finsetSum _ fun k _ ↦ hind _ _ (hΩm k))
    refine (integral_mono_ae hzqi hint hpt).trans (le_of_eq ?_)
    rw [integral_add (hind _ _ hΩ₀m) (integrable_finsetSum _ fun k _ ↦ hind _ _ (hΩm k)),
      integral_indicator_const _ hΩ₀m, integral_finsetSum _ fun k _ ↦ hind _ _ (hΩm k)]
    simp only [integral_indicator_const _ (hΩm _), smul_eq_mul]
  -- the gradient pieces
  set ind : ℕ → X → ℝ := fun k x ↦
    if s₀ * 2 ^ k ≤ y x ∧ y x ≤ s₀ * 2 ^ (k + 1) then 1 else 0 with hindd
  have hindm : ∀ k, Measurable (ind k) := fun k ↦
    Measurable.ite ((measurableSet_le measurable_const hy).inter
      (measurableSet_le hy measurable_const)) measurable_const measurable_const
  have hind01 : ∀ k x, 0 ≤ ind k x ∧ ind k x ≤ 1 := fun k x ↦ by
    simp only [hindd]; split_ifs <;> norm_num
  have hIi : ∀ k, Integrable (fun x ↦ ind k x * g x) ν := fun k ↦
    hgi.mono' ((hindm k).mul hg).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hind01 k x).1 (hg0 x))]
        exact mul_le_of_le_one_left (hg0 x) (hind01 k x).2)
  set I : ℕ → ℝ := fun k ↦ ∫ x, ind k x * g x ∂ν with hId
  have hI0 : ∀ k, 0 ≤ I k := fun k ↦
    integral_nonneg fun x ↦ mul_nonneg (hind01 k x).1 (hg0 x)
  have hsumI : ∑ k ∈ range N, I k ≤ 2 * ∫ x, g x ∂ν := by
    rw [hId, ← integral_finsetSum _ fun k _ ↦ hIi k, ← integral_const_mul]
    refine integral_mono (integrable_finsetSum _ fun k _ ↦ hIi k) (hgi.const_mul 2) fun x ↦ ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_indicator_le_two hs₀ N (y x)) (hg0 x)
  -- each level
  have hterm : ∀ k ∈ range N, ν.real (Ω k) * (t₀ * 2 ^ (k + 1)) ^ q ≤ 4 ^ q * E * I k ^ q := by
    intro k _
    have hsub : Ω k ⊆ {x | s₀ * 2 ^ (k + 1) ≤ y x} := by
      intro x hx
      have h1 : t₀ * 2 ^ k < z x := hx
      have h2 : t₀ * 2 ^ k = s₀ * 2 ^ (k + 1) := by rw [ht₀d, pow_succ]; ring
      have h3 : 0 < y x := by
        by_contra hneg
        push Not at hneg
        have : z x = 0 := by simp [hzd, hneg]
        have : 0 < t₀ * 2 ^ k := by positivity
        linarith
      have : z x = y x := by simp [hzd, h3.le]
      show s₀ * 2 ^ (k + 1) ≤ y x
      linarith
    have h4 : (t₀ * 2 ^ (k + 1)) ^ q = 4 ^ q * (s₀ * 2 ^ k) ^ q := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      congr 1; rw [ht₀d, pow_succ]; ring
    have h5 := hlev k
    have h6 : ν.real (Ω k) ≤ ν.real {x | s₀ * 2 ^ (k + 1) ≤ y x} :=
      measureReal_mono hsub (measure_ne_top _ _)
    have h7 : 0 ≤ (s₀ * 2 ^ k) ^ q := Real.rpow_nonneg (by positivity) _
    have h8 : 0 ≤ (4 : ℝ) ^ q := Real.rpow_nonneg (by norm_num) _
    calc ν.real (Ω k) * (t₀ * 2 ^ (k + 1)) ^ q
        = 4 ^ q * ((s₀ * 2 ^ k) ^ q * ν.real (Ω k)) := by rw [h4]; ring
      _ ≤ 4 ^ q * ((s₀ * 2 ^ k) ^ q * ν.real {x | s₀ * 2 ^ (k + 1) ≤ y x}) := by gcongr
      _ ≤ 4 ^ q * (E * I k ^ q) := by gcongr
      _ = 4 ^ q * E * I k ^ q := by ring
  have hsum : ∑ k ∈ range N, ν.real (Ω k) * (t₀ * 2 ^ (k + 1)) ^ q ≤
      8 ^ q * E * (∫ x, g x ∂ν) ^ q := by
    refine (sum_le_sum hterm).trans ?_
    rw [← mul_sum]
    have h1 := sum_rpow_le_rpow_sum hq N hI0
    have h2 : (∑ k ∈ range N, I k) ^ q ≤ (2 * ∫ x, g x ∂ν) ^ q :=
      Real.rpow_le_rpow (sum_nonneg fun k _ ↦ hI0 k) hsumI hq0.le
    have h3 : (8 : ℝ) ^ q = 4 ^ q * 2 ^ q := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have hG0 : 0 ≤ ∫ x, g x ∂ν := integral_nonneg hg0
    have h4 : 0 ≤ (4 : ℝ) ^ q * E := mul_nonneg (Real.rpow_nonneg (by norm_num) _) hE
    calc 4 ^ q * E * ∑ k ∈ range N, I k ^ q ≤ 4 ^ q * E * (2 * ∫ x, g x ∂ν) ^ q :=
          mul_le_mul_of_nonneg_left (h1.trans h2) h4
      _ = 8 ^ q * E * (∫ x, g x ∂ν) ^ q := by
          rw [Real.mul_rpow (by norm_num) hG0, h3]; ring
  have hΩ₀ : ν.real Ω₀ ≤ ν.real univ := measureReal_mono (subset_univ _) (measure_ne_top _ _)
  have ht0q : 0 ≤ t₀ ^ q := Real.rpow_nonneg ht₀.le _
  calc ∫ x, z x ^ q ∂ν ≤ _ := hlayer
    _ ≤ t₀ ^ q * ν.real univ + 8 ^ q * E * (∫ x, g x ∂ν) ^ q := by
        have := mul_le_mul_of_nonneg_right hΩ₀ ht0q
        linarith
    _ = _ := by ring

end RicciGeometry
