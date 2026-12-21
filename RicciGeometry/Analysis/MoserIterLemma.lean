module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.MeanInequalities

/-!
# Real-variable lemmas for Step 5 of Theorem 15.14

* `iter_lemma` (the iteration lemma of the proof of Theorem 15.14, Step 5, lecture notes p. 93):
  if `f ρ ≤ f σ / 2 + A / (σ − ρ)^α` for all `a ≤ ρ < σ < b` and `f` is bounded above on `[a, b)`,
  then `f a ≤ iterConst α · A / (b − a)^α`. The radii are `ρ_i = b − (b − a) τ^i`
  with `τ^α = 3/4`, so that `∑ 2^{-i} (ρ_{i+1} − ρ_i)^{-α} = c^{-α} ∑ (2/3)^i ≤ 3 c^{-α}`.
* `young_half`: Young's inequality `x^{1−t} Z ≤ x / 2 + youngC t · Z^{1/t}` for `0 < t < 1`.
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped Topology

namespace RicciGeometry

/-- The constant of `iter_lemma`: `3 / (1 − (3/4)^{1/α})^α`. -/
def iterConst (α : ℝ) : ℝ := 3 / (1 - (3 / 4 : ℝ) ^ (1 / α)) ^ α

/-- The constant of `young_half`. -/
def youngC (t : ℝ) : ℝ := t * ((2 * (1 - t)) ^ (1 - t)) ^ (1 / t)

/-- **Iteration lemma** (proof of Theorem 15.14, Step 5): see the module docstring. -/
theorem iter_lemma {f : ℝ → ℝ} {a b A α M : ℝ} (hab : a < b) (hA : 0 ≤ A) (hα : 0 < α)
    (hM : ∀ s ∈ Set.Ico a b, f s ≤ M)
    (h : ∀ ρ σ, a ≤ ρ → ρ < σ → σ < b → f ρ ≤ f σ / 2 + A / (σ - ρ) ^ α) :
    f a ≤ iterConst α * A / (b - a) ^ α := by
  set τ : ℝ := (3 / 4 : ℝ) ^ (1 / α) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (one_div_pos.2 hα)
  have hτα : τ ^ α = 3 / 4 := by
    rw [hτ, ← Real.rpow_mul (by norm_num), one_div_mul_cancel hα.ne', Real.rpow_one]
  have hba : 0 < b - a := by linarith
  set c : ℝ := (b - a) * (1 - τ) with hc
  have hc0 : 0 < c := mul_pos hba (by linarith)
  have hcα : 0 < c ^ α := Real.rpow_pos_of_pos hc0 _
  set ρ : ℕ → ℝ := fun i ↦ b - (b - a) * τ ^ i with hρ
  have hρ0 : ρ 0 = a := by simp [hρ]
  have hρa : ∀ i, a ≤ ρ i := fun i ↦ by
    simp only [hρ]
    have := pow_le_one₀ hτ0.le hτ1.le (n := i)
    nlinarith
  have hρb : ∀ i, ρ i < b := fun i ↦ by
    simp only [hρ]
    have := pow_pos hτ0 i
    nlinarith
  have hgap : ∀ i, ρ (i + 1) - ρ i = c * τ ^ i := fun i ↦ by
    simp only [hρ, hc]; rw [pow_succ]; ring
  have hgp : ∀ i, 0 < c * τ ^ i := fun i ↦ mul_pos hc0 (pow_pos hτ0 i)
  have hpowα : ∀ i : ℕ, (τ ^ i) ^ α = (3 / 4) ^ i := fun i ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ0.le, mul_comm, Real.rpow_mul hτ0.le, hτα,
      Real.rpow_natCast]
  have hstep : ∀ i, f (ρ i) ≤ f (ρ (i + 1)) / 2 + A / c ^ α * (4 / 3) ^ i := fun i ↦ by
    have := h (ρ i) (ρ (i + 1)) (hρa i) (by linarith [hgap i, hgp i]) (hρb _)
    rw [hgap i, Real.mul_rpow hc0.le (pow_pos hτ0 i).le, hpowα] at this
    have e : A / (c ^ α * (3 / 4) ^ i) = A / c ^ α * (4 / 3) ^ i := by
      have : (4 / 3 : ℝ) ^ i = 1 / (3 / 4 : ℝ) ^ i := by
        rw [one_div, ← inv_pow]; norm_num
      rw [this]; field_simp
    rw [e] at this
    exact this
  have hchain : ∀ j, f a ≤ (1 / 2) ^ j * f (ρ j) + A / c ^ α * ∑ i ∈ range j, (2 / 3 : ℝ) ^ i := by
    intro j
    induction j with
    | zero => simp [hρ0]
    | succ j ih =>
      refine ih.trans ?_
      have := hstep j
      rw [sum_range_succ, pow_succ]
      have e : (1 / 2 : ℝ) ^ j * (A / c ^ α * (4 / 3) ^ j) = A / c ^ α * (2 / 3) ^ j := by
        rw [show (2 / 3 : ℝ) = 1 / 2 * (4 / 3) by norm_num, mul_pow]; ring
      have h2 : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this h2]
  have hsum : ∀ j, ∑ i ∈ range j, (2 / 3 : ℝ) ^ i ≤ 3 := fun j ↦ by
    rw [geom_sum_eq (by norm_num)]
    have : (0 : ℝ) ≤ (2 / 3) ^ j := by positivity
    rw [div_le_iff_of_neg (by norm_num)]
    linarith
  have hbound : ∀ j, f a ≤ (1 / 2 : ℝ) ^ j * M + A / c ^ α * 3 := fun j ↦ by
    refine (hchain j).trans ?_
    have h1 : (1 / 2 : ℝ) ^ j * f (ρ j) ≤ (1 / 2) ^ j * M :=
      mul_le_mul_of_nonneg_left (hM _ ⟨hρa j, hρb j⟩) (by positivity)
    have h2 : A / c ^ α * ∑ i ∈ range j, (2 / 3 : ℝ) ^ i ≤ A / c ^ α * 3 :=
      mul_le_mul_of_nonneg_left (hsum j) (by positivity)
    linarith
  have hlim : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j * M + A / c ^ α * 3) atTop
      (𝓝 (0 * M + A / c ^ α * 3)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const M).add_const _
  have := ge_of_tendsto' hlim hbound
  rw [zero_mul, zero_add] at this
  refine this.trans (le_of_eq ?_)
  unfold iterConst
  rw [← hτ, hc, Real.mul_rpow hba.le (by linarith)]
  have : 0 < (1 - τ) ^ α := Real.rpow_pos_of_pos (by linarith) _
  have : 0 < (b - a) ^ α := Real.rpow_pos_of_pos hba _
  field_simp

/-- **Young's inequality** in the form needed for Step 5: `x^{1−t} Z ≤ x/2 + youngC t · Z^{1/t}`. -/
theorem young_half {x Z t : ℝ} (hx : 0 ≤ x) (hZ : 0 ≤ Z) (ht0 : 0 < t) (ht1 : t < 1) :
    x ^ (1 - t) * Z ≤ x / 2 + youngC t * Z ^ (1 / t) := by
  set d : ℝ := (2 * (1 - t)) ^ (1 - t) with hd
  have h1t : 0 < 1 - t := by linarith
  have hd0 : 0 < d := by positivity
  have := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - t) (w₂ := t)
    (p₁ := x / (2 * (1 - t))) (p₂ := Z ^ (1 / t) * d ^ (1 / t)) h1t.le ht0.le (by positivity)
    (by positivity) (by ring)
  have e2 : (Z ^ (1 / t) * d ^ (1 / t)) ^ t = Z * d := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hZ, ← Real.rpow_mul hd0.le,
      one_div_mul_cancel ht0.ne', Real.rpow_one, Real.rpow_one]
  have e1 : (x / (2 * (1 - t))) ^ (1 - t) = x ^ (1 - t) / d := by
    rw [Real.div_rpow hx (by positivity)]
  rw [e1, e2] at this
  have e3 : x ^ (1 - t) / d * (Z * d) = x ^ (1 - t) * Z := by field_simp
  rw [e3] at this
  refine this.trans (le_of_eq ?_)
  unfold youngC
  rw [← hd]
  field_simp

end RicciGeometry
