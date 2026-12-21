module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# The geometric sum of the Hedberg estimate

Pure real analysis. For the radii `s_i = (3/4)^i s₀` and `n ≥ 2` we bound
`∑ᵢ min (a sᵢ) (b / sᵢ^(n-1)) ≤ 8 a (b/a)^(1/n)` (in `[0, ∞]`): the terms with `sᵢ` below the cut-off
`ρ = (b/a)^(1/n)` form the head, the others the tail.
-/

@[expose] public section

noncomputable section

open Filter
open scoped ENNReal Topology

namespace RicciGeometry

/-- `∑_{i<N} (4/3)^i = 3 (4/3)^N - 3`. -/
theorem sum_range_four_thirds (N : ℕ) :
    ∑ i ∈ Finset.range N, (4 / 3 : ℝ) ^ i = 3 * (4 / 3 : ℝ) ^ N - 3 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- The pure geometric estimate: `∑ᵢ min(xᵢ, 1/xᵢ) ≤ 8` for `xᵢ = (3/4)^i σ`. -/
theorem tsum_ofReal_min_geom_le {σ : ℝ} (hσ : 0 < σ) :
    ∑' i : ℕ, ENNReal.ofReal (min ((3 / 4 : ℝ) ^ i * σ) (1 / ((3 / 4 : ℝ) ^ i * σ))) ≤
      ENNReal.ofReal 8 := by
  set F : ℕ → ℝ≥0∞ := fun i ↦
    ENNReal.ofReal (min ((3 / 4 : ℝ) ^ i * σ) (1 / ((3 / 4 : ℝ) ^ i * σ))) with hF
  have hex : ∃ N : ℕ, (3 / 4 : ℝ) ^ N * σ ≤ 1 := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num)
      (by norm_num)).mul_const σ
    rw [zero_mul] at this
    exact (this.eventually (ge_mem_nhds (zero_lt_one' ℝ))).exists
  classical
  set N := Nat.find hex with hN
  have hN1 : (3 / 4 : ℝ) ^ N * σ ≤ 1 := Nat.find_spec hex
  have hN2 : ∀ i < N, 1 < (3 / 4 : ℝ) ^ i * σ := fun i hi ↦ not_le.1 (Nat.find_min hex hi)
  rw [← Summable.sum_add_tsum_nat_add' (f := F) (k := N) (CompleteLattice.summable)]
  have hhead : ∑' i, F (i + N) ≤ ENNReal.ofReal 4 := by
    have h1 : ∀ i, F (i + N) ≤ ENNReal.ofReal ((3 / 4 : ℝ) ^ i) := fun i ↦ by
      apply ENNReal.ofReal_le_ofReal
      refine (min_le_left _ _).trans ?_
      calc (3 / 4 : ℝ) ^ (i + N) * σ = (3 / 4) ^ i * ((3 / 4) ^ N * σ) := by ring
        _ ≤ (3 / 4) ^ i * 1 := by gcongr
        _ = _ := mul_one _
    refine (tsum_le_tsum h1).trans ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)),
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    apply le_of_eq; norm_num
  have htail : ∑ i ∈ Finset.range N, F i ≤ ENNReal.ofReal 4 := by
    have h1 : ∀ i ∈ Finset.range N, F i ≤ ENNReal.ofReal ((4 / 3 : ℝ) ^ i / σ) := fun i hi ↦ by
      apply ENNReal.ofReal_le_ofReal
      refine (min_le_right _ _).trans (le_of_eq ?_)
      rw [one_div, mul_inv, ← inv_pow]; norm_num; ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hd : ∀ i : ℕ, (4 / 3 : ℝ) ^ i / σ = (4 / 3) ^ i * σ⁻¹ := fun i ↦ div_eq_mul_inv _ _
    simp only [hd]
    rw [← Finset.sum_mul, sum_range_four_thirds, ← div_eq_mul_inv, div_le_iff₀ hσ]
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0]; norm_num; linarith
    · obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      have hM' := hN2 M (by omega)
      have hc : (4 / 3 : ℝ) ^ M * (3 / 4) ^ M = 1 := by rw [← mul_pow]; norm_num
      have : (4 / 3 : ℝ) ^ M < σ := by
        have h4 : (0 : ℝ) < (4 / 3) ^ M := by positivity
        nlinarith
      rw [hM, pow_succ]; nlinarith
  calc _ ≤ ENNReal.ofReal 4 + ENNReal.ofReal 4 := add_le_add htail hhead
    _ = ENNReal.ofReal 8 := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-- **The optimised geometric sum.** If `f i ≤ min (a sᵢ) (b / sᵢ^(n-1))` with
`sᵢ = (3/4)^i s₀`, `n ≥ 2` and `a, b, s₀ > 0`, then `∑ f i ≤ 8 a (b/a)^(1/n)`. -/
theorem tsum_ofReal_le_of_min {n : ℕ} (hn : 2 ≤ n) {a b s₀ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs₀ : 0 < s₀) (f : ℕ → ℝ)
    (hf : ∀ i, f i ≤ min (a * ((3 / 4 : ℝ) ^ i * s₀)) (b / ((3 / 4 : ℝ) ^ i * s₀) ^ (n - 1))) :
    ∑' i : ℕ, ENNReal.ofReal (f i) ≤ ENNReal.ofReal (8 * (a * (b / a) ^ ((1 : ℝ) / n))) := by
  set ρ : ℝ := (b / a) ^ ((1 : ℝ) / n) with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos (div_pos hb ha) _
  have hρn : ρ ^ n = b / a := by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos hb ha).le]
    have : (1 : ℝ) / n * n = 1 := by field_simp
    rw [this, Real.rpow_one]
  have hb' : b = a * ρ ^ n := by rw [hρn]; field_simp
  set σ := s₀ / ρ with hσ
  have hσ0 : 0 < σ := div_pos hs₀ hρ0
  have hterm : ∀ i, f i ≤ a * ρ * min ((3 / 4 : ℝ) ^ i * σ) (1 / ((3 / 4 : ℝ) ^ i * σ)) := by
    intro i
    set x := (3 / 4 : ℝ) ^ i * σ with hx
    have hx0 : 0 < x := by positivity
    have hsx : (3 / 4 : ℝ) ^ i * s₀ = ρ * x := by rw [hx, hσ]; field_simp
    have h := hf i
    rw [hsx, hb'] at h
    have e1 : a * (ρ * x) = a * ρ * x := by ring
    have e2 : a * ρ ^ n / (ρ * x) ^ (n - 1) = a * ρ * (1 / x ^ (n - 1)) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel, mul_pow, pow_succ]
      field_simp
    rw [e1, e2] at h
    refine h.trans ?_
    rw [← mul_min_of_nonneg _ _ (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_or_gt x 1 with h1 | h1
    · refine le_min (min_le_left _ _) ((min_le_left _ _).trans ?_)
      rw [le_div_iff₀ hx0]; nlinarith
    · refine le_min (min_le_left _ _) ((min_le_right _ _).trans ?_)
      exact one_div_le_one_div_of_le hx0 (le_self_pow₀ h1.le (by omega))
  have hsum : ∑' i : ℕ, ENNReal.ofReal (f i) ≤
      ENNReal.ofReal (a * ρ) * ∑' i : ℕ, ENNReal.ofReal
        (min ((3 / 4 : ℝ) ^ i * σ) (1 / ((3 / 4 : ℝ) ^ i * σ))) := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun i ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hterm i)
  calc _ ≤ _ := hsum
    _ ≤ ENNReal.ofReal (a * ρ) * ENNReal.ofReal 8 := by
        gcongr; exact tsum_ofReal_min_geom_le hσ0
    _ = ENNReal.ofReal (8 * (a * ρ)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

end RicciGeometry
