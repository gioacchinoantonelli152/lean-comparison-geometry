module

public import RicciGeometry.Splitting.CGPythagoras

/-!
# Metric product from a gradient splitting: chain and Minkowski helpers

Two metric helper lemmas used by
`CGProduct`: almost shortest chains with small steps in a connected length space
(`exists_cgChain`), and Minkowski's inequality `sqrt((sum a)^2 + (sum b)^2) <= sum sqrt(a^2 + b^2)`
(`cgMinkowski`).
-/

@[expose] public section

noncomputable section

open Set Filter Function Metric
open scoped ENNReal

namespace RicciGeometry

open IntermediateCurvature

/-- Minkowski's inequality in `R^2`. -/
theorem cgMinkowski (a b : ℕ → ℝ) (N : ℕ) :
    Real.sqrt ((∑ i ∈ Finset.range N, a i) ^ 2 + (∑ i ∈ Finset.range N, b i) ^ 2) ≤
      ∑ i ∈ Finset.range N, Real.sqrt (a i ^ 2 + b i ^ 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    set A := ∑ i ∈ Finset.range N, a i
    set E := ∑ i ∈ Finset.range N, b i
    set S := ∑ i ∈ Finset.range N, Real.sqrt (a i ^ 2 + b i ^ 2)
    have hs := Real.sqrt_nonneg (A ^ 2 + E ^ 2)
    have ht := Real.sqrt_nonneg (a N ^ 2 + b N ^ 2)
    have hs2 := Real.sq_sqrt (add_nonneg (sq_nonneg A) (sq_nonneg E))
    have ht2 := Real.sq_sqrt (add_nonneg (sq_nonneg (a N)) (sq_nonneg (b N)))
    have hcs : A * a N + E * b N ≤
        Real.sqrt (A ^ 2 + E ^ 2) * Real.sqrt (a N ^ 2 + b N ^ 2) := by
      rw [← Real.sqrt_mul (add_nonneg (sq_nonneg A) (sq_nonneg E))]
      refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
      nlinarith [sq_nonneg (A * b N - E * a N)]
    have : Real.sqrt ((A + a N) ^ 2 + (E + b N) ^ 2) ≤
        Real.sqrt (A ^ 2 + E ^ 2) + Real.sqrt (a N ^ 2 + b N ^ 2) := by
      rw [Real.sqrt_le_left (add_nonneg hs ht)]
      nlinarith
    linarith

/-- Triangle inequality along a chain, for real distances. -/
theorem cgChain_triangle {M : Type*} [EMetricSpace M] [ConnectedSpace M] (p : ℕ → M) (N : ℕ) :
    (edist (p 0) (p N)).toReal ≤ ∑ i ∈ Finset.range N, (edist (p i) (p (i + 1))).toReal := by
  rw [← ENNReal.toReal_sum fun i _ ↦ edist_ne_top_of_connectedSpace _ _]
  exact ENNReal.toReal_mono
    (ENNReal.sum_ne_top.2 fun i _ ↦ edist_ne_top_of_connectedSpace _ _)
    (edist_le_range_sum_edist p N)

/-- In a connected length space, two points are joined by a chain with small steps and total
length at most `d(x, y) + ε`. -/
theorem exists_cgChain {M : Type*} [EMetricSpace M] [ConnectedSpace M] (hlen : IsLengthSpace M)
    (x y : M) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (N : ℕ) (p : ℕ → M), p 0 = x ∧ p N = y ∧
      (∀ i < N, (edist (p i) (p (i + 1))).toReal < δ) ∧
      ∑ i ∈ Finset.range N, (edist (p i) (p (i + 1))).toReal ≤ (edist x y).toReal + ε := by
  have hr : edist x y < edist x y + ENNReal.ofReal ε :=
    ENNReal.lt_add_right (edist_ne_top_of_connectedSpace x y) (by simpa using hε)
  obtain ⟨γ, hc, h0, h1, hv⟩ := hlen.exists_lt hr
  have huc : UniformContinuousOn γ (Icc 0 1) := isCompact_Icc.uniformContinuousOn_of_continuous hc
  obtain ⟨η, hη, hηγ⟩ := EMetric.uniformContinuousOn_iff.1 huc (ENNReal.ofReal δ)
    (by simpa using hδ)
  obtain ⟨N, hN⟩ := ENNReal.exists_inv_nat_lt hη.ne'
  have hN0 : 0 < N := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  set w : ℕ → ℝ := fun i ↦ ((min i N : ℕ) : ℝ) / N with hw
  have hwmono : Monotone w := fun i j hij ↦
    div_le_div_of_nonneg_right (Nat.cast_le.2 (min_le_min_right N hij)) hNr.le
  have hwmem : ∀ i, w i ∈ Icc (0 : ℝ) 1 := fun i ↦
    ⟨div_nonneg (Nat.cast_nonneg _) hNr.le,
      (div_le_one hNr).2 (Nat.cast_le.2 (min_le_right _ _))⟩
  have hsum := eVariationOn.sum_le (f := γ) (n := N) hwmono hwmem
  have hw0 : w 0 = 0 := by simp [hw]
  have hwN : w N = 1 := by simp [hw, hNr.ne']
  have hstep : ∀ i < N, edist (γ (w i)) (γ (w (i + 1))) < ENNReal.ofReal δ := by
    intro i hi'
    have hwi : w i = (i : ℝ) / N := by simp [hw, hi'.le]
    have hwi1 : w (i + 1) = ((i + 1 : ℕ) : ℝ) / N := by
      simp only [hw]; rw [min_eq_left (Nat.succ_le_of_lt hi')]
    have habs : |w i - w (i + 1)| = 1 / N := by
      have e : (i : ℝ) - ((i + 1 : ℕ) : ℝ) = -1 := by push_cast; ring
      rw [hwi, hwi1, ← sub_div, e, abs_div, abs_neg, abs_one, abs_of_pos hNr]
    have hdlt : edist (w i) (w (i + 1)) < η := by
      rw [edist_dist, Real.dist_eq, habs, one_div, ENNReal.ofReal_inv_of_pos hNr,
        ENNReal.ofReal_natCast]
      exact hN
    exact hηγ (hwmem i) (hwmem (i + 1)) hdlt
  refine ⟨N, fun i ↦ γ (w i), by simp [hw0, h0], by simp [hwN, h1], fun i hi ↦ ?_, ?_⟩
  · have := hstep i hi
    exact ENNReal.toReal_lt_of_lt_ofReal this
  · have hle : ∑ i ∈ Finset.range N, edist (γ (w i)) (γ (w (i + 1))) ≤
        edist x y + ENNReal.ofReal ε := by
      refine le_trans ?_ hv.le
      refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hsum
      rw [edist_comm]
    have hne : edist x y + ENNReal.ofReal ε ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨edist_ne_top_of_connectedSpace x y, ENNReal.ofReal_ne_top⟩
    rw [← ENNReal.toReal_sum fun i _ ↦ edist_ne_top_of_connectedSpace _ _]
    refine (ENNReal.toReal_mono hne hle).trans ?_
    rw [ENNReal.toReal_add (edist_ne_top_of_connectedSpace x y) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hε.le]

end RicciGeometry
