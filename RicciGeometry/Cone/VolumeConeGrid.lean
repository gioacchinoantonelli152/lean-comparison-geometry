module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Round

/-!
# Covering numbers of Euclidean balls by a grid

Supporting infrastructure for the converse part of Theorem 16.18 (p. 100; dimension count `k = n` of the Euclidean blow-up limit):
the ball `B̄_2(0) ⊂ ℝᵏ` is covered by at most `(8(k + 1)/r)ᵏ` closed `r`-balls, `0 < r ≤ 1`
(centres on the grid `h ℤᵏ`, `h = r/(k + 1)`).

* `exists_finset_cover_euclideanSpace`.
-/

@[expose] public section

noncomputable section

open Set Metric

namespace RicciGeometry

/-- **Grid covering of `B̄_2(0) ⊂ ℝᵏ`**: for `0 < r ≤ 1` there is a finite set of at most
`(8(k + 1)/r)ᵏ` points such that every `x` with `‖x‖ ≤ 2` is within `r` of one of them. -/
theorem exists_finset_cover_euclideanSpace (k : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ F : Finset (EuclideanSpace ℝ (Fin k)), (F.card : ℝ) ≤ (8 * (k + 1) / r) ^ k ∧
      ∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ ≤ 2 → ∃ y ∈ F, ‖x - y‖ ≤ r := by
  classical
  set h : ℝ := r / (k + 1) with hh
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have hh0 : 0 < h := div_pos hr hk1
  have hh1 : h ≤ 1 := (div_le_one hk1).2 (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  set m : ℕ := ⌈2 / h⌉₊ with hm
  let G : (Fin k → ℤ) → EuclideanSpace ℝ (Fin k) :=
    fun z ↦ (WithLp.equiv 2 (Fin k → ℝ)).symm (fun j ↦ h * z j)
  let I : Finset (Fin k → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-(m : ℤ)) m
  refine ⟨I.image G, ?_, ?_⟩
  · have hcard : ((I.image G).card : ℝ) ≤ (2 * m + 1 : ℝ) ^ k := by
      have h1 : (I.image G).card ≤ I.card := Finset.card_image_le
      have h2 : I.card = (2 * m + 1) ^ k := by
        simp only [I, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        congr 1
        omega
      calc ((I.image G).card : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast h1
        _ = _ := by rw [h2]; push_cast; ring
    refine hcard.trans (pow_le_pow_left₀ (by positivity) ?_ k)
    have hmle : (m : ℝ) ≤ 2 / h + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have e : 8 * ((k : ℝ) + 1) / r = 8 / h := by rw [hh]; field_simp
    rw [e]
    have : 1 ≤ 1 / h := (le_div_iff₀ hh0).2 (by linarith)
    have h8 : 8 / h = 8 * (1 / h) := by ring
    have h4 : 2 / h = 2 * (1 / h) := by ring
    rw [h8]; rw [h4] at hmle
    nlinarith
  · intro x hx
    let z : Fin k → ℤ := fun j ↦ round (x j / h)
    have hxj : ∀ j, |x j| ≤ 2 := fun j ↦ by
      have := (PiLp.norm_apply_le x j).trans hx
      rwa [Real.norm_eq_abs] at this
    have hz : ∀ j, |x j - h * z j| ≤ h / 2 := by
      intro j
      have := abs_sub_round (x j / h)
      have e : x j - h * z j = h * (x j / h - round (x j / h)) := by
        simp only [z]; field_simp
      rw [e, abs_mul, abs_of_pos hh0]
      nlinarith
    refine ⟨G z, Finset.mem_image.2 ⟨z, ?_, rfl⟩, ?_⟩
    · simp only [I, Fintype.mem_piFinset, Finset.mem_Icc]
      intro j
      have hm2 : 2 / h ≤ (m : ℝ) := Nat.le_ceil _
      have hb : |x j / h| ≤ m := by
        rw [abs_div, abs_of_pos hh0, div_le_iff₀ hh0]
        calc |x j| ≤ 2 := hxj j
          _ = 2 / h * h := by field_simp
          _ ≤ m * h := mul_le_mul_of_nonneg_right hm2 hh0.le
      have hr1 := abs_sub_round (x j / h)
      have hzj : |(z j : ℝ)| ≤ m + 1 / 2 := by
        calc |(z j : ℝ)| = |x j / h - (x j / h - round (x j / h))| := by simp [z]
          _ ≤ |x j / h| + |x j / h - round (x j / h)| := abs_sub _ _
          _ ≤ m + 1 / 2 := add_le_add hb hr1
      have hzj' : |z j| ≤ (m : ℤ) := by
        have h1 : ((|z j| : ℤ) : ℝ) < (m : ℝ) + 1 := by rw [Int.cast_abs]; linarith
        have h2 : |z j| < (m : ℤ) + 1 := by exact_mod_cast h1
        exact Int.lt_add_one_iff.1 h2
      exact abs_le.1 hzj'
    · rw [EuclideanSpace.norm_eq]
      have hsum : ∑ j, ‖(x - G z) j‖ ^ 2 ≤ k * (h / 2) ^ 2 := by
        calc ∑ j, ‖(x - G z) j‖ ^ 2 ≤ ∑ _j : Fin k, (h / 2) ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have : (x - G z) j = x j - h * z j := rfl
              rw [this, Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hz j) 2
          _ = k * (h / 2) ^ 2 := by simp
      have hkr : (k : ℝ) * (h / 2) ^ 2 ≤ r ^ 2 := by
        rw [hh]
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        rw [div_div, div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg (sq_nonneg r)
          (show (0 : ℝ) ≤ (((k : ℝ) + 1) * 2) ^ 2 - k by nlinarith)]
      calc √(∑ j, ‖(x - G z) j‖ ^ 2) ≤ √(r ^ 2) := Real.sqrt_le_sqrt (hsum.trans hkr)
        _ = r := Real.sqrt_sq hr.le

end RicciGeometry
