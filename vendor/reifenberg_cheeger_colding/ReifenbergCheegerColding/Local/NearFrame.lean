/-
Copyright (c) 2026 Gioacchino Antonelli.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ReifenbergCheegerColding.Local.OrthogonalStep
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quantitative construction of an orthonormal family from its Gram defect. -/

public section

universe u

namespace ReifenbergCheegerColding

private theorem abs_norm_sub_one_le_of_gram_diagonal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} {τ : ℝ} (h : |inner ℝ v v - 1| ≤ τ) :
    |‖v‖ - 1| ≤ τ := by
  have ha := norm_nonneg v
  have hfactor : 1 ≤ ‖v‖ + 1 := by linarith only [ha]
  calc
    |‖v‖ - 1| = 1 * |‖v‖ - 1| := (one_mul _).symm
    _ ≤ (‖v‖ + 1) * |‖v‖ - 1| :=
      mul_le_mul_of_nonneg_right hfactor (abs_nonneg _)
    _ = |‖v‖ ^ 2 - 1| := by
      rw [← abs_of_nonneg (add_nonneg ha zero_le_one), ← abs_mul]
      congr 1
      ring
    _ ≤ τ := by simpa only [real_inner_self_eq_norm_sq] using h

/-- In every real inner-product space, a sufficiently small Gram defect gives
an orthonormal family at a linear distance from the given vectors. Both positive
constants depend only on the number of vectors, before the ambient space and
all input data. No independence or pre-existing nearby frame is assumed. -/
theorem exists_near_orthonormal_family_of_gram_defect (k : ℕ) :
    ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        (v : Fin k → E) (τ : ℝ),
        0 ≤ τ → τ ≤ τ₀ →
        (∀ i j, |inner ℝ (v i) (v j) - (if i = j then 1 else 0)| ≤ τ) →
        ∃ q : Fin k → E, Orthonormal ℝ q ∧ ∀ i, dist (q i) (v i) ≤ C * τ := by
  induction k with
  | zero =>
    refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
    intro E _ _ v τ _ _ _
    exact ⟨v, Orthonormal.of_isEmpty v, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨C, τ₀, hC, hτ₀, hIH⟩ := ih
    let K : ℝ := (k : ℝ) * (1 + 2 * C) + 1
    let L : ℝ := 2 * (k : ℝ) * (1 + 2 * C) + 1
    have hfactor : 0 < 1 + 2 * C := by linarith only [hC]
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hK : 0 < K :=
      add_pos_of_nonneg_of_pos (mul_nonneg hk hfactor.le) zero_lt_one
    have hL : 0 < L :=
      add_pos_of_nonneg_of_pos
        (mul_nonneg (mul_nonneg (by norm_num) hk) hfactor.le) zero_lt_one
    refine ⟨C + L, min τ₀ (min 1 (1 / (2 * K))), add_pos hC hL, ?_, ?_⟩
    · exact lt_min_iff.mpr ⟨hτ₀, lt_min_iff.mpr
        ⟨by norm_num, div_pos (by norm_num) (mul_pos (by norm_num) hK)⟩⟩
    · intro E _ _ v τ hτ hτsmall hgram
      have hτ₀' : τ ≤ τ₀ := (le_min_iff.mp hτsmall).1
      have hτ₁ : τ ≤ 1 := (le_min_iff.mp (le_min_iff.mp hτsmall).2).1
      have hτK : τ ≤ 1 / (2 * K) := (le_min_iff.mp (le_min_iff.mp hτsmall).2).2
      have htail : ∀ i j : Fin k,
          |inner ℝ (v i.succ) (v j.succ) - (if i = j then 1 else 0)| ≤ τ := by
        intro i j
        simpa only [Fin.succ_inj] using hgram i.succ j.succ
      obtain ⟨q, hq, hclose⟩ := hIH E (fun i : Fin k => v i.succ) τ hτ hτ₀' htail
      have hdiag : |inner ℝ (v 0) (v 0) - 1| ≤ τ := by
        simpa only [ite_true] using hgram 0 0
      have hnorm := abs_norm_sub_one_le_of_gram_diagonal hdiag
      have hv : ‖v 0‖ ≤ 2 := by
        linarith only [(abs_le.mp hnorm).2, hτ₁]
      have hinner : ∀ i, |inner ℝ (q i) (v 0)| ≤ (1 + 2 * C) * τ := by
        intro i
        have hcross : |inner ℝ (v i.succ) (v 0)| ≤ τ := by
          simpa only [Fin.succ_ne_zero, ite_false, sub_zero] using hgram i.succ 0
        have hqv : ‖q i - v i.succ‖ ≤ C * τ := by
          simpa only [dist_eq_norm] using hclose i
        have herror : |inner ℝ (q i - v i.succ) (v 0)| ≤ 2 * C * τ := by
          calc
            |inner ℝ (q i - v i.succ) (v 0)| ≤ ‖q i - v i.succ‖ * ‖v 0‖ :=
              abs_real_inner_le_norm _ _
            _ ≤ (C * τ) * 2 := mul_le_mul hqv hv (norm_nonneg _) (mul_nonneg hC.le hτ)
            _ = 2 * C * τ := by ring
        have hsplit : inner ℝ (q i) (v 0) =
            inner ℝ (q i - v i.succ) (v 0) + inner ℝ (v i.succ) (v 0) := by
          rw [inner_sub_left]
          ring
        calc
          |inner ℝ (q i) (v 0)| =
              |inner ℝ (q i - v i.succ) (v 0) + inner ℝ (v i.succ) (v 0)| := by rw [hsplit]
          _ ≤ |inner ℝ (q i - v i.succ) (v 0)| + |inner ℝ (v i.succ) (v 0)| := abs_add_le _ _
          _ ≤ 2 * C * τ + τ := add_le_add herror hcross
          _ = (1 + 2 * C) * τ := by ring
      have hhalf : K * τ ≤ 1 / 2 := by
        have hh := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hK)).mp hτK
        nlinarith only [hh]
      have hsmall : (Fintype.card (Fin k) : ℝ) * ((1 + 2 * C) * τ) + τ < 1 := by
        calc
          (Fintype.card (Fin k) : ℝ) * ((1 + 2 * C) * τ) + τ = K * τ := by
            simp only [Fintype.card_fin, K]
            ring
          _ ≤ 1 / 2 := hhalf
          _ < 1 := by norm_num
      obtain ⟨a, ha, haorth, hadist⟩ := exists_unit_orthogonal_close_of_small_projections
        q hq (v 0) hτ (mul_nonneg hfactor.le hτ) hnorm hinner hsmall
      refine ⟨Matrix.vecCons a q, orthonormal_vecCons_iff.mpr ⟨ha, ?_, hq⟩, ?_⟩
      · intro i
        rw [real_inner_comm]
        exact haorth i
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · change dist a (v 0) ≤ (C + L) * τ
          calc
            dist a (v 0) ≤ 2 * (Fintype.card (Fin k) : ℝ) * ((1 + 2 * C) * τ) + τ := hadist
            _ = L * τ := by simp only [Fintype.card_fin, L]; ring
            _ ≤ (C + L) * τ := mul_le_mul_of_nonneg_right (by linarith only [hC]) hτ
        · change dist (q j) (v j.succ) ≤ (C + L) * τ
          exact (hclose j).trans
            (mul_le_mul_of_nonneg_right (by linarith only [hL]) hτ)

/-- In the dimension-matching Euclidean space the family above is an actual
orthonormal basis, with the same dimension-only quantitative bounds. -/
theorem exists_near_orthonormal_basis_of_gram_defect (n : ℕ) :
    ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧
      ∀ (v : Fin n → EuclideanSpace ℝ (Fin n)) (τ : ℝ),
        0 ≤ τ → τ ≤ τ₀ →
        (∀ i j, |inner ℝ (v i) (v j) - (if i = j then 1 else 0)| ≤ τ) →
        ∃ b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
          ∀ i, dist (b i) (v i) ≤ C * τ := by
  obtain ⟨C, τ₀, hC, hτ₀, hfamily⟩ := exists_near_orthonormal_family_of_gram_defect.{0} n
  refine ⟨C, τ₀, hC, hτ₀, ?_⟩
  intro v τ hτ hτsmall hgram
  obtain ⟨q, hq, hclose⟩ := hfamily (EuclideanSpace ℝ (Fin n)) v τ hτ hτsmall hgram
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  have hrestrict : Orthonormal ℝ ((Set.univ : Set (Fin n)).domRestrict q) :=
    hq.comp Subtype.val Subtype.val_injective
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard hrestrict
  refine ⟨b, ?_⟩
  intro i
  rw [hb i (Set.mem_univ i)]
  exact hclose i

end ReifenbergCheegerColding
