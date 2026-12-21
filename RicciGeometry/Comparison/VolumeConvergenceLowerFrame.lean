module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Almost orthonormal frames are almost isometric

Proof route, step 3 (good point): if
`v_1, …, v_n` in an `n`-dimensional inner product space satisfy `|⟨v_i, v_j⟩ − δ_ij| ≤ ζ` with
`nζ < 1`, then the map `e ↦ (⟨v_i, e⟩)_i` satisfies `∑_i ⟨v_i, e⟩² ≥ (1 − nζ) |e|²`.

* `quadForm_ge_of_gram_defect` — `∑_{ij} c_i c_j ⟨v_i, v_j⟩ ≥ (1 − nζ) |c|²`;
* **`sum_inner_sq_ge_of_gram_defect`** — the lower frame bound.
-/

@[expose] public section

noncomputable section

open Finset
open scoped RealInnerProductSpace

namespace RicciGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `‖∑ c_j v_j‖² = ∑_{ij} c_i c_j ⟨v_i, v_j⟩`. -/
theorem norm_sum_smul_sq {n : ℕ} (v : Fin n → E) (c : Fin n → ℝ) :
    ‖∑ j, c j • v j‖ ^ 2 = ∑ i, ∑ j, c i * c j * ⟪v i, v j⟫ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

/-- **Quadratic form bound**: if `|⟨v_i, v_j⟩ − δ_ij| ≤ ζ`, then
`∑_{ij} c_i c_j ⟨v_i, v_j⟩ ≥ (1 − nζ) ∑ c_i²`. -/
theorem quadForm_ge_of_gram_defect {n : ℕ} (v : Fin n → E) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hg : ∀ i j, |⟪v i, v j⟫ - if i = j then 1 else 0| ≤ ζ) (c : Fin n → ℝ) :
    (1 - n * ζ) * ∑ i, c i ^ 2 ≤ ∑ i, ∑ j, c i * c j * ⟪v i, v j⟫ := by
  classical
  have hsplit : ∑ i, ∑ j, c i * c j * ⟪v i, v j⟫ =
      ∑ i, c i ^ 2 + ∑ i, ∑ j, c i * c j * (⟪v i, v j⟫ - if i = j then 1 else 0) := by
    have : ∀ i, ∑ j, c i * c j * ⟪v i, v j⟫ =
        c i ^ 2 + ∑ j, c i * c j * (⟪v i, v j⟫ - if i = j then 1 else 0) := by
      intro i
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ this i, Finset.sum_add_distrib]
  have herr : |∑ i, ∑ j, c i * c j * (⟪v i, v j⟫ - if i = j then 1 else 0)| ≤
      ζ * (∑ i, |c i|) ^ 2 := by
    calc |∑ i, ∑ j, c i * c j * (⟪v i, v j⟫ - if i = j then 1 else 0)|
        ≤ ∑ i, ∑ j, |c i| * |c j| * ζ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hg i j) (by positivity)
      _ = ζ * (∑ i, |c i|) ^ 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
  have hcs : (∑ i, |c i|) ^ 2 ≤ n * ∑ i, c i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun i ↦ |c i|)
    simpa [sq_abs] using this
  have := neg_abs_le (∑ i, ∑ j, c i * c j * (⟪v i, v j⟫ - if i = j then 1 else 0))
  rw [hsplit]
  nlinarith

/-- **Lower frame bound**: in an `n`-dimensional inner product space, if
`|⟨v_i, v_j⟩ − δ_ij| ≤ ζ` for all `i, j` and `nζ < 1`, then
`(1 − nζ) |e|² ≤ ∑_i ⟨v_i, e⟩²` for every `e`. -/
theorem sum_inner_sq_ge_of_gram_defect [FiniteDimensional ℝ E] {n : ℕ}
    (hn : Module.finrank ℝ E = n) (v : Fin n → E) {ζ : ℝ} (hζ : 0 ≤ ζ) (hnζ : n * ζ < 1)
    (hg : ∀ i j, |⟪v i, v j⟫ - if i = j then 1 else 0| ≤ ζ) (e : E) :
    (1 - n * ζ) * ‖e‖ ^ 2 ≤ ∑ i, ⟪v i, e⟫ ^ 2 := by
  classical
  -- `v` is linearly independent, hence a basis
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hq := quadForm_ge_of_gram_defect v hζ hg c
    rw [← norm_sum_smul_sq, hc, norm_zero] at hq
    have hpos : 0 < 1 - n * ζ := by linarith
    have hs : ∑ i, c i ^ 2 = 0 := by
      have h0 : 0 ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      nlinarith
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (c i))).1 hs i
      (Finset.mem_univ i)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp [hn])
  have he : e ∈ Submodule.span ℝ (Set.range v) := by rw [hspan]; exact Submodule.mem_top
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 he
  set g : Fin n → ℝ := fun i ↦ ⟪v i, ∑ j, c j • v j⟫ with hgdef
  have hQ : ‖∑ j, c j • v j‖ ^ 2 = ∑ i, c i * g i := by
    rw [norm_sum_smul_sq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [hgdef, inner_sum, real_inner_smul_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hlow := quadForm_ge_of_gram_defect v hζ hg c
  rw [← norm_sum_smul_sq] at hlow
  set Q := ‖∑ j, c j • v j‖ ^ 2 with hQdef
  set C := ∑ i, c i ^ 2 with hCdef
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hQ0 : 0 ≤ Q := sq_nonneg _
  have hcs : (∑ i, c i * g i) ^ 2 ≤ C * ∑ i, g i ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ c g
  rw [← hQ] at hcs
  change (1 - n * ζ) * Q ≤ ∑ i, g i ^ 2
  rcases hC0.eq_or_lt with hC | hC
  · -- `c = 0`, so `Q ≤ (1 − nζ)⁻¹ · 0`
    have : Q ≤ 0 := by
      rw [← hC, zero_mul] at hcs
      nlinarith [sq_nonneg Q]
    have hg0 : 0 ≤ ∑ i, g i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    nlinarith
  · -- `(1 − nζ) Q C ≤ Q² ≤ C ∑ g²`
    have h1 : C * ((1 - n * ζ) * Q) ≤ C * ∑ i, g i ^ 2 := by
      have : (1 - n * ζ) * C * Q ≤ Q * Q := mul_le_mul_of_nonneg_right hlow hQ0
      nlinarith
    exact le_of_mul_le_mul_left h1 hC

end RicciGeometry
