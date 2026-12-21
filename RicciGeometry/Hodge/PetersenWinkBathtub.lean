module

public import RicciGeometry.Hodge.PetersenWinkBound
public import RicciGeometry.Hodge.PetersenWinkSphere

/-!
# Petersen–Wink, Theorem 5.11: the bathtub principle and the pointwise estimate (PW3)

Lecture notes, proof of Theorem 5.11 (p. 28).  `bathtub_fin`: for monotone `λ` and weights
`0 ≤ w ≤ 1` with `∑ w = m`, `∑_{α<m} λ_α ≤ ∑ λ_α w_α`.  `inner_weitzenbockCurvature_ge`: for
`1 ≤ p ≤ n` and a sorted orthonormal eigenbasis of `ℜ`,
`⟨R_p w, w⟩ ≥ p (λ₁ + ⋯ + λ_{n-p}) ‖w‖²` (Proposition 5.10, Lemma 2.2 (c), identity (2)).
-/

@[expose] public section

noncomputable section

open Module exteriorPower
open scoped RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

/-- The sum of the first `m` terms, `∑_{α < m} f α`, over `Fin N`. -/
theorem bathtub_fin {N : ℕ} (lam w : Fin N → ℝ) (hlam : Monotone lam)
    (hw0 : ∀ α, 0 ≤ w α) (hw1 : ∀ α, w α ≤ 1) (m : ℕ) (hm : ∑ α, w α = m) :
    ∑ α with α.val < m, lam α ≤ ∑ α, lam α * w α := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have hz : ∀ α, w α = 0 := fun α ↦ by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hw0 i)).1 (by simpa using hm) α
        (Finset.mem_univ _)
      exact this
    simp [hz]
  have hmN : m ≤ N := by
    have : ∑ α, w α ≤ ∑ _α : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hw1 i
    rw [hm] at this
    simpa using this
  set c := lam ⟨m - 1, by omega⟩ with hc
  have key : ∀ α : Fin N, lam α * w α - (if α.val < m then lam α else 0) ≥
      c * (w α - if α.val < m then 1 else 0) := fun α ↦ by
    by_cases h : α.val < m
    · have hle : lam α ≤ c := hlam (by simp [Fin.le_def]; omega)
      simp only [h, ite_true]
      nlinarith [hw1 α]
    · have hge : c ≤ lam α := hlam (by simp [Fin.le_def]; omega)
      simp only [h, ite_false]
      nlinarith [hw0 α]
  have hsum := Finset.sum_le_sum (fun α (_ : α ∈ Finset.univ) ↦ key α)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hm] at hsum
  have h1 : ∑ α : Fin N, (if α.val < m then (1 : ℝ) else 0) = m := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (Finset.univ.filter fun α : Fin N ↦ α.val < m).card = m := by
      simp [Fin.card_filter_val_lt, min_eq_right hmN]
    rw [this]
  have h2 : ∑ α : Fin N, (if α.val < m then lam α else 0) = ∑ α with α.val < m, lam α := by
    rw [Finset.sum_filter]
  rw [h1, h2] at hsum
  linarith


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Pointwise Petersen–Wink estimate.** For `1 ≤ p ≤ n` and a sorted (monotone) orthonormal
eigenbasis `Ξ_α` of `ℜ` with eigenvalues `λ_α`:
`⟨R_p w, w⟩ ≥ p (λ₁ + ⋯ + λ_{n-p}) ‖w‖²`. -/
theorem inner_weitzenbockCurvature_ge (R : AlgCurvatureTensor E)
    (Ξ : OrthonormalBasis (Fin ((finrank ℝ E).choose 2)) ℝ (⋀[ℝ]^2 E))
    (lam : Fin ((finrank ℝ E).choose 2) → ℝ) (hmono : Monotone lam)
    (hΞ : ∀ α, R.curvOp (Ξ α) = lam α • Ξ α) {p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ finrank ℝ E)
    (w : ⋀[ℝ]^p E) :
    (p : ℝ) * (∑ α with α.val < finrank ℝ E - p, lam α) * ‖w‖ ^ 2 ≤
      ⟪weitzenbockCurvature p R w, w⟫ := by
  rw [(proposition_5_10 R Ξ lam hΞ p).2 w]
  by_cases hw : w = 0
  · simp [hw]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hn : 0 < ‖w‖ ^ 2 := by positivity
  have hq : 0 < (p : ℝ) * ‖w‖ ^ 2 := mul_pos hp0 hn
  set wt : Fin ((finrank ℝ E).choose 2) → ℝ :=
    fun α ↦ ‖wedgeDeriv p (soMap (Ξ α)) w‖ ^ 2 / ((p : ℝ) * ‖w‖ ^ 2) with hwt
  have h0 : ∀ α, 0 ≤ wt α := fun α ↦ by positivity
  have h1 : ∀ α, wt α ≤ 1 := fun α ↦ by
    rw [hwt]
    dsimp only
    rw [div_le_one hq]
    have := norm_sq_wedgeDeriv_soMap_le (Ξ α) p w
    rwa [Ξ.orthonormal.1 α, one_pow, mul_one] at this
  have h2 : ∑ α, wt α = ((finrank ℝ E - p : ℕ) : ℝ) := by
    rw [hwt]
    dsimp only
    rw [← Finset.sum_div, sum_norm_sq_wedgeDeriv_soMap Ξ p w, Nat.cast_sub hpn]
    field_simp
  have h3 := bathtub_fin _ wt hmono h0 h1 _ h2
  have h4 : ∑ α, lam α * ‖wedgeDeriv p (soMap (Ξ α)) w‖ ^ 2 =
      ((p : ℝ) * ‖w‖ ^ 2) * ∑ α, lam α * wt α := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [hwt]
    dsimp only
    field_simp
  rw [h4]
  have := mul_le_mul_of_nonneg_left h3 hq.le
  calc (p : ℝ) * (∑ α with α.val < finrank ℝ E - p, lam α) * ‖w‖ ^ 2
      = ((p : ℝ) * ‖w‖ ^ 2) * ∑ α with α.val < finrank ℝ E - p, lam α := by ring
    _ ≤ _ := this

end RicciGeometry
