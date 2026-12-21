module

public import IntermediateCurvature.Splitting.GHPoints

/-!
# Split frames

`IsSplitFrame k Ψ L r x q₁ q₂ p₁ p₂` is the metric data consumed by Steps A–E of the Prop 2.2
proof: for each direction `a` a far pair
`(q₁ a, q₂ a)`, for each `a < b` a far pair `(p₁ a b, p₂ a b)` along the diagonal direction, all at
distance `≥ L r / 2` from `x`, with excess `≤ Ψ r` on `B̄_{40r}(x)` and the polarization relation
`|b_{ab} - (b_a + b_b)/√2| ≤ Ψ r` between the half differences.

Distances are written `(edist x q).toReal`; this is definitionally `distFn x q` of
`Analysis/LipCalculus.lean`, so the fields feed directly into `setIntegral_norm_rgrad_excessFn_le_of_far`
and `exists_harmonic_replacement` (far bounds `L * r / 2 ≤ distFn x q`, excess on
`closedEBall x (40 r)`).

Main result: **`exists_isSplitFrame`** — a `(k, ε)`-split ball carries a split frame with
`Ψ = 3 splitErr ε`, `L = ε^{-1/2} ≥ 10⁴` (the factor `3` comes from the polarization relation,
`|b_{ab} - ⟪v_{ab}, P⟫| + |b_a - ⟪e_a, P⟫|/√2 + |b_b - ⟪e_b, P⟫|/√2 ≤ (1 + √2) splitErr ε r`).
It also records the projection `P : M → ℝᵏ` with `|b_a - P_a| ≤ splitErr ε r` on `B̄_{40r}(x)`.
-/

@[expose] public section

open Set Metric
open scoped RealInnerProductSpace

noncomputable section

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Def

variable {M : Type*} [EMetricSpace M]

/-- **Split frame** at scale `r` around `x` (QS §4.0 Fr): far pairs `(q₁ a, q₂ a)` for the
coordinate directions and `(p₁ a b, p₂ a b)` (`a < b`) for the diagonal directions, with excess
`≤ Ψ r` and the polarization relation on `B̄_{40r}(x)`. -/
structure IsSplitFrame (k : ℕ) (Ψ L r : ℝ) (x : M) (q₁ q₂ : Fin k → M)
    (p₁ p₂ : Fin k → Fin k → M) : Prop where
  far_q : ∀ a, L * r / 2 ≤ (edist x (q₁ a)).toReal ∧ L * r / 2 ≤ (edist x (q₂ a)).toReal
  far_p : ∀ a b, a < b →
    L * r / 2 ≤ (edist x (p₁ a b)).toReal ∧ L * r / 2 ≤ (edist x (p₂ a b)).toReal
  excess_q : ∀ a, ∀ y ∈ closedEBall x (ENNReal.ofReal (40 * r)), excessFn (q₁ a) (q₂ a) y ≤ Ψ * r
  excess_p : ∀ a b, a < b → ∀ y ∈ closedEBall x (ENNReal.ofReal (40 * r)),
    excessFn (p₁ a b) (p₂ a b) y ≤ Ψ * r
  polar : ∀ a b, a < b → ∀ y ∈ closedEBall x (ENNReal.ofReal (40 * r)),
    |halfDiffFn (p₁ a b) (p₂ a b) x y -
      (halfDiffFn (q₁ a) (q₂ a) x y + halfDiffFn (q₁ b) (q₂ b) x y) / √2| ≤ Ψ * r

end Def

/-! ### Frames from split balls -/

section Split

variable {M : Type u} [EMetricSpace M] [ConnectedSpace M]

/-- `ε ≤ 10⁻⁸` gives `10⁴ ≤ ε^{-1/2}`. -/
theorem le_inv_sqrt_of_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 10 ^ 8) : 10 ^ 4 ≤ (√ε)⁻¹ := by
  have hs : √ε ≤ 1 / 10 ^ 4 := by
    rw [show (1 / 10 ^ 4 : ℝ) = √((1 / 10 ^ 4) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num at hε1 ⊢; linarith)
  rw [le_inv_comm₀ (by norm_num) (Real.sqrt_pos.2 hε)]
  simpa using hs

/-- The diagonal unit vector `(e_a + e_b)/√2`, `a ≠ b`. -/
theorem norm_diag_single {k : ℕ} {a b : Fin k} (hab : a ≠ b) :
    ‖(√2)⁻¹ • (EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1)‖ = 1 := by
  have h2 : ‖EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    simp [hab, Ne.symm hab]
    norm_num
  have hn : ‖EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1‖ = √2 := by
    rw [← h2, Real.sqrt_sq (norm_nonneg _)]
  rw [norm_smul, hn, norm_inv, Real.norm_eq_abs, abs_of_pos (by positivity),
    inv_mul_cancel₀ (by positivity)]

/-- Error arithmetic of the polarization relation. -/
theorem abs_polar_le {A B C a b E : ℝ} (hA : |A - a| ≤ E) (hB : |B - b| ≤ E)
    (hC : |C - (a + b) / √2| ≤ E) : |C - (A + B) / √2| ≤ 3 * E := by
  have hs : 1 ≤ √2 := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hE : 0 ≤ E := (abs_nonneg _).trans hA
  have h1 : |(A - a + (B - b)) / √2| ≤ 2 * E := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < √2), div_le_iff₀ (by positivity)]
    calc |A - a + (B - b)| ≤ |A - a| + |B - b| := abs_add_le _ _
      _ ≤ 2 * E := by linarith
      _ ≤ 2 * E * √2 := by nlinarith
  have e : C - (A + B) / √2 = (C - (a + b) / √2) - (A - a + (B - b)) / √2 := by ring
  rw [e]
  calc _ ≤ |C - (a + b) / √2| + |(A - a + (B - b)) / √2| := abs_sub _ _
    _ ≤ 3 * E := by linarith

/-- **A split ball carries a split frame** (S1 ⇒ Fr): `Ψ = 3 splitErr ε`, `L = ε^{-1/2} ≥ 10⁴`,
together with the projection `P` (`|b_a - P_a| ≤ splitErr ε r` on `B̄_{40r}(x)`). -/
theorem exists_isSplitFrame {k : ℕ} {ε r : ℝ} {x : M} (hε : 0 < ε) (hε1 : ε ≤ 1 / 10 ^ 8)
    (hr : 0 < r) (hsplit : IsSplitBall k ε r x) :
    10 ^ 4 ≤ (√ε)⁻¹ ∧ ∃ (q₁ q₂ : Fin k → M) (p₁ p₂ : Fin k → Fin k → M) (P : M → 𝔼 k),
      IsSplitFrame k (3 * splitErr ε) (√ε)⁻¹ r x q₁ q₂ p₁ p₂ ∧ P x = 0 ∧
      ∀ a, ∀ y ∈ closedEBall x (ENNReal.ofReal (40 * r)),
        |halfDiffFn (q₁ a) (q₂ a) x y - P y a| ≤ splitErr ε * r := by
  refine ⟨le_inv_sqrt_of_le hε hε1, ?_⟩
  obtain ⟨P, hP0, hP⟩ := exists_split_points hε hε1 hr hsplit
  have hP' : ∀ v : 𝔼 k, ∃ q₁ q₂ : M, ‖v‖ = 1 →
      ((√ε)⁻¹ * r / 2 ≤ (edist x q₁).toReal ∧ (√ε)⁻¹ * r / 2 ≤ (edist x q₂).toReal ∧
      ∀ y ∈ closedEBall x (ENNReal.ofReal (40 * r)),
        |excessFn q₁ q₂ y| ≤ splitErr ε * r ∧
        |halfDiffFn q₁ q₂ x y - ⟪v, P y⟫| ≤ splitErr ε * r) := fun v ↦ by
    by_cases hv : ‖v‖ = 1
    · obtain ⟨q₁, q₂, h⟩ := hP v hv
      exact ⟨q₁, q₂, fun _ ↦ h⟩
    · exact ⟨x, x, fun h ↦ absurd h hv⟩
  choose Q₁ Q₂ hQ using hP'
  set e : Fin k → 𝔼 k := fun a ↦ EuclideanSpace.single a 1 with he
  set d : Fin k → Fin k → 𝔼 k := fun a b ↦ (√2)⁻¹ • (e a + e b) with hd
  have he1 : ∀ a, ‖e a‖ = 1 := fun a ↦ by simp [he]
  have hd1 : ∀ a b, a < b → ‖d a b‖ = 1 := fun a b hab ↦ norm_diag_single hab.ne
  have hEr : 0 ≤ splitErr ε * r := mul_nonneg (splitErr_nonneg ε) hr.le
  have hcoord : ∀ a y, ⟪e a, P y⟫ = P y a := fun a y ↦ by
    simp [he, EuclideanSpace.inner_single_left]
  have hdiag : ∀ a b y, ⟪d a b, P y⟫ = (P y a + P y b) / √2 := fun a b y ↦ by
    rw [hd, real_inner_smul_left, inner_add_left, hcoord, hcoord]
    ring
  refine ⟨fun a ↦ Q₁ (e a), fun a ↦ Q₂ (e a), fun a b ↦ Q₁ (d a b), fun a b ↦ Q₂ (d a b), P,
    ⟨fun a ↦ ?_, fun a b hab ↦ ?_, fun a y hy ↦ ?_, fun a b hab y hy ↦ ?_,
      fun a b hab y hy ↦ ?_⟩, hP0, fun a y hy ↦ ?_⟩
  · obtain ⟨h1, h2, -⟩ := hQ (e a) (he1 a)
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2, -⟩ := hQ (d a b) (hd1 a b hab)
    exact ⟨h1, h2⟩
  · have h := ((hQ (e a) (he1 a)).2.2 y hy).1
    have := le_abs_self (excessFn (Q₁ (e a)) (Q₂ (e a)) y)
    have := splitErr_nonneg ε
    nlinarith
  · have h := ((hQ (d a b) (hd1 a b hab)).2.2 y hy).1
    have := le_abs_self (excessFn (Q₁ (d a b)) (Q₂ (d a b)) y)
    have := splitErr_nonneg ε
    nlinarith
  · have hA := ((hQ (e a) (he1 a)).2.2 y hy).2
    have hB := ((hQ (e b) (he1 b)).2.2 y hy).2
    have hC := ((hQ (d a b) (hd1 a b hab)).2.2 y hy).2
    rw [hcoord] at hA hB
    rw [hdiag] at hC
    have := abs_polar_le hA hB hC
    linarith
  · have hA := ((hQ (e a) (he1 a)).2.2 y hy).2
    rwa [hcoord] at hA

end Split

end IntermediateCurvature
