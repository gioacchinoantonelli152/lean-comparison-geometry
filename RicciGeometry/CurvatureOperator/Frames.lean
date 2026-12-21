module

public import IntermediateCurvature.Foundations.CurvatureAlgebra

/-!
# Exercises 4.6 (1), (2) and 5.7 (lecture notes, pp. 21 and 26)

Pointwise algebra for an arbitrary `AlgCurvatureTensor` on a finite-dimensional
inner product space `E` (modelling `T_xM`); `⋀[ℝ]^p E` models `Λ^p T*_xM` and
`weitzenbockCurvature p R` is the Weitzenböck term `R_p`.

* `exercise_4_6_one`: `⟨R_p e^I, e^I⟩ = ∑_{a ∈ I, b ∉ I} K_ab` (restates
  `inner_weitzenbockCurvature_frame`);
* `exercise_4_6_two`: `⟨R_p e^I, e^J⟩ = 0` when `|I ∖ J| > 2`;
* `exercise_5_7_general`: the corrected general identity of Exercise 5.7
  `⟨R_m e^{1..m}, e^{1..m}⟩ + ∑_{j ≤ m} ⟨R_1 e^j, e^j⟩ = 2 ∑_{a ≤ m} ∑_{b > a} K_ab = 2 C_m`
  for `0 ≤ m ≤ n` (reading: the printed index ranges are inconsistent);
* `exercise_5_7_scal`: the first identity as printed, `m = n - 1`, with right-hand side
  `Scal = ∑_i Ric(e_i, e_i)`.
-/

@[expose] public section

noncomputable section

open Module exteriorPower
open scoped RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Exercise 4.6 (1).** For an orthonormal basis `(e_i)` and `I` a `p`-element set of indices,
`⟨R_p e^I, e^I⟩ = ∑_{a ∈ I} ∑_{b ∉ I} K_ab`. -/
theorem exercise_4_6_one (R : AlgCurvatureTensor E) {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : OrthonormalBasis ι ℝ E) (s : Finset ι) {p : ℕ} (hs : s.card = p) :
    ⟪weitzenbockCurvature p R (ιMulti ℝ p (frame b s hs)), ιMulti ℝ p (frame b s hs)⟫ =
      ∑ a ∈ s, ∑ c ∈ sᶜ, R.sect (b a) (b c) :=
  inner_weitzenbockCurvature_frame R b s hs

/-- A decomposable `p`-vector with a vector orthogonal to all slots of the other one is
orthogonal to it. -/
private lemma inner_ιMulti_eq_zero_of_slot {p : ℕ} (w x : Fin p → E) (k : Fin p)
    (h : ∀ m, ⟪w k, x m⟫ = 0) : ⟪ιMulti ℝ p w, ιMulti ℝ p x⟫ = 0 := by
  rw [inner_ιMulti_ιMulti]
  exact Matrix.det_eq_zero_of_column_eq_zero k fun i ↦ by simpa using h i

/-- If `w` agrees with `frame b s` outside the slots `a, a'` and `|s \ t| > 2`, then
`⟨ιMulti w, e^t⟩ = 0`. -/
private lemma inner_ιMulti_frame_eq_zero {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : OrthonormalBasis ι ℝ E) (s t : Finset ι) {p : ℕ} (hs : s.card = p) (ht : t.card = p)
    (hst : 2 < (s \ t).card) (a a' : Fin p) (w : Fin p → E)
    (hw : ∀ k, k ≠ a → k ≠ a' → w k = frame b s hs k) :
    ⟪ιMulti ℝ p w, ιMulti ℝ p (frame b t ht)⟫ = 0 := by
  classical
  have hk : ∃ k : Fin p, k ≠ a ∧ k ≠ a' ∧ s.orderEmbOfFin hs k ∉ t := by
    by_contra hcon
    push Not at hcon
    have hsub : s \ t ⊆ {s.orderEmbOfFin hs a, s.orderEmbOfFin hs a'} := by
      intro c hc
      rw [Finset.mem_sdiff] at hc
      have hr : c ∈ Set.range (s.orderEmbOfFin hs) := by
        rw [Finset.range_orderEmbOfFin]; exact hc.1
      obtain ⟨d, rfl⟩ := hr
      by_cases h1 : d = a
      · simp [h1]
      by_cases h2 : d = a'
      · simp [h2]
      exact absurd (hcon d h1 h2) hc.2
    have := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le (s.orderEmbOfFin hs a) {s.orderEmbOfFin hs a'}
    simp only [Finset.card_singleton] at h2
    omega
  obtain ⟨k, hka, hka', hkt⟩ := hk
  refine inner_ιMulti_eq_zero_of_slot w _ k fun m ↦ ?_
  rw [hw k hka hka']
  exact inner_basis_frame_of_notMem b ht hkt m |> fun h ↦ by
    rw [real_inner_comm] at h ⊢; simpa [frame] using h

/-- **Exercise 4.6 (2).** `⟨R_p e^I, e^J⟩ = 0` when `|I ∖ J| > 2` (here `|I| = |J| = p`). -/
theorem exercise_4_6_two (R : AlgCurvatureTensor E) {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : OrthonormalBasis ι ℝ E) (s t : Finset ι) {p : ℕ} (hs : s.card = p) (ht : t.card = p)
    (hst : 2 < (s \ t).card) :
    ⟪weitzenbockCurvature p R (ιMulti ℝ p (frame b s hs)), ιMulti ℝ p (frame b t ht)⟫ = 0 := by
  classical
  rw [weitzenbockCurvature_eq_sum R b, weitzenbockSum]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, sum_inner, wedgeDeriv_ιMulti, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
    Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun a' _ ↦ ?_
  refine inner_ιMulti_frame_eq_zero b s t hs ht hst a a' _ fun k hka hka' ↦ ?_
  rw [Function.update_of_ne hka', Function.update_of_ne hka]

/-- **Exercise 5.7, general identity (corrected).** For `0 ≤ m ≤ n` and an
orthonormal basis `e_0, …, e_{n-1}`,
`⟨R_m e^{0..m-1}, e^{0..m-1}⟩ + ∑_{a < m} ⟨R_1 e^a, e^a⟩ = 2 ∑_{a < m} ∑_{c > a} K_ac = 2 C_m`. -/
theorem exercise_5_7_general (R : AlgCurvatureTensor E) {n m : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E)
    (hs : (Finset.univ.filter fun a : Fin n ↦ a.val < m).card = m) :
    ⟪weitzenbockCurvature m R (ιMulti ℝ m (frame b _ hs)), ιMulti ℝ m (frame b _ hs)⟫ +
      ∑ a : Fin n with a.val < m, ⟪weitzenbockCurvature 1 R (ιMulti ℝ 1 ![b a]),
        ιMulti ℝ 1 ![b a]⟫ =
      2 * ∑ a : Fin n with a.val < m, ∑ c : Fin n with a < c, R.sect (b a) (b c) :=
  mixed_trace_firstVectors R b hs

/-- **Exercise 5.7, first identity (as printed).** For `m = n - 1`,
`⟨R_{n-1} e^{0..n-2}, e^{0..n-2}⟩ + ∑_{a < n-1} ⟨R_1 e^a, e^a⟩ = Scal = ∑_i Ric(e_i, e_i)`. -/
theorem exercise_5_7_scal (R : AlgCurvatureTensor E) {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E)
    (hs : (Finset.univ.filter fun a : Fin n ↦ a.val < n - 1).card = n - 1) :
    ⟪weitzenbockCurvature (n - 1) R (ιMulti ℝ (n - 1) (frame b _ hs)),
        ιMulti ℝ (n - 1) (frame b _ hs)⟫ +
      ∑ a : Fin n with a.val < n - 1, ⟪weitzenbockCurvature 1 R (ιMulti ℝ 1 ![b a]),
        ιMulti ℝ 1 ![b a]⟫ =
      ∑ i, R.ricci (b i) (b i) := by
  rw [exercise_5_7_general R b hs]
  simp_rw [R.ricci_self_eq_sum_sect b]
  have hsym := sum_sum_symm (Finset.univ : Finset (Fin n)) (fun a c ↦ R.sect (b a) (b c))
    (fun a c ↦ R.sect_symm _ _) (fun a ↦ by simp [AlgCurvatureTensor.sect, R.self_eq_zero])
  have hfull : ∑ a : Fin n with a.val < n - 1, ∑ c : Fin n with a < c, R.sect (b a) (b c) =
      ∑ a : Fin n, ∑ c : Fin n with a < c, R.sect (b a) (b c) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with h
    · rfl
    · symm
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hc
      have := c.isLt
      omega
  rw [hfull, hsym]

end RicciGeometry
