module

public import RicciGeometry.Hodge.PetersenWinkBathtub

/-!
# Petersen–Wink, Theorem 5.11: the dual estimate (PW5, algebraic part)

Lecture notes, proof of Theorem 5.11 (p. 28).  Instead of an explicit Hodge star `⋆ : ⋀^p ≃ ⋀^{n-p}`
(whose commutation with `D_A` is the sign-heavy step), we use the equivalent *dual* form of Lemma 2.2 (c):
`‖D_{φ Ξ} ω‖² ≤ (n - p) ‖Ξ‖² ‖ω‖²` on `⋀^p E`.  It is proved exactly like the primal estimate: in
the Schur row-sum, the set of `x ∈ s` with `σ x ∉ s` injects (via `σ`) into the complement `sᶜ`, of
cardinality `n - p`.  Then the bathtub principle with weights `‖D_α w‖² / ((n-p)‖w‖²)`, summing to `p`,
gives `⟨R_p w, w⟩ ≥ (n - p) (λ₁ + ⋯ + λ_p) ‖w‖²`.  In degree `n - p` this is
`p (λ₁ + ⋯ + λ_{n-p}) ‖w‖²`, the same bound as in degree `p`: this is the content of `b_{n-p} = 0`.
No orientation is needed.
-/

@[expose] public section

noncomputable section

open Module exteriorPower
open scoped RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Combinatorics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sum_abs_filter_le_dual (σ : ι → ι) (θ : ι → ℝ) (hσ : ∀ i, σ (σ i) = i)
    (hθ : ∀ i, θ (σ i) ^ 2 = θ i ^ 2) (s : Finset ι) {p : ℕ} (hs : s.card = p) :
    ∑ x ∈ s.filter (fun x ↦ σ x ∉ s), |θ x| ≤
      Real.sqrt ((Fintype.card ι - p : ℕ) * (1 / 2 * ∑ i, θ i ^ 2)) := by
  set S := s.filter (fun x ↦ σ x ∉ s) with hS
  have hσinj : Function.Injective σ := Function.LeftInverse.injective hσ
  have h1 : (∑ x ∈ S, |θ x|) ^ 2 ≤ S.card * ∑ x ∈ S, θ x ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun x ↦ |θ x|)
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] using this
  have h2 : (S.card : ℝ) ≤ (Fintype.card ι - p : ℕ) := by
    have : S.card ≤ sᶜ.card := by
      rw [← Finset.card_image_of_injective S hσinj]
      refine Finset.card_le_card fun y hy ↦ ?_
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_compl.mpr (Finset.mem_filter.mp hx).2
    rw [Finset.card_compl, hs] at this
    exact_mod_cast this
  have h3 : ∑ x ∈ S, θ x ^ 2 ≤ 1 / 2 * ∑ i, θ i ^ 2 := by
    have hdisj : Disjoint S (S.image σ) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
      have h5 := (Finset.mem_filter.mp hx).2
      rw [hσ] at h5
      exact h5 (Finset.mem_filter.mp hy).1
    have himg : ∑ x ∈ S.image σ, θ x ^ 2 = ∑ x ∈ S, θ x ^ 2 := by
      rw [Finset.sum_image fun x _ y _ h ↦ hσinj h]
      exact Finset.sum_congr rfl fun x _ ↦ hθ x
    have := Finset.sum_le_univ_sum_of_nonneg (s := S ∪ S.image σ) (f := fun i ↦ θ i ^ 2)
      (fun i ↦ sq_nonneg _)
    rw [Finset.sum_union hdisj, himg] at this
    linarith
  have h4 : 0 ≤ ∑ x ∈ S, θ x ^ 2 := Finset.sum_nonneg fun x _ ↦ sq_nonneg _
  have h5 : (∑ x ∈ S, |θ x|) ^ 2 ≤ (Fintype.card ι - p : ℕ) * (1 / 2 * ∑ i, θ i ^ 2) :=
    h1.trans (mul_le_mul h2 h3 h4 (Nat.cast_nonneg _))
  exact (le_abs_self _).trans (Real.abs_le_sqrt h5)

end Combinatorics

section Adapted

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {p : ℕ}

theorem rowsum_le_of_normal_form_dual (b : OrthonormalBasis ι ℝ E) (σ : ι → ι) (θ : ι → ℝ)
    (hσ : ∀ i, σ (σ i) = i) (A : E →ₗ[ℝ] E) (hA : ∀ u v : E, ⟪A u, v⟫ = -⟪u, A v⟫)
    (hAb : ∀ i, A (b i) = θ i • b (σ i)) (s : Finset ι) (hs : s.card = p) :
    ∑ a : Fin p, ∑ c ∈ sᶜ, |⟪b c, A (frame b s hs a)⟫| ≤
      Real.sqrt ((Fintype.card ι - p : ℕ) * (1 / 2 * ∑ i, θ i ^ 2)) := by
  classical
  have hθ := theta_sq_symm b σ θ hσ A hA hAb
  have e1 : ∀ x, ∑ c ∈ sᶜ, |⟪b c, A (b x)⟫| = if σ x ∉ s then |θ x| else 0 := fun x ↦ by
    simp only [hAb, real_inner_smul_right, inner_basis_eq_ite, mul_ite, mul_one, mul_zero]
    have h0 : ∀ c, |if c = σ x then θ x else 0| = if c = σ x then |θ x| else 0 := fun c ↦ by
      split_ifs <;> simp
    simp only [h0]
    rw [Finset.sum_ite_eq']
    simp
  have e2 : ∑ a : Fin p, ∑ c ∈ sᶜ, |⟪b c, A (frame b s hs a)⟫| =
      ∑ x ∈ s, if σ x ∉ s then |θ x| else 0 := by
    have : ∑ a : Fin p, ∑ c ∈ sᶜ, |⟪b c, A (frame b s hs a)⟫| =
        ∑ a : Fin p, (fun x ↦ if σ x ∉ s then |θ x| else 0) (s.orderEmbOfFin hs a) :=
      Finset.sum_congr rfl fun a _ ↦ e1 _
    rw [this, ← Finset.sum_image (f := fun x ↦ if σ x ∉ s then |θ x| else 0)
      (fun a _ a' _ h ↦ (s.orderEmbOfFin hs).injective h), s.image_orderEmbOfFin_univ hs]
  rw [e2, ← Finset.sum_filter]
  exact sum_abs_filter_le_dual σ θ hσ hθ s hs

theorem wedgeDeriv_sq_le_adapted_dual (b : OrthonormalBasis ι ℝ E) (σ : ι → ι) (θ : ι → ℝ)
    (hσ : ∀ i, σ (σ i) = i) (A : E →ₗ[ℝ] E) (hA : ∀ u v : E, ⟪A u, v⟫ = -⟪u, A v⟫)
    (hAb : ∀ i, A (b i) = θ i • b (σ i)) (ω : ⋀[ℝ]^p E) :
    ‖wedgeDeriv p A ω‖ ^ 2 ≤ (Fintype.card ι - p : ℕ) * (1 / 2 * ∑ i, θ i ^ 2) * ‖ω‖ ^ 2 := by
  classical
  have hnn : 0 ≤ ((Fintype.card ι - p : ℕ) : ℝ) * (1 / 2 * ∑ i, θ i ^ 2) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
  have h := wedgeDeriv_sq_le_of_rowsum b A hA
    (Real.sqrt ((Fintype.card ι - p : ℕ) * (1 / 2 * ∑ i, θ i ^ 2)))
    (Real.sqrt_nonneg _) (fun s ↦ ?_) ω
  · rwa [Real.sq_sqrt hnn] at h
  · have hrow := sum_abs_inner_wedgeDeriv_frame_le b A (fun y ↦ by
      have := hA y y
      linarith [real_inner_comm y (A y)]) s.1 s.2
    have hε : b.exteriorPower p s = ιMulti ℝ p (frame b s.1 s.2) := by
      rw [exteriorPower_basis_apply]; rfl
    rw [hε]
    exact hrow.trans (rowsum_le_of_normal_form_dual b σ θ hσ A hA hAb s.1 s.2)

end Adapted

/-- **Dual form of Petersen–Wink Lemma 2.2 (c).** For `Ξ ∈ ⋀²E` and `L = φ Ξ`,
`‖D_L ω‖² ≤ (n - p) ‖Ξ‖² ‖ω‖²` on `⋀^p E` (`n = dim E`, natural subtraction). -/
theorem norm_sq_wedgeDeriv_soMap_le_dual (Ξ : ⋀[ℝ]^2 E) (p : ℕ) (ω : ⋀[ℝ]^p E) :
    ‖wedgeDeriv p (soMap Ξ) ω‖ ^ 2 ≤ ((finrank ℝ E - p : ℕ) : ℝ) * ‖Ξ‖ ^ 2 * ‖ω‖ ^ 2 := by
  obtain ⟨N, b, σ, θ, hσ, hAb⟩ := exists_skew_normal_form (soMap Ξ) (soMap_skew Ξ)
  have h := wedgeDeriv_sq_le_adapted_dual b σ θ hσ (soMap Ξ) (soMap_skew Ξ) hAb ω
  have h2 := norm_sq_eq_half_sum Ξ b
  have h3 : ∑ i, ‖soMap Ξ (b i)‖ ^ 2 = ∑ i, θ i ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
    rw [hAb, norm_smul, mul_pow, b.norm_eq_one, Real.norm_eq_abs, sq_abs]
    ring
  rw [h3] at h2
  rw [h2, finrank_eq_card_basis b.toBasis]
  exact h

end RicciGeometry
