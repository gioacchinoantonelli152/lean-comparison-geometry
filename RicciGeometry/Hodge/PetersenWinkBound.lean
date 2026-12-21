module

public import RicciGeometry.Hodge.PetersenWinkNF
public import RicciGeometry.Hodge.PetersenWinkAdapted
public import RicciGeometry.CurvatureOperator.SoMap

/-!
# Petersen–Wink Lemma 2.2 (c): `‖D_{φ Ξ} ω‖² ≤ p ‖Ξ‖² ‖ω‖²`

Lecture notes, proof of Theorem 5.11 (p. 28), Petersen–Wink [Lemma 2.2 (c)].  Here `‖Ξ‖` is the norm
of `Ξ ∈ ⋀²V` (unit `Ξ` corresponds to a rotation generator `φ Ξ` with `‖φ Ξ‖_HS² = 2`), so with
`|L| := ‖Ξ‖`, `L = φ Ξ`, the estimate reads `|L ω|² ≤ p |ω|² |L|²`.  Proof: normal form of the
skew operator `φ Ξ` (`PetersenWinkNF`) and the Schur-test estimate of `PetersenWinkAdapted`.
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

theorem sum_abs_filter_le (σ : ι → ι) (θ : ι → ℝ) (hσ : ∀ i, σ (σ i) = i)
    (hθ : ∀ i, θ (σ i) ^ 2 = θ i ^ 2) (s : Finset ι) {p : ℕ} (hs : s.card = p) :
    ∑ x ∈ s.filter (fun x ↦ σ x ∉ s), |θ x| ≤ Real.sqrt (p * (1 / 2 * ∑ i, θ i ^ 2)) := by
  set S := s.filter (fun x ↦ σ x ∉ s) with hS
  have hσinj : Function.Injective σ := Function.LeftInverse.injective hσ
  have h1 : (∑ x ∈ S, |θ x|) ^ 2 ≤ S.card * ∑ x ∈ S, θ x ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun x ↦ |θ x|)
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] using this
  have h2 : (S.card : ℝ) ≤ p := by
    rw [← hs]; exact_mod_cast Finset.card_filter_le _ _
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
  have h5 : (∑ x ∈ S, |θ x|) ^ 2 ≤ p * (1 / 2 * ∑ i, θ i ^ 2) :=
    h1.trans (mul_le_mul h2 h3 h4 (Nat.cast_nonneg _))
  exact (le_abs_self _).trans (Real.abs_le_sqrt h5)

end Combinatorics

section Adapted

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {p : ℕ}

theorem theta_sq_symm (b : OrthonormalBasis ι ℝ E) (σ : ι → ι) (θ : ι → ℝ)
    (hσ : ∀ i, σ (σ i) = i) (A : E →ₗ[ℝ] E) (hA : ∀ u v : E, ⟪A u, v⟫ = -⟪u, A v⟫)
    (hAb : ∀ i, A (b i) = θ i • b (σ i)) (x : ι) : θ (σ x) ^ 2 = θ x ^ 2 := by
  have h := hA (b (σ x)) (b x)
  rw [hAb, hAb, hσ, real_inner_smul_left, real_inner_smul_right, inner_basis_eq_ite,
    inner_basis_eq_ite] at h
  simp only [ite_true] at h
  have h' : θ (σ x) = -θ x := by simpa using h
  rw [h']; ring

/-- Row-sum bound of the matrix of `D_A` in the basis `b.exteriorPower p`, from the normal form. -/
theorem rowsum_le_of_normal_form (b : OrthonormalBasis ι ℝ E) (σ : ι → ι) (θ : ι → ℝ)
    (hσ : ∀ i, σ (σ i) = i) (A : E →ₗ[ℝ] E) (hA : ∀ u v : E, ⟪A u, v⟫ = -⟪u, A v⟫)
    (hAb : ∀ i, A (b i) = θ i • b (σ i)) (s : Finset ι) (hs : s.card = p) :
    ∑ a : Fin p, ∑ c ∈ sᶜ, |⟪b c, A (frame b s hs a)⟫| ≤
      Real.sqrt (p * (1 / 2 * ∑ i, θ i ^ 2)) := by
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
  exact sum_abs_filter_le σ θ hσ hθ s hs

/-- **Adapted-basis estimate.** -/
theorem wedgeDeriv_sq_le_adapted (b : OrthonormalBasis ι ℝ E) (σ : ι → ι) (θ : ι → ℝ)
    (hσ : ∀ i, σ (σ i) = i) (A : E →ₗ[ℝ] E) (hA : ∀ u v : E, ⟪A u, v⟫ = -⟪u, A v⟫)
    (hAb : ∀ i, A (b i) = θ i • b (σ i)) (ω : ⋀[ℝ]^p E) :
    ‖wedgeDeriv p A ω‖ ^ 2 ≤ p * (1 / 2 * ∑ i, θ i ^ 2) * ‖ω‖ ^ 2 := by
  classical
  have hnn : 0 ≤ (p : ℝ) * (1 / 2 * ∑ i, θ i ^ 2) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
  have h := wedgeDeriv_sq_le_of_rowsum b A hA (Real.sqrt (p * (1 / 2 * ∑ i, θ i ^ 2)))
    (Real.sqrt_nonneg _) (fun s ↦ ?_) ω
  · rwa [Real.sq_sqrt hnn] at h
  · have hrow := sum_abs_inner_wedgeDeriv_frame_le b A (fun y ↦ by
      have := hA y y
      linarith [real_inner_comm y (A y)]) s.1 s.2
    have hε : b.exteriorPower p s = ιMulti ℝ p (frame b s.1 s.2) := by
      rw [exteriorPower_basis_apply]; rfl
    rw [hε]
    exact hrow.trans (rowsum_le_of_normal_form b σ θ hσ A hA hAb s.1 s.2)

end Adapted

section Norm

theorem sum_norm_sq_apply_eq {ι ι' : Type*} [Fintype ι] [Fintype ι'] (A : E →ₗ[ℝ] E)
    (hA : ∀ u v : E, ⟪A u, v⟫ = -⟪u, A v⟫) (b : OrthonormalBasis ι ℝ E)
    (b' : OrthonormalBasis ι' ℝ E) : ∑ i, ‖A (b i)‖ ^ 2 = ∑ j, ‖A (b' j)‖ ^ 2 := by
  have h1 : ∀ i, ‖A (b i)‖ ^ 2 = ∑ j, ⟪b' j, A (b i)⟫ ^ 2 := fun i ↦ by
    rw [← b'.sum_sq_norm_inner_left (A (b i))]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
  have h2 : ∀ j, ‖A (b' j)‖ ^ 2 = ∑ i, ⟪b' j, A (b i)⟫ ^ 2 := fun j ↦ by
    rw [← b.sum_sq_norm_inner_left (A (b' j))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have e : ⟪b' j, A (b i)⟫ = -⟪b i, A (b' j)⟫ := by rw [real_inner_comm, hA]
    rw [Real.norm_eq_abs, sq_abs, e, neg_sq, real_inner_comm]
  simp_rw [h1, h2]
  exact Finset.sum_comm

theorem norm_sq_eq_half_sum (Ξ : ⋀[ℝ]^2 E) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    ‖Ξ‖ ^ 2 = 1 / 2 * ∑ i, ‖soMap Ξ (b i)‖ ^ 2 := by
  obtain ⟨e, he⟩ : ∃ e, e = stdOrthonormalBasis ℝ E := ⟨_, rfl⟩
  rw [← sum_norm_sq_apply_eq (soMap Ξ) (soMap_skew Ξ) e b]
  have h1 : ∀ j, ⟪wedge2 (e j) (soMap Ξ (e j)), Ξ⟫ = ‖soMap Ξ (e j)‖ ^ 2 := fun j ↦ by
    rw [real_inner_comm, ← neg_neg ⟪Ξ, wedge2 (e j) (soMap Ξ (e j))⟫, ← inner_soMap_apply,
      soMap_skew, ← real_inner_self_eq_norm_sq]
    simp
  have h2 : ⟪Ξ, Ξ⟫ = ⟪soInv (soMap Ξ), Ξ⟫ := by rw [soInv_soMap]
  rw [← real_inner_self_eq_norm_sq, h2, soInv_apply, real_inner_smul_left, ← he, sum_inner]
  simp only [h1]

/-- **Petersen–Wink Lemma 2.2 (c)** (lecture notes, proof of Theorem 5.11): for `Ξ ∈ ⋀²E` and
`L = φ Ξ ∈ so(E)`, `‖D_L ω‖² ≤ p ‖ω‖² ‖Ξ‖²` on `⋀^p E`. -/
theorem norm_sq_wedgeDeriv_soMap_le (Ξ : ⋀[ℝ]^2 E) (p : ℕ) (ω : ⋀[ℝ]^p E) :
    ‖wedgeDeriv p (soMap Ξ) ω‖ ^ 2 ≤ p * ‖Ξ‖ ^ 2 * ‖ω‖ ^ 2 := by
  obtain ⟨N, b, σ, θ, hσ, hAb⟩ := exists_skew_normal_form (soMap Ξ) (soMap_skew Ξ)
  have h := wedgeDeriv_sq_le_adapted b σ θ hσ (soMap Ξ) (soMap_skew Ξ) hAb ω
  have h2 := norm_sq_eq_half_sum Ξ b
  have h3 : ∑ i, ‖soMap Ξ (b i)‖ ^ 2 = ∑ i, θ i ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
    rw [hAb, norm_smul, mul_pow, b.norm_eq_one, Real.norm_eq_abs, sq_abs]
    ring
  rw [h3] at h2
  rw [h2]
  exact h

end Norm

end RicciGeometry
