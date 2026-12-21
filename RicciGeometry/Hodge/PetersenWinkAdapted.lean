module

public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import RicciGeometry.CurvatureOperator.PetersenWink

/-!
# Petersen–Wink Lemma 2.2 (c), adapted-basis estimate

If `A` is skew-adjoint and `b` is an orthonormal basis with `A (b x) = θ x • b (σ x)` for an
involution `σ`, then `‖D_A ω‖² ≤ p · (½ ∑ θ²) · ‖ω‖²` on `⋀^p`.  The proof is a Schur test for
the matrix of `D_A` in the orthonormal basis `b.exteriorPower p`.
-/

@[expose] public section

noncomputable section

open Module exteriorPower
open scoped RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [LinearOrder ι] {p : ℕ}

theorem exteriorPower_basis_apply (b : OrthonormalBasis ι ℝ E) (t : Set.powersetCard ι p) :
    b.exteriorPower p t = ιMulti ℝ p (b ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm t)) := by
  rw [← OrthonormalBasis.coe_toBasis, OrthonormalBasis.toBasis_exteriorPower,
    exteriorPower.basis_apply]
  rfl

theorem inner_ιMulti_basis_int (b : OrthonormalBasis ι ℝ E) (f g : Fin p → ι) :
    ∃ z : ℤ, ⟪ιMulti ℝ p (b ∘ f), ιMulti ℝ p (b ∘ g)⟫ = z := by
  classical
  refine ⟨(Matrix.of fun i j : Fin p ↦ if f j = g i then (1 : ℤ) else 0).det, ?_⟩
  rw [inner_ιMulti_ιMulti]
  have h := RingHom.map_det (Int.castRingHom ℝ)
    (Matrix.of fun i j : Fin p ↦ if f j = g i then (1 : ℤ) else 0)
  rw [eq_intCast] at h
  refine Eq.trans ?_ h.symm
  congr 1
  ext i j
  simp [inner_basis_eq_ite]

theorem sum_abs_inner_le_one (b : OrthonormalBasis ι ℝ E) {g : Fin p → ι}
    (hg : Function.Injective g) :
    ∑ t, |⟪b.exteriorPower p t, ιMulti ℝ p (b ∘ g)⟫| ≤ 1 := by
  classical
  set v := ιMulti ℝ p (b ∘ g) with hv
  have hv1 : ‖v‖ = 1 := by
    have h : ⟪v, v⟫ = 1 := by
      rw [hv, inner_ιMulti_ιMulti]
      have : (Matrix.of fun i j : Fin p ↦ ⟪(b ∘ g) j, (b ∘ g) i⟫) = 1 := by
        ext i j
        simp [Matrix.one_apply, inner_basis_eq_ite, hg.eq_iff, eq_comm]
      rw [this, Matrix.det_one]
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg v]
  have hpars := (b.exteriorPower p).sum_sq_norm_inner_right v
  have hterm : ∀ t, |⟪b.exteriorPower p t, v⟫| = ⟪b.exteriorPower p t, v⟫ ^ 2 := fun t ↦ by
    obtain ⟨z, hz⟩ := inner_ιMulti_basis_int b (⇑(Set.powersetCard.ofFinEmbEquiv.symm t)) g
    rw [exteriorPower_basis_apply, hz]
    have hle : |⟪b.exteriorPower p t, v⟫| ≤ 1 := by
      calc _ ≤ ‖b.exteriorPower p t‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ = 1 := by rw [(b.exteriorPower p).norm_eq_one, hv1, one_mul]
    rw [exteriorPower_basis_apply, hz] at hle
    have h1 : |z| ≤ 1 := by exact_mod_cast hle
    rcases abs_le.mp h1 with ⟨h2, h3⟩
    interval_cases z <;> simp
  calc ∑ t, |⟪b.exteriorPower p t, v⟫| = ∑ t, ⟪b.exteriorPower p t, v⟫ ^ 2 :=
        Finset.sum_congr rfl fun t _ ↦ hterm t
    _ = ‖v‖ ^ 2 := by
        rw [← hpars]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
    _ ≤ 1 := by rw [hv1]; norm_num

omit [Fintype ι] in
theorem injective_update_orderEmb {s : Finset ι} (hs : s.card = p) (a : Fin p) {c : ι}
    (hc : c ∉ s) : Function.Injective (Function.update (⇑(s.orderEmbOfFin hs)) a c) := by
  intro i j h
  by_cases hi : i = a <;> by_cases hj : j = a
  · rw [hi, hj]
  · subst hi
    rw [Function.update_self, Function.update_of_ne hj] at h
    exact absurd (by rw [h]; exact s.orderEmbOfFin_mem hs j) hc
  · subst hj
    rw [Function.update_self, Function.update_of_ne hi] at h
    exact absurd (by rw [← h]; exact s.orderEmbOfFin_mem hs i) hc
  · rw [Function.update_of_ne hi, Function.update_of_ne hj] at h
    exact (s.orderEmbOfFin hs).injective h

theorem sum_abs_inner_wedgeDeriv_frame_le (b : OrthonormalBasis ι ℝ E) (A : E →ₗ[ℝ] E)
    (hA : ∀ y, ⟪A y, y⟫ = 0) (s : Finset ι) (hs : s.card = p) :
    ∑ t, |⟪b.exteriorPower p t, wedgeDeriv p A (ιMulti ℝ p (frame b s hs))⟫| ≤
      ∑ a : Fin p, ∑ c ∈ sᶜ, |⟪b c, A (frame b s hs a)⟫| := by
  classical
  rw [wedgeDeriv_frame_of_skew b s hs A hA]
  set ε := b.exteriorPower p
  have hv : ∀ a, ∀ c ∈ sᶜ,
      ∑ t, |⟪ε t, ιMulti ℝ p (Function.update (frame b s hs) a (b c))⟫| ≤ 1 := by
    intro a c hc
    have : Function.update (frame b s hs) a (b c) =
        b ∘ Function.update (⇑(s.orderEmbOfFin hs)) a c := by
      rw [Function.comp_update]; rfl
    rw [this]
    exact sum_abs_inner_le_one b (injective_update_orderEmb hs a (Finset.mem_compl.mp hc))
  calc ∑ t, |⟪ε t, ∑ a, ∑ c ∈ sᶜ, ⟪b c, A (frame b s hs a)⟫ •
          ιMulti ℝ p (Function.update (frame b s hs) a (b c))⟫|
      ≤ ∑ t, ∑ a, ∑ c ∈ sᶜ, |⟪b c, A (frame b s hs a)⟫| *
          |⟪ε t, ιMulti ℝ p (Function.update (frame b s hs) a (b c))⟫| := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        simp_rw [inner_sum, inner_smul_right]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
        rw [abs_mul]
    _ = ∑ a, ∑ c ∈ sᶜ, |⟪b c, A (frame b s hs a)⟫| *
          ∑ t, |⟪ε t, ιMulti ℝ p (Function.update (frame b s hs) a (b c))⟫| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun c hc ↦ by
        calc _ ≤ |⟪b c, A (frame b s hs a)⟫| * 1 :=
              mul_le_mul_of_nonneg_left (hv a c hc) (abs_nonneg _)
          _ = _ := mul_one _

/-- Schur test in the form needed here. -/
theorem schur_sq_le {K : Type*} [Fintype K] (M : K → K → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hrow : ∀ s, ∑ t, |M t s| ≤ R) (hcol : ∀ t, ∑ s, |M t s| ≤ R) (c : K → ℝ) :
    ∑ t, (∑ s, M t s * c s) ^ 2 ≤ R ^ 2 * ∑ s, c s ^ 2 := by
  have h1 : ∀ t, (∑ s, M t s * c s) ^ 2 ≤ R * ∑ s, |M t s| * c s ^ 2 := fun t ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun s ↦ Real.sqrt |M t s|)
      (fun s ↦ Real.sqrt |M t s| * |c s|)
    have e1 : ∑ s, Real.sqrt |M t s| * (Real.sqrt |M t s| * |c s|) = ∑ s, |M t s| * |c s| :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
    have e2 : ∑ s, Real.sqrt |M t s| ^ 2 = ∑ s, |M t s| :=
      Finset.sum_congr rfl fun s _ ↦ Real.sq_sqrt (abs_nonneg _)
    have e3 : ∑ s, (Real.sqrt |M t s| * |c s|) ^ 2 = ∑ s, |M t s| * c s ^ 2 :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
    rw [e1, e2, e3] at hcs
    have h2 : (∑ s, M t s * c s) ^ 2 ≤ (∑ s, |M t s| * |c s|) ^ 2 := by
      rw [← sq_abs (∑ s, M t s * c s)]
      refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans ?_) 2
      exact Finset.sum_le_sum fun s _ ↦ by rw [abs_mul]
    have h3 : 0 ≤ ∑ s, |M t s| * c s ^ 2 :=
      Finset.sum_nonneg fun s _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)
    calc _ ≤ _ := h2
      _ ≤ _ := hcs
      _ ≤ R * ∑ s, |M t s| * c s ^ 2 := mul_le_mul_of_nonneg_right (hcol t) h3
  calc ∑ t, (∑ s, M t s * c s) ^ 2 ≤ ∑ t, R * ∑ s, |M t s| * c s ^ 2 :=
        Finset.sum_le_sum fun t _ ↦ h1 t
    _ = R * ∑ s, c s ^ 2 * ∑ t, |M t s| := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
    _ ≤ R * ∑ s, c s ^ 2 * R := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) hR
        exact mul_le_mul_of_nonneg_left (hrow s) (sq_nonneg _)
    _ = R ^ 2 * ∑ s, c s ^ 2 := by
        rw [← Finset.sum_mul]; ring

theorem wedgeDeriv_sq_le_of_rowsum (b : OrthonormalBasis ι ℝ E) (A : E →ₗ[ℝ] E)
    (hA : ∀ u v : E, ⟪A u, v⟫ = -⟪u, A v⟫) (R : ℝ) (hR : 0 ≤ R)
    (hrow : ∀ s : Set.powersetCard ι p,
      ∑ t, |⟪b.exteriorPower p t, wedgeDeriv p A (b.exteriorPower p s)⟫| ≤ R)
    (ω : ⋀[ℝ]^p E) : ‖wedgeDeriv p A ω‖ ^ 2 ≤ R ^ 2 * ‖ω‖ ^ 2 := by
  set ε := b.exteriorPower p
  set M : Set.powersetCard ι p → Set.powersetCard ι p → ℝ :=
    fun t s ↦ ⟪ε t, wedgeDeriv p A (ε s)⟫ with hM
  have hskew : ∀ t s, M t s = -M s t := fun t s ↦ by
    simp only [hM]
    rw [← real_inner_comm, inner_wedgeDeriv_skew A hA]
  have hcol : ∀ t, ∑ s, |M t s| ≤ R := fun t ↦ by
    have : ∑ s, |M t s| = ∑ s, |M s t| :=
      Finset.sum_congr rfl fun s _ ↦ by rw [hskew, abs_neg]
    rw [this]; exact hrow t
  have hcoord : ∀ t, ⟪ε t, wedgeDeriv p A ω⟫ = ∑ s, M t s * ⟪ε s, ω⟫ := fun t ↦ by
    conv_lhs => rw [← ε.sum_repr' ω]
    simp only [map_sum, map_smul, inner_sum, inner_smul_right, hM]
    exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  have hS := schur_sq_le M R hR hrow hcol (fun s ↦ ⟪ε s, ω⟫)
  have e1 : ‖wedgeDeriv p A ω‖ ^ 2 = ∑ t, (∑ s, M t s * ⟪ε s, ω⟫) ^ 2 := by
    rw [← ε.sum_sq_norm_inner_right]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, hcoord]
  have e2 : ‖ω‖ ^ 2 = ∑ s, ⟪ε s, ω⟫ ^ 2 := by
    rw [← ε.sum_sq_norm_inner_right]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [e1, e2]
  exact hS

end RicciGeometry
