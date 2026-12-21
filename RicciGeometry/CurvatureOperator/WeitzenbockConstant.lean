module

public import RicciGeometry.CurvatureOperator.ConstantCurvature
public import RicciGeometry.Curvature.Sectional
public import IntermediateCurvature.Foundations.CurvatureAlgebraRiemann

/-!
# Exercise 4.6 (3): the Weitzenböck term in constant curvature (lecture notes, p. 21)

If the
sectional curvature is the constant `k` on orthonormal pairs (`R.sect`, resp. `sect x` on a
manifold), then `R_p = k p (n - p) Id` as linear maps on `⋀[ℝ]^p T_xM`, for every `p`.

By `constCurv_of_sect`, `R(e_i, e_j) = k (r_ji - r_ij)` with `r_ij = rankOne e_i e_j`; the proof
computes `∑_{ij} D(r_ij) D(r_ji) = (n p - p (p - 1)) Id` and `∑_{ij} D(r_ij)² = p Id` on the
generators `ιMulti v`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Module exteriorPower
open scoped Manifold ContDiff RealInnerProductSpace

namespace RicciGeometry

set_option linter.unusedSectionVars false

open IntermediateCurvature

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {p : ℕ} {ι : Type*} [Fintype ι]

/-- The two-slot map `(y, z) ↦ ιMulti (v with slot a replaced by y and slot a' by z)`. -/
private def twoSlot (v : Fin p → E) {a a' : Fin p} (h : a ≠ a') :
    E →ₗ[ℝ] E →ₗ[ℝ] ⋀[ℝ]^p E :=
  LinearMap.mk₂ ℝ (fun y z ↦ ιMulti ℝ p (Function.update (Function.update v a y) a' z))
    (fun y y' z ↦ by
      simp only [Function.update_comm h]
      exact (ιMulti ℝ p).map_update_add _ _ _ _)
    (fun c y z ↦ by
      simp only [Function.update_comm h]
      exact (ιMulti ℝ p).map_update_smul _ _ _ _)
    (fun y z z' ↦ (ιMulti ℝ p).map_update_add _ _ _ _)
    (fun c y z ↦ (ιMulti ℝ p).map_update_smul _ _ _ _)

private lemma twoSlot_apply (v : Fin p → E) {a a' : Fin p} (h : a ≠ a') (y z : E) :
    twoSlot v h y z = ιMulti ℝ p (Function.update (Function.update v a y) a' z) := rfl

/-- Slot-wise composition of two derivations on a decomposable `p`-vector. -/
private lemma wedgeDeriv_comp_ιMulti (A B : E →ₗ[ℝ] E) (v : Fin p → E) :
    wedgeDeriv p A (wedgeDeriv p B (ιMulti ℝ p v)) =
      ∑ a, ∑ a', ιMulti ℝ p (Function.update (Function.update v a (B (v a))) a'
        (A (Function.update v a (B (v a)) a'))) := by
  rw [wedgeDeriv_ιMulti, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [wedgeDeriv_ιMulti]

private lemma ιMulti_update_sum {κ : Type*} (x : Fin p → E) (a : Fin p) (t : Finset κ)
    (y : κ → E) :
    ∑ k ∈ t, ιMulti ℝ p (Function.update x a (y k)) =
      ιMulti ℝ p (Function.update x a (∑ k ∈ t, y k)) := by
  have := ιMulti_update_linear x a t (fun _ ↦ (1 : ℝ)) y
  simpa using this.symm

private lemma sum_sum_update (x : Fin p → E) (a : Fin p) (X : ι → ι → E) :
    ∑ i, ∑ j, ιMulti ℝ p (Function.update x a (X i j)) =
      ιMulti ℝ p (Function.update x a (∑ i, ∑ j, X i j)) := by
  simp_rw [ιMulti_update_sum]

variable (b : OrthonormalBasis ι ℝ E) (v : Fin p → E)

private lemma vec_diag_cross (w : E) :
    ∑ i, ∑ j, rankOne (b i) (b j) (rankOne (b j) (b i) w) = (Fintype.card ι : ℝ) • w := by
  have h : ∀ i j, rankOne (b i) (b j) (rankOne (b j) (b i) w) = ⟪b j, w⟫ • b j := by
    intro i j
    simp [rankOne_apply]
  simp_rw [h]
  simp only [OrthonormalBasis.sum_repr', Finset.sum_const, Finset.card_univ]
  rw [Nat.cast_smul_eq_nsmul]

private lemma vec_diag_same (w : E) :
    ∑ i, ∑ j, rankOne (b i) (b j) (rankOne (b i) (b j) w) = w := by
  classical
  have h : ∀ i j, rankOne (b i) (b j) (rankOne (b i) (b j) w) =
      (if i = j then ⟪b i, w⟫ else 0) • b j := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [rankOne_apply]
    · simp [rankOne_apply, hij]
  simp_rw [h, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact b.sum_repr' w

/-- Diagonal slots of `∑_{ij} D(r_ij) D(r_ji)`. -/
private lemma diag_cross (a : Fin p) :
    ∑ i, ∑ j, ιMulti ℝ p (Function.update (Function.update v a (rankOne (b j) (b i) (v a))) a
      (rankOne (b i) (b j) (Function.update v a (rankOne (b j) (b i) (v a)) a))) =
      (Fintype.card ι : ℝ) • ιMulti ℝ p v := by
  classical
  simp only [Function.update_idem, Function.update_self]
  rw [sum_sum_update, vec_diag_cross b, (ιMulti ℝ p).map_update_smul, Function.update_eq_self]

/-- Diagonal slots of `∑_{ij} D(r_ij)²`. -/
private lemma diag_same (a : Fin p) :
    ∑ i, ∑ j, ιMulti ℝ p (Function.update (Function.update v a (rankOne (b i) (b j) (v a))) a
      (rankOne (b i) (b j) (Function.update v a (rankOne (b i) (b j) (v a)) a))) =
      ιMulti ℝ p v := by
  classical
  simp only [Function.update_idem, Function.update_self]
  rw [sum_sum_update, vec_diag_same b, Function.update_eq_self]

/-- Off-diagonal slots of `∑_{ij} D(r_ij) D(r_ji)`: a transposition, hence `- ιMulti v`. -/
private lemma offdiag_cross {a a' : Fin p} (h : a ≠ a') :
    ∑ i, ∑ j, ιMulti ℝ p (Function.update (Function.update v a (rankOne (b j) (b i) (v a))) a'
      (rankOne (b i) (b j) (Function.update v a (rankOne (b j) (b i) (v a)) a'))) =
      -ιMulti ℝ p v := by
  classical
  simp only [Function.update_of_ne h.symm]
  change ∑ i, ∑ j, twoSlot v h (rankOne (b j) (b i) (v a)) (rankOne (b i) (b j) (v a')) = _
  have key : twoSlot v h (v a') (v a) =
      ∑ i, ∑ j, ⟪b i, v a'⟫ • ⟪b j, v a⟫ • twoSlot v h (b i) (b j) := by
    conv_lhs => rw [← b.sum_repr' (v a'), ← b.sum_repr' (v a)]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
  have hswap : Function.update (Function.update v a (v a')) a' (v a) = v ∘ Equiv.swap a a' := by
    funext l
    by_cases h1 : l = a'
    · subst h1; simp
    · by_cases h2 : l = a
      · subst h2; simp [Function.update_of_ne h1]
      · simp [Function.update_of_ne h1, Function.update_of_ne h2,
          Equiv.swap_apply_of_ne_of_ne h2 h1]
  have h3 : twoSlot v h (v a') (v a) = -ιMulti ℝ p v := by
    rw [twoSlot_apply, hswap]
    exact (ιMulti ℝ p).map_swap v h
  rw [← h3, key]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [rankOne_apply, map_smul, LinearMap.smul_apply]

/-- Off-diagonal slots of `∑_{ij} D(r_ij)²`: two multiples of the same vector, hence `0`. -/
private lemma offdiag_same {a a' : Fin p} (h : a ≠ a') :
    ∑ i, ∑ j, ιMulti ℝ p (Function.update (Function.update v a (rankOne (b i) (b j) (v a))) a'
      (rankOne (b i) (b j) (Function.update v a (rankOne (b i) (b j) (v a)) a'))) = 0 := by
  classical
  simp only [Function.update_of_ne h.symm]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  change twoSlot v h (rankOne (b i) (b j) (v a)) (rankOne (b i) (b j) (v a')) = 0
  simp only [rankOne_apply, map_smul, LinearMap.smul_apply]
  have : twoSlot v h (b j) (b j) = 0 := by
    rw [twoSlot_apply]
    refine (ιMulti ℝ p).map_eq_zero_of_eq _ (i := a) (j := a') ?_ h
    simp [Function.update_of_ne h]
  rw [this]
  simp

private lemma sum_comm4 {κ M : Type*} [AddCommMonoid M] [Fintype κ] (f : ι → ι → κ → κ → M) :
    ∑ i, ∑ j, ∑ a, ∑ a', f i j a a' = ∑ a, ∑ a', ∑ i, ∑ j, f i j a a' := by
  have h1 : ∀ i, ∑ j, ∑ a, ∑ a', f i j a a' = ∑ a, ∑ a', ∑ j, f i j a a' := by
    intro i
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]

private lemma comp_cross :
    ∑ i, ∑ j, wedgeDeriv p (rankOne (b i) (b j)) (wedgeDeriv p (rankOne (b j) (b i))
      (ιMulti ℝ p v)) =
      ((Fintype.card ι : ℝ) * p - p * (p - 1)) • ιMulti ℝ p v := by
  classical
  simp only [wedgeDeriv_comp_ιMulti]
  rw [sum_comm4]
  have H : ∀ a a' : Fin p, ∑ i, ∑ j, ιMulti ℝ p (Function.update (Function.update v a
      (rankOne (b j) (b i) (v a))) a'
      (rankOne (b i) (b j) (Function.update v a (rankOne (b j) (b i) (v a)) a'))) =
      -ιMulti ℝ p v + if a = a' then ((Fintype.card ι : ℝ) • ιMulti ℝ p v + ιMulti ℝ p v) else 0 := by
    intro a a'
    by_cases h : a = a'
    · subst h
      rw [diag_cross b v a]
      simp
    · rw [offdiag_cross b v h]
      simp [h]
  simp only [H, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [nsmul_eq_mul, ← smul_assoc, smul_eq_mul]
  module

private lemma comp_same :
    ∑ i, ∑ j, wedgeDeriv p (rankOne (b i) (b j)) (wedgeDeriv p (rankOne (b i) (b j))
      (ιMulti ℝ p v)) = (p : ℝ) • ιMulti ℝ p v := by
  classical
  simp only [wedgeDeriv_comp_ιMulti]
  rw [sum_comm4]
  have H : ∀ a a' : Fin p, ∑ i, ∑ j, ιMulti ℝ p (Function.update (Function.update v a
      (rankOne (b i) (b j) (v a))) a'
      (rankOne (b i) (b j) (Function.update v a (rankOne (b i) (b j) (v a)) a'))) =
      if a = a' then ιMulti ℝ p v else 0 := by
    intro a a'
    by_cases h : a = a'
    · subst h
      rw [diag_same b v a]
      simp
    · rw [offdiag_same b v h]
      simp [h]
  simp only [H, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  rw [Nat.cast_smul_eq_nsmul]

/-- **Exercise 4.6 (3), algebraic form.** If `R.sect u v = k` for all orthonormal pairs, then
`R_p = k p (n - p) Id` on `⋀[ℝ]^p E`, `n = dim E`, for every `p`. -/
theorem exercise_4_6_three (R : AlgCurvatureTensor E) (k : ℝ)
    (hk : ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫ = 0 → R.sect u v = k) (p : ℕ) :
    weitzenbockCurvature p R =
      (k * p * ((finrank ℝ E : ℝ) - p)) • (LinearMap.id : ⋀[ℝ]^p E →ₗ[ℝ] ⋀[ℝ]^p E) := by
  classical
  set b := stdOrthonormalBasis ℝ E with hb
  have hop : ∀ i j, R.op (b i) (b j) =
      k • rankOne (b j) (b i) + (-k) • rankOne (b i) (b j) := by
    intro i j
    ext z
    simp [constCurv_of_sect R k hk, rankOne_apply, sub_eq_add_neg]
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.smul_apply, LinearMap.id_apply]
  rw [weitzenbockCurvature_eq_sum R b, weitzenbockSum]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, hop, wedgeDeriv_add, wedgeDeriv_smul,
    LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, Finset.sum_add_distrib,
    ← Finset.smul_sum]
  rw [comp_cross b v, comp_same b v]
  have hc : (Fintype.card (Fin (finrank ℝ E)) : ℝ) = finrank ℝ E := by simp
  simp only [Fintype.card_fin, smul_smul]
  rw [← add_smul]
  congr 1
  ring

end Algebra

section Manifold

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **Exercise 4.6 (3), manifold form.** If `sect ≡ k` on orthonormal pairs at every point of
`M`, then `R_p = k p (n - p) Id` on `⋀[ℝ]^p T_xM`, for every `x` and every `p`. -/
theorem exercise_4_6_three_manifold (k : ℝ)
    (hk : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, 𝔼 n) x), ‖v‖ = 1 → ‖w‖ = 1 →
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v w = 0 → sect x v w = k) (x : M) (p : ℕ) :
    weitzenbockCurvature p (curvTensor (E := 𝔼 n) x) =
      (k * p * ((n : ℝ) - p)) •
        (LinearMap.id : ⋀[ℝ]^p (TangentSpace 𝓘(ℝ, 𝔼 n) x) →ₗ[ℝ]
          ⋀[ℝ]^p (TangentSpace 𝓘(ℝ, 𝔼 n) x)) := by
  have h := exercise_4_6_three (curvTensor (E := 𝔼 n) x) k (fun u v hu hv huv ↦ hk x u v hu hv huv) p
  have hn : (finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) : ℝ) = n := by
    have : finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) = n := by
      change finrank ℝ (𝔼 n) = n
      simp
    exact_mod_cast this
  rwa [hn] at h

end Manifold

end RicciGeometry
