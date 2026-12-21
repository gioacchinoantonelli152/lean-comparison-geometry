module

public import RicciGeometry.Forms.Algebra

/-!
# Frame evaluation of contractions and wedge products

Pure linear algebra in an inner product space `V` with a family `e : Fin n → V` (orthonormal, or an
orthonormal basis).  Evaluating on frame tuples `fun l ↦ e (t l)`:

* `wsm_interior_tuple`: `(ι_{e_j} η)(e_t) = η(e_{(j,t)})`;
* `wsm_wedge1_tuple`: `(e^i ∧ η)(e_t) = ∑_k (-1)^k δ_{i, t_k} η(e_{t∖k})`;
* `wsm_derivAct_tuple`: `(A·η)(e_t) = ∑_r ∑_m ⟨e_m, A e_{t_r}⟩ η(e_{t[r↦m]})`.
-/

@[expose] public section

noncomputable section

open Function
open scoped InnerProductSpace RealInnerProductSpace

namespace RicciGeometry

section

set_option linter.unusedSectionVars false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}

theorem wsm_cons_frame (e : Fin n → V) {q : ℕ} (j : Fin n) (t : Fin q → Fin n) :
    (Matrix.vecCons (e j) (fun l ↦ e (t l)) : Fin (q + 1) → V) =
      fun l ↦ e ((Fin.cons j t : Fin (q + 1) → Fin n) l) := by
  funext l
  refine Fin.cases ?_ (fun r ↦ ?_) l <;> simp

theorem wsm_interior_tuple (e : Fin n → V) {q : ℕ} (j : Fin n) (t : Fin q → Fin n)
    (η : V [⋀^Fin (q + 1)]→L[ℝ] ℝ) :
    interior (e j) η (fun l ↦ e (t l)) = η (fun l ↦ e ((Fin.cons j t : Fin (q + 1) → Fin n) l)) := by
  rw [interior_apply, wsm_cons_frame]

theorem wsm_wedge1_tuple (e : Fin n → V) (he : ∀ j k, ⟪e j, e k⟫_ℝ = if j = k then 1 else 0)
    {q : ℕ} (i : Fin n) (t : Fin (q + 1) → Fin n) (η : V [⋀^Fin q]→L[ℝ] ℝ) :
    wedge1 (innerSL ℝ (e i)) η (fun l ↦ e (t l)) =
      ∑ k : Fin (q + 1), (-1 : ℝ) ^ (k : ℕ) *
        ((if i = t k then (1 : ℝ) else 0) * η (fun l ↦ e (Fin.removeNth k t l))) := by
  rw [wedge1_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [innerSL_apply_apply, he, smul_eq_mul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one]
  rfl

theorem wsm_update_frame (e : Fin n → V) {q : ℕ} (t : Fin q → Fin n) (r : Fin q) (m : Fin n) :
    Function.update (fun l ↦ e (t l)) r (e m) = fun l ↦ e (Function.update t r m l) := by
  funext l
  by_cases h : l = r <;> simp [h]

theorem wsm_derivAct_tuple (b : OrthonormalBasis (Fin n) ℝ V) {q : ℕ} (A : V →L[ℝ] V)
    (t : Fin q → Fin n) (η : V [⋀^Fin q]→L[ℝ] ℝ) :
    derivAct A η (fun l ↦ b (t l)) = ∑ r : Fin q, ∑ m : Fin n,
      ⟪b m, A (b (t r))⟫_ℝ * η (fun l ↦ b (Function.update t r m l)) := by
  classical
  rw [derivAct_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h1 : ∀ v : V, η.toMultilinearMap (Function.update (fun l ↦ b (t l)) r v) =
      ∑ m, ⟪b m, v⟫_ℝ * η.toMultilinearMap (Function.update (fun l ↦ b (t l)) r (b m)) := by
    intro v
    conv_lhs => rw [← b.sum_repr' v]
    rw [MultilinearMap.map_update_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MultilinearMap.map_update_smul, smul_eq_mul]
  refine (h1 _).trans (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [wsm_update_frame]
  rfl

end

end RicciGeometry
