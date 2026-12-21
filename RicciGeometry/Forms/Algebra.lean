module

public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Pointwise algebra of covectors: `θ ∧ η`, `ι_v α`, and the derivation action

Pointwise linear algebra on `V [⋀^Fin p]→L[ℝ] ℝ`:
`wedge1 θ η = θ ∧ η` with the determinant convention,
`interior v α = ι_v α`, `derivAct A α = ∑ᵢ α(…, A wᵢ, …)`, and the identities

* `ι_v (θ ∧ η) + θ ∧ ι_v η = θ(v) η`,  and for an orthonormal basis `ι_j ε_i + ε_i ι_j = δ_{ij}`;
* `θ ∧ ι_v α = derivAct (w ↦ θ(w) v) α`;
* derivation rules for `derivAct`;
* `∑ⱼ (innerSL (b j)).smulRight (L (b j)) = L` for an orthonormal basis `b`.
-/

@[expose] public section

noncomputable section

open Function
open scoped RealInnerProductSpace

namespace RicciGeometry

section Defs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `θ ∧ η` for a `1`-form `θ`. -/
def wedge1 {p : ℕ} (θ : V →L[ℝ] ℝ) (η : V [⋀^Fin p]→L[ℝ] ℝ) : V [⋀^Fin (p + 1)]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin (θ.smulRight η)

/-- Interior product `ι_v α`. -/
def interior {p : ℕ} (v : V) (α : V [⋀^Fin (p + 1)]→L[ℝ] ℝ) : V [⋀^Fin p]→L[ℝ] ℝ :=
  α.curryLeft v

/-- Derivation action of an endomorphism `A` on a form: `∑ᵢ α(…, A wᵢ, …)`. -/
def derivAct {p : ℕ} (A : V →L[ℝ] V) (α : V [⋀^Fin p]→L[ℝ] ℝ) : V [⋀^Fin p]→L[ℝ] ℝ :=
  α.fderivCompContinuousLinearMap (ContinuousLinearMap.id ℝ V) A

variable {p : ℕ}

theorem wedge1_apply (θ : V →L[ℝ] ℝ) (η : V [⋀^Fin p]→L[ℝ] ℝ) (w : Fin (p + 1) → V) :
    wedge1 θ η w = ∑ i : Fin (p + 1), (-1) ^ (i : ℕ) • (θ (w i) • η (i.removeNth w)) := by
  simp [wedge1, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

theorem interior_apply (v : V) (α : V [⋀^Fin (p + 1)]→L[ℝ] ℝ) (w : Fin p → V) :
    interior v α w = α (Matrix.vecCons v w) := rfl

theorem derivAct_apply (A : V →L[ℝ] V) (α : V [⋀^Fin p]→L[ℝ] ℝ) (w : Fin p → V) :
    derivAct A α w = ∑ i : Fin p, α (Function.update w i (A (w i))) := by
  simp only [derivAct, ContinuousAlternatingMap.fderivCompContinuousLinearMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  ext j
  by_cases h : j = i <;> simp [h]

theorem derivAct_add (A B : V →L[ℝ] V) (α : V [⋀^Fin p]→L[ℝ] ℝ) :
    derivAct (A + B) α = derivAct A α + derivAct B α := by
  ext w
  simp only [derivAct_apply, ContinuousAlternatingMap.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [add_apply]
  have := α.toAlternatingMap.map_update_add w i (A (w i)) (B (w i))
  simp

theorem derivAct_smul (c : ℝ) (A : V →L[ℝ] V) (α : V [⋀^Fin p]→L[ℝ] ℝ) :
    derivAct (c • A) α = c • derivAct A α := by
  ext w
  simp only [derivAct_apply, ContinuousAlternatingMap.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have := α.toAlternatingMap.map_update_smul w i c (A (w i))
  simp

theorem derivAct_neg (A : V →L[ℝ] V) (α : V [⋀^Fin p]→L[ℝ] ℝ) :
    derivAct (-A) α = -derivAct A α := by
  ext w
  rw [ContinuousAlternatingMap.neg_apply, derivAct_apply, derivAct_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.neg_apply]
  exact α.toAlternatingMap.map_update_neg w i (A (w i))

theorem derivAct_zero_left (α : V [⋀^Fin p]→L[ℝ] ℝ) : derivAct 0 α = 0 := by
  ext w
  simp [derivAct_apply]

theorem derivAct_add_right (A : V →L[ℝ] V) (α β : V [⋀^Fin p]→L[ℝ] ℝ) :
    derivAct A (α + β) = derivAct A α + derivAct A β := by
  ext w
  simp [derivAct_apply, Finset.sum_add_distrib]

theorem derivAct_smul_right (A : V →L[ℝ] V) (c : ℝ) (α : V [⋀^Fin p]→L[ℝ] ℝ) :
    derivAct A (c • α) = c • derivAct A α := by
  ext w
  simp [derivAct_apply, Finset.mul_sum]

theorem derivAct_neg_right (A : V →L[ℝ] V) (α : V [⋀^Fin p]→L[ℝ] ℝ) :
    derivAct A (-α) = -derivAct A α := by
  ext w
  simp [derivAct_apply]

theorem derivAct_sub_right (A : V →L[ℝ] V) (α β : V [⋀^Fin p]→L[ℝ] ℝ) :
    derivAct A (α - β) = derivAct A α - derivAct A β := by
  rw [sub_eq_add_neg, derivAct_add_right, derivAct_neg_right, ← sub_eq_add_neg]

theorem derivAct_sum_right {ι : Type*} (s : Finset ι) (A : V →L[ℝ] V)
    (f : ι → V [⋀^Fin p]→L[ℝ] ℝ) :
    derivAct A (∑ i ∈ s, f i) = ∑ i ∈ s, derivAct A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext w; simp [derivAct_apply]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, derivAct_add_right, ih]

/-! ### Linearity of `wedge1` and `interior` -/

theorem wedge1_add_right (θ : V →L[ℝ] ℝ) (η η' : V [⋀^Fin p]→L[ℝ] ℝ) :
    wedge1 θ (η + η') = wedge1 θ η + wedge1 θ η' := by
  ext w
  simp only [ContinuousAlternatingMap.add_apply, wedge1_apply, smul_eq_mul, zsmul_eq_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem wedge1_smul_right (θ : V →L[ℝ] ℝ) (c : ℝ) (η : V [⋀^Fin p]→L[ℝ] ℝ) :
    wedge1 θ (c • η) = c • wedge1 θ η := by
  ext w
  simp only [wedge1_apply, ContinuousAlternatingMap.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [smul_eq_mul, zsmul_eq_mul]
  ring

theorem wedge1_neg_right (θ : V →L[ℝ] ℝ) (η : V [⋀^Fin p]→L[ℝ] ℝ) :
    wedge1 θ (-η) = -wedge1 θ η := by
  ext w
  simp [wedge1_apply]

theorem wedge1_sub_right (θ : V →L[ℝ] ℝ) (η η' : V [⋀^Fin p]→L[ℝ] ℝ) :
    wedge1 θ (η - η') = wedge1 θ η - wedge1 θ η' := by
  rw [sub_eq_add_neg, wedge1_add_right, wedge1_neg_right, ← sub_eq_add_neg]

theorem wedge1_sum_right {ι : Type*} (s : Finset ι) (θ : V →L[ℝ] ℝ)
    (f : ι → V [⋀^Fin p]→L[ℝ] ℝ) : wedge1 θ (∑ i ∈ s, f i) = ∑ i ∈ s, wedge1 θ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext w; simp [wedge1_apply]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, wedge1_add_right, ih]

theorem wedge1_add_left (θ θ' : V →L[ℝ] ℝ) (η : V [⋀^Fin p]→L[ℝ] ℝ) :
    wedge1 (θ + θ') η = wedge1 θ η + wedge1 θ' η := by
  ext w
  simp only [ContinuousAlternatingMap.add_apply, wedge1_apply, smul_eq_mul, zsmul_eq_mul,
    ← Finset.sum_add_distrib, ContinuousLinearMap.add_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem wedge1_smul_left (c : ℝ) (θ : V →L[ℝ] ℝ) (η : V [⋀^Fin p]→L[ℝ] ℝ) :
    wedge1 (c • θ) η = c • wedge1 θ η := by
  ext w
  simp only [wedge1_apply, ContinuousAlternatingMap.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [smul_eq_mul, zsmul_eq_mul, ContinuousLinearMap.smul_apply]
  ring

theorem interior_add (v : V) (α β : V [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    interior v (α + β) = interior v α + interior v β := by
  ext w; simp [interior_apply]

theorem interior_smul (v : V) (c : ℝ) (α : V [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    interior v (c • α) = c • interior v α := by
  ext w; simp [interior_apply]

theorem interior_neg (v : V) (α : V [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    interior v (-α) = -interior v α := by
  ext w; simp [interior_apply]

theorem interior_sub (v : V) (α β : V [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    interior v (α - β) = interior v α - interior v β := by
  ext w; simp [interior_apply]

theorem interior_sum {ι : Type*} (s : Finset ι) (v : V)
    (f : ι → V [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    interior v (∑ i ∈ s, f i) = ∑ i ∈ s, interior v (f i) := by
  ext w; simp [interior_apply]

theorem interior_add_left (v v' : V) (α : V [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    interior (v + v') α = interior v α + interior v' α := by
  ext w
  simp only [interior_apply, ContinuousAlternatingMap.add_apply]
  have e : ∀ u : V, (Matrix.vecCons u w : Fin (p + 1) → V) =
      Function.update (Matrix.vecCons 0 w) 0 u := fun u ↦ (Fin.update_cons_zero _ _ _).symm
  rw [e (v + v'), e v, e v']
  exact α.toAlternatingMap.map_update_add _ 0 v v'

theorem interior_smul_left (c : ℝ) (v : V) (α : V [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    interior (c • v) α = c • interior v α := by
  ext w
  simp only [interior_apply, ContinuousAlternatingMap.smul_apply]
  have e : ∀ u : V, (Matrix.vecCons u w : Fin (p + 1) → V) =
      Function.update (Matrix.vecCons 0 w) 0 u := fun u ↦ (Fin.update_cons_zero _ _ _).symm
  rw [e (c • v), e v]
  exact α.toAlternatingMap.map_update_smul _ 0 c v

/-! ### The basic identities -/

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem removeNth_succ_cons (v : V) (w : Fin (p + 1) → V) (j : Fin (p + 1)) :
    (Fin.succ j).removeNth (Matrix.vecCons v w) = Matrix.vecCons v (j.removeNth w) := by
  ext k
  refine Fin.cases ?_ (fun k ↦ ?_) k
  · simp [Fin.removeNth_apply]
  · simp [Fin.removeNth_apply, Fin.succ_succAbove_succ]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem tail_vecCons (v : V) (w : Fin (p + 1) → V) : Fin.tail (Matrix.vecCons v w) = w := by
  ext k; simp [Fin.tail]

/-- `θ ∧ ι_v α = D_{w ↦ θ(w) v} α`. -/
theorem wedge1_interior_eq_derivAct (θ : V →L[ℝ] ℝ) (v : V)
    (α : V [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    wedge1 θ (interior v α) = derivAct (θ.smulRight v) α := by
  ext w
  rw [wedge1_apply, derivAct_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : α (Function.update w i (θ (w i) • v)) =
      θ (w i) • α (Function.update w i v) := by
    have := α.toAlternatingMap.map_update_smul w i (θ (w i)) v
    simp
  have h2 : α (Function.update w i v) = (-1) ^ (i : ℕ) • α (Matrix.vecCons v (i.removeNth w)) := by
    rw [← Fin.insertNth_removeNth, α.map_insertNth]
  simp only [ContinuousLinearMap.smulRight_apply, h1, h2, interior_apply, smul_eq_mul,
    zsmul_eq_mul]
  ring

/-- `ι_v (θ ∧ η) + θ ∧ ι_v η = θ(v) η` (the printed identity `ι_X(θ ∧ η) = θ(X) η − θ ∧ ι_X η`). -/
theorem interior_wedge1_add (θ : V →L[ℝ] ℝ) (v : V) (η : V [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    interior v (wedge1 θ η) + wedge1 θ (interior v η) = θ v • η := by
  ext w
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply]
  rw [interior_apply, wedge1_apply, wedge1_apply, Fin.sum_univ_succ]
  simp only [interior_apply, Fin.val_zero, pow_zero, one_smul, Fin.removeNth_zero, Fin.val_succ,
    removeNth_succ_cons, Matrix.cons_val_zero, Matrix.cons_val_succ, smul_eq_mul,
    zsmul_eq_mul, tail_vecCons, pow_succ, mul_neg, mul_one, neg_mul, Finset.sum_neg_distrib,
    Int.cast_neg, Int.cast_one, Int.cast_pow, Int.cast_one]
  ring

/-- Degree-zero case: `ι_v (θ ∧ η) = θ(v) η` for a `0`-form `η`. -/
theorem interior_wedge1_zero (θ : V →L[ℝ] ℝ) (v : V) (η : V [⋀^Fin 0]→L[ℝ] ℝ) :
    interior v (wedge1 θ η) = θ v • η := by
  ext w
  simp only [interior_apply, ContinuousAlternatingMap.smul_apply]
  rw [wedge1_apply]
  simp

/-- Two forms of positive degree with equal interior products are equal. -/
theorem ext_interior {α β : V [⋀^Fin (p + 1)]→L[ℝ] ℝ} (h : ∀ v, interior v α = interior v β) :
    α = β := by
  ext w
  have e : (Matrix.vecCons (w 0) (Fin.tail w) : Fin (p + 1) → V) = w := Fin.cons_self_tail w
  have := congrArg (fun γ : V [⋀^Fin p]→L[ℝ] ℝ ↦ γ (Fin.tail w)) (h (w 0))
  simpa only [interior_apply, e] using this

/-- `ι_v (D_A α) = D_A (ι_v α) + ι_{A v} α`. -/
theorem interior_derivAct (A : V →L[ℝ] V) (v : V) (α : V [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    interior v (derivAct A α) = derivAct A (interior v α) + interior (A v) α := by
  ext w
  rw [interior_apply, derivAct_apply, Fin.sum_univ_succ, ContinuousAlternatingMap.add_apply,
    derivAct_apply, interior_apply]
  rw [add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.cons_val_succ, interior_apply]
    congr 1
    simp [Matrix.vecCons]
  · simp only [Matrix.cons_val_zero]
    congr 1
    simp [Matrix.vecCons]

/-- `D_A (ι_v α) = ι_v (D_A α) - ι_{A v} α`. -/
theorem derivAct_interior (A : V →L[ℝ] V) (v : V) (α : V [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    derivAct A (interior v α) = interior v (derivAct A α) - interior (A v) α := by
  rw [interior_derivAct]; abel

/-- Derivation rule `D_A (θ ∧ η) = (θ ∘ A) ∧ η + θ ∧ D_A η`. -/
theorem derivAct_wedge1 (A : V →L[ℝ] V) (θ : V →L[ℝ] ℝ) :
    ∀ {q : ℕ} (η : V [⋀^Fin q]→L[ℝ] ℝ),
      derivAct A (wedge1 θ η) = wedge1 (θ.comp A) η + wedge1 θ (derivAct A η) := by
  intro q
  induction q with
  | zero =>
    intro η
    ext w
    simp [derivAct_apply, wedge1_apply, Fin.removeNth_zero]
  | succ r ih =>
    intro η
    refine ext_interior fun v ↦ ?_
    rw [interior_derivAct, interior_add]
    have h1 := interior_wedge1_add θ v η
    have h2 := interior_wedge1_add (θ.comp A) v η
    have h3 := interior_wedge1_add θ v (derivAct A η)
    have h4 := interior_wedge1_add θ (A v) η
    have h5 := ih (interior v η)
    have h6 := interior_derivAct A v η
    have e1 : interior v (wedge1 θ η) = θ v • η - wedge1 θ (interior v η) :=
      eq_sub_of_add_eq h1
    have e2 : interior v (wedge1 (θ.comp A) η) = (θ.comp A) v • η - wedge1 (θ.comp A) (interior v η) :=
      eq_sub_of_add_eq h2
    have e3 : interior v (wedge1 θ (derivAct A η)) =
        θ v • derivAct A η - wedge1 θ (interior v (derivAct A η)) := eq_sub_of_add_eq h3
    have e4 : interior (A v) (wedge1 θ η) = θ (A v) • η - wedge1 θ (interior (A v) η) :=
      eq_sub_of_add_eq h4
    rw [e1, derivAct_sub_right, derivAct_smul_right, h5, e2, e3, h6, wedge1_add_right, e4]
    simp only [ContinuousLinearMap.comp_apply]
    abel

/-- `∑ⱼ (innerSL (b j)).smulRight (L (b j)) = L` for an orthonormal basis `b`. -/
theorem sum_innerSL_smulRight {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : V →L[ℝ] F) :
    ∑ j, (innerSL ℝ (b j)).smulRight (L (b j)) = L := by
  ext x
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  conv_rhs => rw [← b.sum_repr' x]
  simp only [map_sum, map_smul]

/-- `ι_j ε_i + ε_i ι_j = δ_{ij}` on forms of positive degree, for an orthonormal basis. -/
theorem interior_wedge1_innerSL_add {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ V) (i j : ι)
    (η : V [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    interior (b j) (wedge1 (innerSL ℝ (b i)) η) + wedge1 (innerSL ℝ (b i)) (interior (b j) η) =
      (if i = j then (1 : ℝ) else 0) • η := by
  rw [interior_wedge1_add, innerSL_apply_apply, orthonormal_iff_ite.mp b.orthonormal]

/-- `ι_j ε_i = δ_{ij}` on `0`-forms, for an orthonormal basis. -/
theorem interior_wedge1_innerSL_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ V) (i j : ι)
    (η : V [⋀^Fin 0]→L[ℝ] ℝ) :
    interior (b j) (wedge1 (innerSL ℝ (b i)) η) = (if i = j then (1 : ℝ) else 0) • η := by
  rw [interior_wedge1_zero, innerSL_apply_apply, orthonormal_iff_ite.mp b.orthonormal]

end Defs

end RicciGeometry
