module

public import RicciGeometry.Forms.Metric

/-!
# Pointwise algebra behind the Weitzenböck formula and `δ² = 0`

Everything here is linear algebra over a generic inner product
space `V` with an orthonormal basis `b`:

* `lap_alg`: with `H i j − H j i = C i j`,
  `Σ_j ε_j(−Σ_i ι_i H_{ji}) + (−Σ_i ι_i Σ_j ε_j H_{ij}) = −Σ_i H_{ii} + Σ_{ij} ε_i ι_j C_{ji}`;
* `lap_alg_zero`: the same in degree `0`;
* `sum_interior_derivAct_curv`: `Σ_{ij} ι_i ι_j D_{R(e_i,e_j)} α = 0` for an algebraic curvature
  tensor `R` (first Bianchi identity and the pair symmetry), the heart of `δ² = 0`.
-/

@[expose] public section

noncomputable section

open Function
open scoped RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

section LapAlg

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}

/-- The algebra of `Δ_H = dδ + δd` against the Hessian, degree `p + 1`. -/
theorem lap_alg (b : OrthonormalBasis ι ℝ V) (H C : ι → ι → V [⋀^Fin (p + 1)]→L[ℝ] ℝ)
    (hC : ∀ i j, H i j - H j i = C i j) :
    (∑ j, wedge1 (innerSL ℝ (b j)) (-∑ i, interior (b i) (H j i))) +
        -∑ i, interior (b i) (∑ j, wedge1 (innerSL ℝ (b j)) (H i j)) =
      -∑ i, H i i + ∑ i, ∑ j, wedge1 (innerSL ℝ (b i)) (interior (b j) (C j i)) := by
  have key : ∀ i j, interior (b i) (wedge1 (innerSL ℝ (b j)) (H i j)) =
      (if j = i then (1 : ℝ) else 0) • H i j - wedge1 (innerSL ℝ (b j)) (interior (b i) (H i j)) :=
    fun i j ↦ eq_sub_of_add_eq (interior_wedge1_innerSL_add b j i (H i j))
  have e1 : (∑ j, wedge1 (innerSL ℝ (b j)) (-∑ i, interior (b i) (H j i))) =
      -∑ j, ∑ i, wedge1 (innerSL ℝ (b j)) (interior (b i) (H j i)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [wedge1_neg_right, wedge1_sum_right]
  have e2 : (∑ i, interior (b i) (∑ j, wedge1 (innerSL ℝ (b j)) (H i j))) =
      ∑ i, ∑ j, ((if j = i then (1 : ℝ) else 0) • H i j -
        wedge1 (innerSL ℝ (b j)) (interior (b i) (H i j))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [interior_sum]
    exact Finset.sum_congr rfl fun j _ ↦ key i j
  have e3 : (∑ i, ∑ j, (if j = i then (1 : ℝ) else 0) • H i j) = ∑ i, H i i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  have e4 : (∑ i, ∑ j, wedge1 (innerSL ℝ (b i)) (interior (b j) (C j i))) =
      (∑ i, ∑ j, wedge1 (innerSL ℝ (b j)) (interior (b i) (H i j))) -
        ∑ j, ∑ i, wedge1 (innerSL ℝ (b j)) (interior (b i) (H j i)) := by
    have : (∑ i, ∑ j, wedge1 (innerSL ℝ (b i)) (interior (b j) (C j i))) =
        ∑ i, ∑ j, (wedge1 (innerSL ℝ (b i)) (interior (b j) (H j i)) -
          wedge1 (innerSL ℝ (b i)) (interior (b j) (H i j))) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [← hC j i, interior_sub, wedge1_sub_right]
    rw [this]
    simp only [Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_comm
  rw [e1, e2, e4]
  simp only [Finset.sum_sub_distrib, e3]
  abel

/-- The algebra of `Δ_H = δd` against the Hessian, degree `0`. -/
theorem lap_alg_zero (b : OrthonormalBasis ι ℝ V) (H : ι → ι → V [⋀^Fin 0]→L[ℝ] ℝ) :
    -∑ i, interior (b i) (∑ j, wedge1 (innerSL ℝ (b j)) (H i j)) = -∑ i, H i i := by
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [interior_sum]
  simp only [interior_wedge1_innerSL_zero]
  simp

end LapAlg

section Delta2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `ι_a ι_b = −ι_b ι_a`. -/
theorem interior_interior_swap {p : ℕ} (a c : V) (α : V [⋀^Fin (p + 2)]→L[ℝ] ℝ) :
    interior a (interior c α) = -interior c (interior a α) := by
  ext w
  simp only [interior_apply, ContinuousAlternatingMap.neg_apply]
  have h := α.toAlternatingMap.map_swap (Matrix.vecCons a (Matrix.vecCons c w))
    (i := (0 : Fin (p + 2))) (j := 1)
    (by intro h; have := congrArg Fin.val h; simp at this)
  have e : (Matrix.vecCons a (Matrix.vecCons c w) : Fin (p + 2) → V) ∘ Equiv.swap 0 1 =
      Matrix.vecCons c (Matrix.vecCons a w) := by
    ext k
    refine Fin.cases ?_ (fun k ↦ ?_) k
    · simp
    · refine Fin.cases ?_ (fun k ↦ ?_) k
      · simp
      · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff])]
        simp
  rw [e] at h
  exact h

omit [DecidableEq ι] in
/-- `ι_v α = Σ_l ⟪b_l, v⟫ ι_{b_l} α` for an orthonormal basis. -/
theorem interior_expand {p : ℕ} (b : OrthonormalBasis ι ℝ V) (v : V)
    (α : V [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    interior v α = ∑ l, ⟪b l, v⟫ • interior (b l) α := by
  let L : V →ₗ[ℝ] (V [⋀^Fin p]→L[ℝ] ℝ) :=
    { toFun := fun v ↦ interior v α
      map_add' := fun u v ↦ interior_add_left u v α
      map_smul' := fun c v ↦ interior_smul_left c v α }
  have h := congrArg L (b.sum_repr' v)
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h.symm

theorem derivAct_sum_left {p : ℕ} {κ : Type*} (s : Finset κ) (A : κ → V →L[ℝ] V)
    (α : V [⋀^Fin p]→L[ℝ] ℝ) :
    derivAct (∑ k ∈ s, A k) α = ∑ k ∈ s, derivAct (A k) α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [derivAct_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, derivAct_add, ih]

omit [DecidableEq ι] in
/-- `D_A α = Σ_k e^k ∧ ι_{A e_k} α` in positive degree. -/
theorem derivAct_expand {p : ℕ} (b : OrthonormalBasis ι ℝ V) (A : V →L[ℝ] V)
    (α : V [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    derivAct A α = ∑ k, wedge1 (innerSL ℝ (b k)) (interior (A (b k)) α) := by
  simp only [wedge1_interior_eq_derivAct]
  rw [← derivAct_sum_left, sum_innerSL_smulRight b A]

theorem derivAct_zero_degree (A : V →L[ℝ] V) (β : V [⋀^Fin 0]→L[ℝ] ℝ) : derivAct A β = 0 := by
  ext w; simp [derivAct_apply]

omit [DecidableEq ι] in
theorem sum_antisym {W : Type*} [AddCommGroup W] [Module ℝ W] (f : ι → ι → W)
    (hf : ∀ i j, f j i = -f i j) : ∑ i, ∑ j, f i j = 0 := by
  have h : ∑ i, ∑ j, f i j = -∑ i, ∑ j, f i j := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hf i j
  have h2 : (2 : ℝ) • ∑ i, ∑ j, f i j = 0 := by
    rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

omit [DecidableEq ι] in
theorem sum3_cyc {W : Type*} [AddCommGroup W] [Module ℝ W] (c : ι → ι → ι → ℝ) (G : ι → ι → ι → W)
    (hc : ∀ i j l, c i j l + c j l i + c l i j = 0) (hG : ∀ i j l, G j l i = G i j l) :
    ∑ i, ∑ j, ∑ l, c i j l • G i j l = 0 := by
  have rot : ∀ f : ι → ι → ι → W, ∑ i, ∑ j, ∑ l, f j l i = ∑ i, ∑ j, ∑ l, f i j l := fun f ↦ by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
  set S := ∑ i, ∑ j, ∑ l, c i j l • G i j l with hS
  have t1 : ∑ i, ∑ j, ∑ l, c j l i • G i j l = S := by
    have e : ∑ i, ∑ j, ∑ l, c j l i • G i j l = ∑ i, ∑ j, ∑ l, c j l i • G j l i :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl
        fun l _ ↦ by rw [hG i j l]
    rw [e, rot (fun i j l ↦ c i j l • G i j l)]
  have t2 : ∑ i, ∑ j, ∑ l, c l i j • G i j l = S := by
    have e : ∑ i, ∑ j, ∑ l, c l i j • G i j l = ∑ i, ∑ j, ∑ l, c l i j • G j l i :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl
        fun l _ ↦ by rw [hG i j l]
    rw [e, rot (fun a b d ↦ c b d a • G a b d)]
    exact t1
  have h : ∑ i, ∑ j, ∑ l, (c i j l • G i j l + c j l i • G i j l + c l i j • G i j l) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    rw [← add_smul, ← add_smul, hc, zero_smul]
  simp only [Finset.sum_add_distrib, t1, t2] at h
  have h3 : (3 : ℝ) • S = 0 := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
    exact h
  exact (smul_eq_zero.mp h3).resolve_left (by norm_num)

/-- `ι_i ι_j D_A α = D_A(ι_i ι_j α) + ι_{A e_i} ι_j α + ι_i ι_{A e_j} α`. -/
theorem interior_interior_derivAct {q : ℕ} (A : V →L[ℝ] V) (u v : V)
    (α : V [⋀^Fin (q + 2)]→L[ℝ] ℝ) :
    interior u (interior v (derivAct A α)) =
      derivAct A (interior u (interior v α)) + interior (A u) (interior v α) +
        interior u (interior (A v) α) := by
  rw [interior_derivAct A v α, interior_add, interior_derivAct A u (interior v α)]

section Bianchi

variable [FiniteDimensional ℝ V]

omit [DecidableEq ι] in
theorem curv_cyc (R : AlgCurvatureTensor V) (b : OrthonormalBasis ι ℝ V) (k i j l : ι) :
    ⟪b l, LinearMap.toContinuousLinearMap (R.op (b i) (b j)) (b k)⟫ +
      ⟪b i, LinearMap.toContinuousLinearMap (R.op (b j) (b l)) (b k)⟫ +
      ⟪b j, LinearMap.toContinuousLinearMap (R.op (b l) (b i)) (b k)⟫ = 0 := by
  have h1 : ∀ u v w : V, ⟪w, R u v (b k)⟫ = -⟪b k, R u v w⟫ := fun u v w ↦ by
    have a1 := R.skew u v (b k) w
    have c1 := real_inner_comm (R u v (b k)) w
    have c2 := real_inner_comm (b k) (R u v w)
    linarith
  show ⟪b l, R (b i) (b j) (b k)⟫ + ⟪b i, R (b j) (b l) (b k)⟫ + ⟪b j, R (b l) (b i) (b k)⟫ = 0
  rw [h1, h1, h1, ← neg_add, ← neg_add, ← inner_add_right, ← inner_add_right,
    R.bianchi (b i) (b j) (b l)]
  simp

omit [DecidableEq ι] in
theorem curv_sym2 (R : AlgCurvatureTensor V) (b : OrthonormalBasis ι ℝ V) (j l : ι) :
    ∑ i, ⟪b l, LinearMap.toContinuousLinearMap (R.op (b i) (b j)) (b i)⟫ =
      ∑ i, ⟪b j, LinearMap.toContinuousLinearMap (R.op (b i) (b l)) (b i)⟫ := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  show ⟪b l, R (b i) (b j) (b i)⟫ = ⟪b j, R (b i) (b l) (b i)⟫
  have a1 := R.pair_symm (b i) (b j) (b i) (b l)
  have c1 := real_inner_comm (R (b i) (b j) (b i)) (b l)
  have c2 := real_inner_comm (R (b i) (b l) (b i)) (b j)
  linarith

omit [DecidableEq ι] in
theorem curv_sym3 (R : AlgCurvatureTensor V) (b : OrthonormalBasis ι ℝ V) (i l : ι) :
    ∑ j, ⟪b l, LinearMap.toContinuousLinearMap (R.op (b i) (b j)) (b j)⟫ =
      ∑ j, ⟪b i, LinearMap.toContinuousLinearMap (R.op (b l) (b j)) (b j)⟫ := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  show ⟪b l, R (b i) (b j) (b j)⟫ = ⟪b i, R (b l) (b j) (b j)⟫
  have a1 := R.pair_symm (b i) (b j) (b j) (b l)
  have a2 := R.skew (b j) (b l) (b i) (b j)
  have a3 : ⟪R (b l) (b j) (b j), b i⟫ = -⟪R (b j) (b l) (b j), b i⟫ := by
    rw [R.antisymm (b l) (b j) (b j), inner_neg_left]
  have c1 := real_inner_comm (R (b i) (b j) (b j)) (b l)
  have c2 := real_inner_comm (R (b l) (b j) (b j)) (b i)
  have c3 := real_inner_comm (b i) (R (b j) (b l) (b j))
  linarith

/-- **First Bianchi identity on forms**: `Σ_{ij} ι_i ι_j D_{R(e_i,e_j)} α = 0`. -/
theorem sum_interior_derivAct_curv {q : ℕ} (b : OrthonormalBasis ι ℝ V) (R : AlgCurvatureTensor V)
    (α : V [⋀^Fin (q + 2)]→L[ℝ] ℝ) :
    ∑ i, ∑ j, interior (b i) (interior (b j)
      (derivAct (LinearMap.toContinuousLinearMap (R.op (b i) (b j))) α)) = 0 := by
  set A : ι → ι → V →L[ℝ] V := fun i j ↦ LinearMap.toContinuousLinearMap (R.op (b i) (b j))
    with hAdef
  simp only [interior_interior_derivAct, Finset.sum_add_distrib]
  have P2 : ∑ i, ∑ j, interior (A i j (b i)) (interior (b j) α) = 0 := by
    have e : ∀ i j, interior (A i j (b i)) (interior (b j) α) =
        ∑ l, ⟪b l, A i j (b i)⟫ • interior (b l) (interior (b j) α) :=
      fun i j ↦ interior_expand b _ _
    simp only [e]
    rw [Finset.sum_comm]
    have e2 : ∀ j, ∑ i, ∑ l, ⟪b l, A i j (b i)⟫ • interior (b l) (interior (b j) α) =
        ∑ l, (∑ i, ⟪b l, A i j (b i)⟫) • interior (b l) (interior (b j) α) := fun j ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ (Finset.sum_smul ..).symm
    simp only [e2]
    refine sum_antisym (fun j l ↦ (∑ i, ⟪b l, A i j (b i)⟫) • interior (b l) (interior (b j) α))
      fun j l ↦ ?_
    show (∑ i, ⟪b j, A i l (b i)⟫) • interior (b j) (interior (b l) α) =
      -((∑ i, ⟪b l, A i j (b i)⟫) • interior (b l) (interior (b j) α))
    rw [← curv_sym2 R b j l, interior_interior_swap (b j) (b l) α, smul_neg]
  have P3 : ∑ i, ∑ j, interior (b i) (interior (A i j (b j)) α) = 0 := by
    have e : ∀ i j, interior (b i) (interior (A i j (b j)) α) =
        ∑ l, ⟪b l, A i j (b j)⟫ • interior (b i) (interior (b l) α) := fun i j ↦ by
      rw [interior_expand b (A i j (b j)) α, interior_sum]
      exact Finset.sum_congr rfl fun l _ ↦ interior_smul _ _ _
    simp only [e]
    have e2 : ∀ i, ∑ j, ∑ l, ⟪b l, A i j (b j)⟫ • interior (b i) (interior (b l) α) =
        ∑ l, (∑ j, ⟪b l, A i j (b j)⟫) • interior (b i) (interior (b l) α) := fun i ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ (Finset.sum_smul ..).symm
    simp only [e2]
    refine sum_antisym (fun i l ↦ (∑ j, ⟪b l, A i j (b j)⟫) • interior (b i) (interior (b l) α))
      fun i l ↦ ?_
    show (∑ j, ⟪b i, A l j (b j)⟫) • interior (b l) (interior (b i) α) =
      -((∑ j, ⟪b l, A i j (b j)⟫) • interior (b i) (interior (b l) α))
    rw [← curv_sym3 R b i l, interior_interior_swap (b l) (b i) α, smul_neg]
  have P1 : ∑ i, ∑ j, derivAct (A i j) (interior (b i) (interior (b j) α)) = 0 := by
    cases q with
    | zero =>
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ derivAct_zero_degree _ _
    | succ r =>
      have e : ∀ i j, derivAct (A i j) (interior (b i) (interior (b j) α)) =
          ∑ k, ∑ l, ⟪b l, A i j (b k)⟫ •
            wedge1 (innerSL ℝ (b k)) (interior (b l) (interior (b i) (interior (b j) α))) :=
        fun i j ↦ by
          rw [derivAct_expand b]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [interior_expand b (A i j (b k)), wedge1_sum_right]
          exact Finset.sum_congr rfl fun l _ ↦ wedge1_smul_right _ _ _
      simp only [e]
      have e2 : ∑ i, ∑ j, ∑ k, ∑ l, ⟪b l, A i j (b k)⟫ •
          wedge1 (innerSL ℝ (b k)) (interior (b l) (interior (b i) (interior (b j) α))) =
          ∑ k, ∑ i, ∑ j, ∑ l, ⟪b l, A i j (b k)⟫ •
          wedge1 (innerSL ℝ (b k)) (interior (b l) (interior (b i) (interior (b j) α))) := by
        exact (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans Finset.sum_comm
      rw [e2]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      refine sum3_cyc (fun i j l ↦ ⟪b l, A i j (b k)⟫)
        (fun i j l ↦ wedge1 (innerSL ℝ (b k))
          (interior (b l) (interior (b i) (interior (b j) α)))) (fun i j l ↦ curv_cyc R b k i j l)
        fun i j l ↦ ?_
      show wedge1 (innerSL ℝ (b k)) (interior (b i) (interior (b j) (interior (b l) α))) =
        wedge1 (innerSL ℝ (b k)) (interior (b l) (interior (b i) (interior (b j) α)))
      rw [interior_interior_swap (b j) (b l) α, interior_neg,
        interior_interior_swap (b i) (b l) (interior (b j) α), neg_neg]
  rw [P1, P2, P3]
  simp

/-- `Σ_{ij} ι_i ι_j H_{ij} = 0` when `H_{ij} − H_{ji} = −D_{R(e_i,e_j)} α` (this is `δ² = 0`). -/
theorem sum_interior_interior_hess {q : ℕ} (b : OrthonormalBasis ι ℝ V) (R : AlgCurvatureTensor V)
    (α : V [⋀^Fin (q + 2)]→L[ℝ] ℝ) (H : ι → ι → V [⋀^Fin (q + 2)]→L[ℝ] ℝ)
    (hH : ∀ i j, H i j - H j i =
      -derivAct (LinearMap.toContinuousLinearMap (R.op (b i) (b j))) α) :
    ∑ i, ∑ j, interior (b i) (interior (b j) (H i j)) = 0 := by
  set S := ∑ i, ∑ j, interior (b i) (interior (b j) (H i j)) with hS
  set T := ∑ i, ∑ j, interior (b i) (interior (b j) (H j i)) with hT
  have hST : S - T = 0 := by
    have : S - T = ∑ i, ∑ j, -interior (b i) (interior (b j)
        (derivAct (LinearMap.toContinuousLinearMap (R.op (b i) (b j))) α)) := by
      rw [hS, hT, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← interior_sub, ← interior_sub, hH, interior_neg, interior_neg]
    rw [this]
    simp only [Finset.sum_neg_distrib, sum_interior_derivAct_curv b R α, neg_zero]
  have hST' : S = -T := by
    rw [hS, hT, Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact interior_interior_swap (b j) (b i) _
  have hS2 : S = T := sub_eq_zero.mp hST
  have h2 : (2 : ℝ) • S = 0 := by
    rw [two_smul]; nth_rewrite 2 [hS2]; rw [hST']; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

end Bianchi

end Delta2

end RicciGeometry
