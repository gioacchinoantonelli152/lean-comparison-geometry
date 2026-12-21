module

public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Pointwise curvature algebra (Definition 1.1, Lemma 2.4)

Source: G. Antonelli, *Universal Volume Growth Bounds from Positive Intermediate Curvature*,
arXiv 2608.14507v2 (SHA-256 `f2b6753e…909f`), Definition 1.1 (p. 1),
§2.1 curvature convention and Lemma 2.4, equations (7)–(8) (p. 5).

Everything here is the *algebra at one point*: `E` models a tangent space `T_xM` with its
inner product, and `R u v w` models `R(u,v)w` with the paper's convention
`R(X,Y)Z = ∇_X∇_Y Z - ∇_Y∇_X Z - ∇_[X,Y] Z`, `K_ab = ⟨R(e_a,e_b)e_b, e_a⟩`.

`p`-forms are modelled by `⋀[ℝ]^p E` with Mathlib's Gram-determinant inner product; the
metric identification `E ≃ E*` (orthonormal frame `e_a` ↔ coframe `β^a`) is an isometry
commuting with the curvature action, so this is the paper's `Λ^p T*_xM` up to that standard
identification.

The Weitzenböck curvature term `q_p(Rm)` of (6) is defined by the standard formula
`q_p(R) = ∑_{i,j} (e^j ∧ ι_{e_i}) ∘ R(e_i,e_j)`, where both factors act on `p`-vectors as
derivations; `e^j ∧ ι_{e_i}` is the derivation extension of `v ↦ ⟪e_i, v⟫ e_j`.
This file does **not** prove the Weitzenböck formula (6) itself.
-/

@[expose] public section

noncomputable section

-- Section-variable lint suppressed to keep the algebra in shared sections.
set_option linter.unusedSectionVars false

open scoped RealInnerProductSpace
open Module Finset exteriorPower

namespace IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Pair symmetry from the three curvature identities**, for an arbitrary real-valued
`F a b c d` (a model of `⟪R(a,b)c, d⟫`) that is skew in `(a, b)`, skew in `(c, d)` and satisfies
the first Bianchi identity in `(a, b, c)`. No linearity is assumed. -/
theorem pair_symm_of_identities {T : Type*} (F : T → T → T → T → ℝ)
    (hA : ∀ a b c d, F a b c d = -F b a c d) (hS : ∀ a b c d, F a b c d = -F a b d c)
    (hB : ∀ a b c d, F a b c d + F b c a d + F c a b d = 0) (u v w z : T) :
    F u v w z = F w z u v := by
  have b1 := hB u v w z; have b2 := hB v z u w; have b3 := hB z w v u; have b4 := hB w u z v
  have := hS u v w z; have := hS v w u z; have := hS w u v z
  have := hS v z u w; have := hS z u v w; have := hS u v z w
  have := hS z w v u; have := hS w v z u; have := hS v z w u
  have := hS w u z v; have := hS u z w v; have := hS z w u v
  have := hA u v w z; have := hA v w u z; have := hA w u v z
  have := hA v z u w; have := hA z u v w; have := hA u v z w
  have := hA z w v u; have := hA w v z u; have := hA v z w u
  have := hA w u z v; have := hA u z w v; have := hA z w u v
  have := hA w z u v; have := hA v u w z; have := hA u w v z
  have := hA z v u w; have := hA u z v w; have := hA v u z w
  have := hA w z v u; have := hA v w z u; have := hA z v w u
  have := hA u w z v; have := hA z u w v
  linarith

/-- An algebraic curvature tensor `R(u,v)w` on an inner product space: skew in `(u,v)`,
metric-skew (`R(u,v)` is skew-adjoint), and satisfying the first Bianchi identity.
The Riemann tensor of the Levi-Civita connection at a point has these properties. -/
structure AlgCurvatureTensor (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- `toFun u v w = R(u,v)w`. -/
  toFun : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E
  antisymm' : ∀ u v w, toFun u v w = -toFun v u w
  skew' : ∀ u v w z, ⟪toFun u v w, z⟫ = -⟪toFun u v z, w⟫
  bianchi' : ∀ u v w, toFun u v w + toFun v w u + toFun w u v = 0

namespace AlgCurvatureTensor

variable (R : AlgCurvatureTensor E)

instance : CoeFun (AlgCurvatureTensor E) (fun _ ↦ E → E → E → E) where
  coe R u v w := R.toFun u v w

lemma antisymm (u v w : E) : R u v w = -R v u w := R.antisymm' u v w

lemma skew (u v w z : E) : ⟪R u v w, z⟫ = -⟪R u v z, w⟫ := R.skew' u v w z

lemma inner_self_eq_zero (u v w : E) : ⟪R u v w, w⟫ = 0 := by
  have := R.skew u v w w; linarith

lemma self_eq_zero (u w : E) : R u u w = 0 := by
  have := R.antisymm u u w
  have h2 : (2 : ℝ) • R u u w = 0 := by rw [two_smul]; nth_rewrite 1 [this]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

lemma bianchi (u v w : E) : R u v w + R v w u + R w u v = 0 := R.bianchi' u v w

private lemma f_skew (a b c d : E) : ⟪R.toFun a b c, d⟫ = -⟪R.toFun a b d, c⟫ := R.skew' a b c d

private lemma f_anti (a b c d : E) : ⟪R.toFun a b c, d⟫ = -⟪R.toFun b a c, d⟫ := by
  rw [R.antisymm' a b c, inner_neg_left]

/-- Pair symmetry `⟪R(u,v)w, z⟫ = ⟪R(w,z)u, v⟫`, from the three axioms. -/
lemma pair_symm (u v w z : E) : ⟪R u v w, z⟫ = ⟪R w z u, v⟫ := by
  show ⟪R.toFun u v w, z⟫ = ⟪R.toFun w z u, v⟫
  have b1 := congrArg (fun t ↦ ⟪t, z⟫) (R.bianchi' u v w)
  have b2 := congrArg (fun t ↦ ⟪t, w⟫) (R.bianchi' v z u)
  have b3 := congrArg (fun t ↦ ⟪t, u⟫) (R.bianchi' z w v)
  have b4 := congrArg (fun t ↦ ⟪t, v⟫) (R.bianchi' w u z)
  simp only [inner_add_left, inner_zero_left] at b1 b2 b3 b4
  have := R.f_skew u v w z; have := R.f_skew v w u z; have := R.f_skew w u v z
  have := R.f_skew v z u w; have := R.f_skew z u v w; have := R.f_skew u v z w
  have := R.f_skew z w v u; have := R.f_skew w v z u; have := R.f_skew v z w u
  have := R.f_skew w u z v; have := R.f_skew u z w v; have := R.f_skew z w u v
  have := R.f_anti u v w z; have := R.f_anti v w u z; have := R.f_anti w u v z
  have := R.f_anti v z u w; have := R.f_anti z u v w; have := R.f_anti u v z w
  have := R.f_anti z w v u; have := R.f_anti w v z u; have := R.f_anti v z w u
  have := R.f_anti w u z v; have := R.f_anti u z w v; have := R.f_anti z w u v
  have := R.f_anti w z u v; have := R.f_anti v u w z; have := R.f_anti u w v z
  have := R.f_anti z v u w; have := R.f_anti u z v w; have := R.f_anti v u z w
  have := R.f_anti w z v u; have := R.f_anti v w z u; have := R.f_anti z v w u
  have := R.f_anti u w z v; have := R.f_anti z u w v
  linarith

/-- Sectional curvature `K(u,v) = ⟪R(u,v)v, u⟫` (paper §2.1; equals `Sect(u ∧ v)` for
orthonormal `u, v`). -/
def sect (u v : E) : ℝ := ⟪R u v v, u⟫

lemma sect_symm (u v : E) : R.sect u v = R.sect v u := by
  unfold sect; rw [R.pair_symm]

variable [FiniteDimensional ℝ E]

/-- Ricci curvature `Ric(u,v) = tr (w ↦ R(w,u)v)`. -/
def ricci (u v : E) : ℝ := LinearMap.trace ℝ E ((R.toFun.flip u).flip v)

omit [FiniteDimensional ℝ E] in
lemma ricci_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (u v : E) :
    R.ricci u v = ∑ i, ⟪R (b i) u v, b i⟫ := by
  rw [ricci, LinearMap.trace_eq_sum_inner _ b]
  refine Fintype.sum_congr _ _ fun i ↦ ?_
  rw [real_inner_comm]; rfl

omit [FiniteDimensional ℝ E] in
lemma ricci_self_eq_sum_sect {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (u : E) :
    R.ricci u u = ∑ i, R.sect u (b i) := by
  rw [R.ricci_eq_sum b]
  refine Fintype.sum_congr _ _ fun i ↦ ?_
  rw [sect, R.pair_symm]

lemma ricci_symm (u v : E) : R.ricci u v = R.ricci v u := by
  rw [R.ricci_eq_sum (stdOrthonormalBasis ℝ E), R.ricci_eq_sum (stdOrthonormalBasis ℝ E)]
  refine Fintype.sum_congr _ _ fun i ↦ ?_
  rw [R.pair_symm, R.antisymm, inner_neg_left, R.skew, neg_neg, R.pair_symm,
    R.antisymm, inner_neg_left, R.skew, neg_neg]

end AlgCurvatureTensor

/-! ## Derivation extension of an endomorphism to `⋀^p E` -/

section Derivation

variable {p : ℕ}

/-- The multilinear map `v ↦ ∑ i, v₁ ∧ ⋯ ∧ A vᵢ ∧ ⋯ ∧ v_p`. -/
def derivMultilinear (p : ℕ) (A : E →ₗ[ℝ] E) : MultilinearMap ℝ (fun _ : Fin p ↦ E) (⋀[ℝ]^p E) :=
  ∑ i : Fin p, (ιMulti ℝ p (M := E)).toMultilinearMap.compLinearMap
    (Function.update (fun _ ↦ LinearMap.id) i A)

lemma derivMultilinear_apply (A : E →ₗ[ℝ] E) (v : Fin p → E) :
    derivMultilinear p A v = ∑ i, ιMulti ℝ p (Function.update v i (A (v i))) := by
  classical
  simp only [derivMultilinear, MultilinearMap.sum_apply, MultilinearMap.compLinearMap_apply,
    AlternatingMap.coe_multilinearMap]
  refine Fintype.sum_congr _ _ fun i ↦ congrArg _ (funext fun j ↦ ?_)
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- The derivation extension `D_A` of `A` to `⋀^p E` as an alternating map. -/
def derivAlternating (p : ℕ) (A : E →ₗ[ℝ] E) : E [⋀^Fin p]→ₗ[ℝ] (⋀[ℝ]^p E) where
  toMultilinearMap := derivMultilinear p A
  map_eq_zero_of_eq' v j k hjk hne := by
    classical
    show derivMultilinear p A v = 0
    rw [derivMultilinear_apply]
    rw [Finset.sum_eq_add j k hne]
    · have hswap : Function.update v j (A (v j)) ∘ Equiv.swap j k =
          Function.update v k (A (v k)) := by
        funext l
        simp only [Function.comp_apply]
        by_cases hl : l = j
        · subst hl; simp [Function.update_of_ne hne, Function.update_of_ne hne.symm,
            Equiv.swap_apply_left, hjk]
        · by_cases hl' : l = k
          · subst hl'; simp [Equiv.swap_apply_right, hjk]
          · simp [Equiv.swap_apply_of_ne_of_ne hl hl', Function.update_of_ne hl,
              Function.update_of_ne hl']
      rw [← hswap, AlternatingMap.map_swap _ _ hne, add_neg_cancel]
    · intro c _ hc
      refine (ιMulti ℝ p).map_eq_zero_of_eq _ (i := j) (j := k) ?_ hne
      simp [Function.update_of_ne hc.1.symm, Function.update_of_ne hc.2.symm, hjk]
    · simp
    · simp

/-- The derivation extension `D_A : ⋀^p E → ⋀^p E`,
`D_A (v₁ ∧ ⋯ ∧ v_p) = ∑ i, v₁ ∧ ⋯ ∧ A vᵢ ∧ ⋯ ∧ v_p`. -/
def wedgeDeriv (p : ℕ) (A : E →ₗ[ℝ] E) : ⋀[ℝ]^p E →ₗ[ℝ] ⋀[ℝ]^p E :=
  alternatingMapLinearEquiv (derivAlternating p A)

lemma wedgeDeriv_ιMulti (A : E →ₗ[ℝ] E) (v : Fin p → E) :
    wedgeDeriv p A (ιMulti ℝ p v) = ∑ i, ιMulti ℝ p (Function.update v i (A (v i))) := by
  rw [wedgeDeriv, alternatingMapLinearEquiv_apply_ιMulti]
  exact derivMultilinear_apply A v

lemma wedgeDeriv_add (A B : E →ₗ[ℝ] E) :
    wedgeDeriv p (A + B) = wedgeDeriv p A + wedgeDeriv p B := by
  classical
  refine linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.add_apply, wedgeDeriv_ιMulti,
    ← Finset.sum_add_distrib]
  refine Fintype.sum_congr _ _ fun i ↦ ?_
  simp [AlternatingMap.map_update_add]

lemma wedgeDeriv_smul (c : ℝ) (A : E →ₗ[ℝ] E) :
    wedgeDeriv p (c • A) = c • wedgeDeriv p A := by
  classical
  refine linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.smul_apply, wedgeDeriv_ιMulti,
    Finset.smul_sum]
  refine Fintype.sum_congr _ _ fun i ↦ ?_
  simp [AlternatingMap.map_update_smul]

end Derivation


/-! ## Gram-determinant lemmas for decomposable `p`-vectors -/

section Gram

variable [FiniteDimensional ℝ E] {p : ℕ}

lemma inner_ιMulti_update_self {x : Fin p → E} (hx : Orthonormal ℝ x) (a : Fin p) (u : E) :
    ⟪ιMulti ℝ p (Function.update x a u), ιMulti ℝ p x⟫ = ⟪u, x a⟫ := by
  classical
  rw [inner_ιMulti_ιMulti]
  have hM : (Matrix.of fun i j ↦ ⟪Function.update x a u j, x i⟫) =
      ((1 : Matrix (Fin p) (Fin p) ℝ).transpose.updateRow a
        (∑ k, ⟪u, x k⟫ • (1 : Matrix (Fin p) (Fin p) ℝ) k)).transpose := by
    ext i j
    simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.updateRow_apply]
    by_cases hj : j = a
    · subst hj
      simp only [Function.update_self, ite_true]
      rw [Finset.sum_apply]
      simp [Matrix.one_apply, real_inner_comm]
    · rw [if_neg hj, Function.update_of_ne hj, orthonormal_iff_ite.mp hx]
      simp [Matrix.one_apply, eq_comm]
  rw [hM, Matrix.det_transpose, Matrix.transpose_one, Matrix.det_updateRow_sum,
    Matrix.det_one, smul_eq_mul, mul_one]

lemma inner_ιMulti_update_update_of_ne {x : Fin p → E} {w : E} (hw : ∀ l, ⟪w, x l⟫ = 0)
    {a a' : Fin p} (h : a' ≠ a) (u : E) :
    ⟪ιMulti ℝ p (Function.update (Function.update x a w) a' u), ιMulti ℝ p x⟫ = 0 := by
  classical
  rw [inner_ιMulti_ιMulti]
  refine Matrix.det_eq_zero_of_column_eq_zero a fun i ↦ ?_
  simp [Function.update_of_ne h.symm, hw]

lemma ιMulti_update_eq_zero {x : Fin p → E} {a c : Fin p} (h : c ≠ a) :
    ιMulti ℝ p (Function.update x a (x c)) = 0 :=
  (ιMulti ℝ p).map_eq_zero_of_eq _ (i := a) (j := c) (by simp [Function.update_of_ne h]) h.symm

end Gram

/-! ## The Weitzenböck curvature endomorphism `q_p(R)` -/

section Weitzenbock

variable [FiniteDimensional ℝ E] {p : ℕ}

/-- `rankOne u v = (w ↦ ⟪u, w⟫ v)`; its derivation extension is `v^♭ ∧ ι_u`. -/
def rankOne (u v : E) : E →ₗ[ℝ] E := (innerₗ E u).smulRight v

@[simp] lemma rankOne_apply (u v w : E) : rankOne u v w = ⟪u, w⟫ • v := rfl

/-- The endomorphism `R(u,v) : E → E`. -/
def AlgCurvatureTensor.op (R : AlgCurvatureTensor E) (u v : E) : E →ₗ[ℝ] E := R.toFun u v

@[simp] lemma AlgCurvatureTensor.op_apply (R : AlgCurvatureTensor E) (u v w : E) :
    R.op u v w = R u v w := rfl

/-- `∑_{i,j} D(e^j ∧ ι_{e_i}) ∘ D(R(e_i, e_j))` computed in an orthonormal basis `b`. -/
def weitzenbockSum (p : ℕ) (R : AlgCurvatureTensor E) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) : ⋀[ℝ]^p E →ₗ[ℝ] ⋀[ℝ]^p E :=
  ∑ i, ∑ j, wedgeDeriv p (rankOne (b i) (b j)) ∘ₗ wedgeDeriv p (R.op (b i) (b j))

/-- The Weitzenböck curvature term `q_p(Rm)` on `p`-vectors (paper eq. (6)),
`q_p(R) = ∑_{i,j} (e^j ∧ ι_{e_i}) ∘ R(e_i,e_j)`, computed in Mathlib's standard orthonormal
basis; `weitzenbockCurvature_eq_sum` shows every orthonormal basis gives the same value. -/
def weitzenbockCurvature (p : ℕ) (R : AlgCurvatureTensor E) : ⋀[ℝ]^p E →ₗ[ℝ] ⋀[ℝ]^p E :=
  weitzenbockSum p R (stdOrthonormalBasis ℝ E)

/-- Sum of a bilinear map over the diagonal of an orthonormal basis is basis-independent. -/
lemma sum_bilin_orthonormalBasis {X : Type*} [AddCommGroup X] [Module ℝ X]
    {ι κ : Type*} [Fintype ι] [Fintype κ] (Φ : E →ₗ[ℝ] E →ₗ[ℝ] X)
    (b : OrthonormalBasis ι ℝ E) (b' : OrthonormalBasis κ ℝ E) :
    ∑ i, Φ (b i) (b i) = ∑ k, Φ (b' k) (b' k) := by
  classical
  have hx : ∀ x : E, Φ x x = ∑ k, ∑ l, (⟪b' k, x⟫ * ⟪b' l, x⟫) • Φ (b' k) (b' l) := by
    intro x
    conv_lhs => rw [← b'.sum_repr' x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    refine Fintype.sum_congr _ _ fun k ↦ Fintype.sum_congr _ _ fun l ↦ ?_
    rw [mul_comm]
  rw [Fintype.sum_congr _ _ fun i ↦ hx (b i)]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun k ↦ ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have hk : ∀ l, ∑ i, ⟪b' k, b i⟫ * ⟪b' l, b i⟫ = if k = l then 1 else 0 := by
    intro l
    have h' : ∀ i, ⟪b' k, b i⟫ * ⟪b' l, b i⟫ = ⟪b' k, b i⟫ * ⟪b i, b' l⟫ := fun i ↦ by
      rw [real_inner_comm (b i) (b' l)]
    rw [Fintype.sum_congr _ _ h', b.sum_inner_mul_inner, orthonormal_iff_ite.mp b'.orthonormal]
  simp_rw [hk, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- `wedgeDeriv` as a linear map in the endomorphism. -/
def wedgeDerivₗ (p : ℕ) : (E →ₗ[ℝ] E) →ₗ[ℝ] (⋀[ℝ]^p E →ₗ[ℝ] ⋀[ℝ]^p E) where
  toFun := wedgeDeriv p
  map_add' := wedgeDeriv_add
  map_smul' := wedgeDeriv_smul

lemma rankOne_add_left (u u' v : E) : rankOne (u + u') v = rankOne u v + rankOne u' v := by
  ext w; simp [inner_add_left, add_smul]
lemma rankOne_smul_left (c : ℝ) (u v : E) : rankOne (c • u) v = c • rankOne u v := by
  ext w; simp [real_inner_smul_left, smul_smul]
lemma rankOne_add_right (u v v' : E) : rankOne u (v + v') = rankOne u v + rankOne u v' := by
  ext w; simp
lemma rankOne_smul_right (c : ℝ) (u v : E) : rankOne u (c • v) = c • rankOne u v := by
  ext w; simp [smul_smul, mul_comm]
lemma op_add_left (R : AlgCurvatureTensor E) (u u' v : E) : R.op (u + u') v = R.op u v + R.op u' v := by
  ext w; simp [AlgCurvatureTensor.op]
lemma op_smul_left (R : AlgCurvatureTensor E) (c : ℝ) (u v : E) : R.op (c • u) v = c • R.op u v := by
  ext w; simp [AlgCurvatureTensor.op]
lemma op_add_right (R : AlgCurvatureTensor E) (u v v' : E) : R.op u (v + v') = R.op u v + R.op u v' := by
  ext w; simp [AlgCurvatureTensor.op]
lemma op_smul_right (R : AlgCurvatureTensor E) (c : ℝ) (u v : E) : R.op u (c • v) = c • R.op u v := by
  ext w; simp [AlgCurvatureTensor.op]

/-- For fixed `u`, `(v, v') ↦ D(rankOne u v) ∘ D(R(u, v'))` is bilinear. -/
private def innerΦ (p : ℕ) (R : AlgCurvatureTensor E) (u : E) :
    E →ₗ[ℝ] E →ₗ[ℝ] (⋀[ℝ]^p E →ₗ[ℝ] ⋀[ℝ]^p E) :=
  LinearMap.mk₂ ℝ (fun v v' ↦ wedgeDeriv p (rankOne u v) ∘ₗ wedgeDeriv p (R.op u v'))
    (fun v v' w ↦ by rw [rankOne_add_right, wedgeDeriv_add, LinearMap.add_comp])
    (fun c v w ↦ by rw [rankOne_smul_right, wedgeDeriv_smul, LinearMap.smul_comp])
    (fun v w w' ↦ by rw [op_add_right, wedgeDeriv_add, LinearMap.comp_add])
    (fun c v w ↦ by rw [op_smul_right, wedgeDeriv_smul, LinearMap.comp_smul])

/-- For fixed `v`, `(u, u') ↦ D(rankOne u v) ∘ D(R(u', v))` is bilinear. -/
private def outerΦ (p : ℕ) (R : AlgCurvatureTensor E) (v : E) :
    E →ₗ[ℝ] E →ₗ[ℝ] (⋀[ℝ]^p E →ₗ[ℝ] ⋀[ℝ]^p E) :=
  LinearMap.mk₂ ℝ (fun u u' ↦ wedgeDeriv p (rankOne u v) ∘ₗ wedgeDeriv p (R.op u' v))
    (fun u u' w ↦ by rw [rankOne_add_left, wedgeDeriv_add, LinearMap.add_comp])
    (fun c u w ↦ by rw [rankOne_smul_left, wedgeDeriv_smul, LinearMap.smul_comp])
    (fun u w w' ↦ by rw [op_add_left, wedgeDeriv_add, LinearMap.comp_add])
    (fun c u w ↦ by rw [op_smul_left, wedgeDeriv_smul, LinearMap.comp_smul])

/-- Basis independence of the Weitzenböck curvature term. -/
theorem weitzenbockSum_eq (R : AlgCurvatureTensor E) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis ι ℝ E) (b' : OrthonormalBasis κ ℝ E) :
    weitzenbockSum p R b = weitzenbockSum p R b' := by
  unfold weitzenbockSum
  calc ∑ i, ∑ j, wedgeDeriv p (rankOne (b i) (b j)) ∘ₗ wedgeDeriv p (R.op (b i) (b j))
      = ∑ i, ∑ k, wedgeDeriv p (rankOne (b i) (b' k)) ∘ₗ wedgeDeriv p (R.op (b i) (b' k)) :=
        Fintype.sum_congr _ _ fun i ↦ sum_bilin_orthonormalBasis (innerΦ p R (b i)) b b'
    _ = ∑ k, ∑ i, wedgeDeriv p (rankOne (b i) (b' k)) ∘ₗ wedgeDeriv p (R.op (b i) (b' k)) :=
        Finset.sum_comm
    _ = ∑ k, ∑ l, wedgeDeriv p (rankOne (b' l) (b' k)) ∘ₗ wedgeDeriv p (R.op (b' l) (b' k)) :=
        Fintype.sum_congr _ _ fun k ↦ sum_bilin_orthonormalBasis (outerΦ p R (b' k)) b b'
    _ = _ := Finset.sum_comm

theorem weitzenbockCurvature_eq_sum (R : AlgCurvatureTensor E) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) : weitzenbockCurvature p R = weitzenbockSum p R b :=
  weitzenbockSum_eq R _ b

end Weitzenbock


/-! ## Lemma 2.4: the diagonal formula (7), `q_1 = Ric`, and the mixed trace (8) -/

section Lemma24

variable [FiniteDimensional ℝ E] {p : ℕ} {ι : Type*} [Fintype ι] [LinearOrder ι]

lemma AlgCurvatureTensor.coe_def (R : AlgCurvatureTensor E) (u v w : E) :
    R u v w = R.toFun u v w := rfl

/-- The ordered subframe `(e_a)_{a ∈ s}` of an orthonormal basis, increasing in `a`. -/
def frame (b : OrthonormalBasis ι ℝ E) (s : Finset ι) (hs : s.card = p) : Fin p → E :=
  fun a ↦ b (s.orderEmbOfFin hs a)

lemma frame_orthonormal (b : OrthonormalBasis ι ℝ E) (s : Finset ι) (hs : s.card = p) :
    Orthonormal ℝ (frame b s hs) :=
  b.orthonormal.comp _ (s.orderEmbOfFin hs).injective

lemma inner_basis_eq_ite (b : OrthonormalBasis ι ℝ E) (i j : ι) :
    ⟪b i, b j⟫ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp b.orthonormal i j

lemma inner_basis_frame_of_notMem (b : OrthonormalBasis ι ℝ E) {s : Finset ι}
    (hs : s.card = p) {c : ι} (hc : c ∉ s) (l : Fin p) : ⟪b c, frame b s hs l⟫ = 0 := by
  rw [frame, inner_basis_eq_ite, if_neg]
  rintro rfl
  exact hc (s.orderEmbOfFin_mem hs l)

lemma ιMulti_update_linear (x : Fin p → E) (a : Fin p) {κ : Type*} (t : Finset κ)
    (c : κ → ℝ) (y : κ → E) :
    ιMulti ℝ p (Function.update x a (∑ k ∈ t, c k • y k)) =
      ∑ k ∈ t, c k • ιMulti ℝ p (Function.update x a (y k)) := by
  classical
  have hl : ∀ w, ιMulti ℝ p (Function.update x a w) =
      (ιMulti ℝ p).toMultilinearMap.toLinearMap x a w := fun w ↦ rfl
  rw [hl, map_sum]
  simp_rw [map_smul, ← hl]

/-- For skew `A`, `D_A e_s = ∑_{a} ∑_{c ∉ s} ⟪e_c, A e_{s(a)}⟫ e_{s with slot a replaced by c}`. -/
lemma wedgeDeriv_frame_of_skew (b : OrthonormalBasis ι ℝ E) (s : Finset ι) (hs : s.card = p)
    (A : E →ₗ[ℝ] E) (hA : ∀ y, ⟪A y, y⟫ = 0) :
    wedgeDeriv p A (ιMulti ℝ p (frame b s hs)) =
      ∑ a, ∑ c ∈ sᶜ, ⟪b c, A (frame b s hs a)⟫ •
        ιMulti ℝ p (Function.update (frame b s hs) a (b c)) := by
  classical
  rw [wedgeDeriv_ιMulti]
  refine Fintype.sum_congr _ _ fun a ↦ ?_
  conv_lhs => rw [← b.sum_repr' (A (frame b s hs a))]
  rw [ιMulti_update_linear, ← Finset.sum_add_sum_compl s, Finset.sum_eq_zero, zero_add]
  intro c hc
  have hr : c ∈ Set.range (s.orderEmbOfFin hs) := by rw [Finset.range_orderEmbOfFin]; exact hc
  obtain ⟨d, rfl⟩ := hr
  by_cases hd : d = a
  · subst hd
    have h0 : ⟪b (s.orderEmbOfFin hs d), A (frame b s hs d)⟫ = 0 := by
      rw [real_inner_comm]; exact hA _
    rw [h0, zero_smul]
  · rw [show b (s.orderEmbOfFin hs d) = frame b s hs d from rfl, ιMulti_update_eq_zero hd,
      smul_zero]

lemma inner_wedgeDeriv_update_frame (b : OrthonormalBasis ι ℝ E) {s : Finset ι} (hs : s.card = p)
    (B : E →ₗ[ℝ] E) (a : Fin p) {c : ι} (hc : c ∉ s) :
    ⟪wedgeDeriv p B (ιMulti ℝ p (Function.update (frame b s hs) a (b c))),
      ιMulti ℝ p (frame b s hs)⟫ = ⟪B (b c), frame b s hs a⟫ := by
  classical
  rw [wedgeDeriv_ιMulti, sum_inner, Finset.sum_eq_single a]
  · rw [Function.update_idem, Function.update_self]
    exact inner_ιMulti_update_self (frame_orthonormal b s hs) a _
  · intro a' _ ha'
    exact inner_ιMulti_update_update_of_ne (inner_basis_frame_of_notMem b hs hc) ha' _
  · simp

private lemma sum_sum_inner_ite (b : OrthonormalBasis ι ℝ E) (F : ι → ι → ℝ) (c d : ι) :
    ∑ i, ∑ j, F i j * (⟪b i, b c⟫ * ⟪b j, b d⟫) = F c d := by
  simp [inner_basis_eq_ite, mul_ite, ite_mul, Finset.sum_ite_eq']

/-- **Lemma 2.4, equation (7).** For an orthonormal basis `(e_i)` and a `p`-element index set
`s`, `⟪q_p(R) e_s, e_s⟫ = ∑_{a ∈ s} ∑_{c ∉ s} K(e_a, e_c)`. -/
theorem inner_weitzenbockCurvature_frame (R : AlgCurvatureTensor E)
    (b : OrthonormalBasis ι ℝ E) (s : Finset ι) (hs : s.card = p) :
    ⟪weitzenbockCurvature p R (ιMulti ℝ p (frame b s hs)), ιMulti ℝ p (frame b s hs)⟫ =
      ∑ a ∈ s, ∑ c ∈ sᶜ, R.sect (b a) (b c) := by
  classical
  have hterm : ∀ i j, ⟪wedgeDeriv p (rankOne (b i) (b j)) (wedgeDeriv p (R.op (b i) (b j))
      (ιMulti ℝ p (frame b s hs))), ιMulti ℝ p (frame b s hs)⟫ =
      ∑ a, ∑ c ∈ sᶜ, ⟪b c, R (b i) (b j) (frame b s hs a)⟫ *
        (⟪b i, b c⟫ * ⟪b j, frame b s hs a⟫) := by
    intro i j
    rw [wedgeDeriv_frame_of_skew b s hs (R.op (b i) (b j))
      (fun y ↦ R.inner_self_eq_zero (b i) (b j) y)]
    simp only [map_sum, map_smul, sum_inner, real_inner_smul_left]
    refine Fintype.sum_congr _ _ fun a ↦ Finset.sum_congr rfl fun c hc ↦ ?_
    rw [inner_wedgeDeriv_update_frame b hs _ a (Finset.mem_compl.mp hc), rankOne_apply,
      real_inner_smul_left, AlgCurvatureTensor.op_apply]
  rw [weitzenbockCurvature_eq_sum R b, weitzenbockSum]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, sum_inner, hterm]
  calc ∑ i, ∑ j, ∑ a, ∑ c ∈ sᶜ, ⟪b c, R (b i) (b j) (frame b s hs a)⟫ * (⟪b i, b c⟫ * ⟪b j, frame b s hs a⟫)
      = ∑ i, ∑ a, ∑ j, ∑ c ∈ sᶜ, ⟪b c, R (b i) (b j) (frame b s hs a)⟫ * (⟪b i, b c⟫ * ⟪b j, frame b s hs a⟫) :=
        Fintype.sum_congr _ _ fun i ↦ Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, ∑ c ∈ sᶜ, ⟪b c, R (b i) (b j) (frame b s hs a)⟫ * (⟪b i, b c⟫ * ⟪b j, frame b s hs a⟫) :=
        Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ c ∈ sᶜ, ∑ j, ⟪b c, R (b i) (b j) (frame b s hs a)⟫ * (⟪b i, b c⟫ * ⟪b j, frame b s hs a⟫) :=
        Fintype.sum_congr _ _ fun a ↦ Fintype.sum_congr _ _ fun i ↦ Finset.sum_comm
    _ = ∑ a, ∑ c ∈ sᶜ, ∑ i, ∑ j, ⟪b c, R (b i) (b j) (frame b s hs a)⟫ * (⟪b i, b c⟫ * ⟪b j, frame b s hs a⟫) :=
        Fintype.sum_congr _ _ fun a ↦ Finset.sum_comm
    _ = ∑ a, ∑ c ∈ sᶜ, R.sect (b (s.orderEmbOfFin hs a)) (b c) := by
        refine Fintype.sum_congr _ _ fun a ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        unfold frame
        rw [sum_sum_inner_ite b (fun i j ↦ ⟪b c, R (b i) (b j) (b (s.orderEmbOfFin hs a))⟫)]
        rw [real_inner_comm, R.sect_symm]; rfl
    _ = ∑ a ∈ s, ∑ c ∈ sᶜ, R.sect (b a) (b c) := by
        rw [← Finset.sum_image (f := fun a ↦ ∑ c ∈ sᶜ, R.sect (b a) (b c))
          (fun a _ a' _ h ↦ (s.orderEmbOfFin hs).injective h), s.image_orderEmbOfFin_univ hs]

lemma wedgeDeriv_one (A : E →ₗ[ℝ] E) (u : E) :
    wedgeDeriv 1 A (ιMulti ℝ 1 ![u]) = ιMulti ℝ 1 ![A u] := by
  rw [wedgeDeriv_ιMulti, Fin.sum_univ_one]
  congr 1
  ext i; fin_cases i; simp

lemma inner_ιMulti_one (u v : E) : ⟪ιMulti ℝ 1 ![u], ιMulti ℝ 1 ![v]⟫ = ⟪u, v⟫ := by
  rw [inner_ιMulti_ιMulti, Matrix.det_unique]
  simp [real_inner_comm]

/-- **Normalization `q_1(Rm) = Ric`** (paper, line after (6)), under `⋀^1 E ≅ E`. -/
theorem inner_weitzenbockCurvature_one (R : AlgCurvatureTensor E) (u v : E) :
    ⟪weitzenbockCurvature 1 R (ιMulti ℝ 1 ![u]), ιMulti ℝ 1 ![v]⟫ = R.ricci u v := by
  set b := stdOrthonormalBasis ℝ E
  rw [weitzenbockCurvature, weitzenbockSum, R.ricci_symm, R.ricci_eq_sum b]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, wedgeDeriv_one, sum_inner,
    inner_ιMulti_one, AlgCurvatureTensor.op_apply, rankOne_apply, real_inner_smul_left]
  refine Fintype.sum_congr _ _ fun i ↦ ?_
  conv_rhs => rw [← b.sum_repr' v]
  simp only [AlgCurvatureTensor.coe_def, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, sum_inner, real_inner_smul_left]
  refine Fintype.sum_congr _ _ fun j ↦ ?_
  rw [real_inner_comm (b i)]; ring

lemma sum_sum_symm (s : Finset ι) (f : ι → ι → ℝ) (hsymm : ∀ a c, f a c = f c a)
    (hdiag : ∀ a, f a a = 0) :
    ∑ a ∈ s, ∑ c ∈ s, f a c = 2 * ∑ a ∈ s, ∑ c ∈ s with a < c, f a c := by
  have hsplit : ∀ a, ∑ c ∈ s, f a c =
      ∑ c ∈ s with a < c, f a c + ∑ c ∈ s with c < a, f a c := by
    intro a
    rw [← Finset.sum_filter_add_sum_filter_not s (fun c ↦ a < c)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (s.filter fun c ↦ ¬a < c) (fun c ↦ c < a)]
    have hz : ∑ c ∈ (s.filter fun c ↦ ¬a < c).filter (fun c ↦ ¬c < a), f a c = 0 := by
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      simp only [Finset.mem_filter, not_lt] at hc
      rw [le_antisymm hc.1.2 hc.2, hdiag]
    rw [hz, add_zero, Finset.filter_filter]
    congr 1; ext c; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, not_lt.mpr h3.le, h3⟩
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [two_mul]
  congr 1
  rw [Finset.sum_comm' (t' := s) (s' := fun c ↦ s.filter fun a ↦ c < a)]
  · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ hsymm _ _
  · intro a c; simp only [Finset.mem_filter]; tauto

/-- **Lemma 2.4, equation (8), index-set form.** For an orthonormal basis `(e_i)` and an
`r`-element index set `s` (so `W = span{e_a : a ∈ s}`), with `Θ = ⋀_{a ∈ s} e_a` and
`β^a = e_a`,
`⟪q_r Θ, Θ⟫ + ∑_{a ∈ s} ⟪q_1 β^a, β^a⟫ = 2 (∑_{a∈s} ∑_{c∉s} K_ac + ∑_{a<c in s} K_ac)`. -/
theorem mixed_trace (R : AlgCurvatureTensor E) {r : ℕ} (b : OrthonormalBasis ι ℝ E)
    (s : Finset ι) (hs : s.card = r) :
    ⟪weitzenbockCurvature r R (ιMulti ℝ r (frame b s hs)), ιMulti ℝ r (frame b s hs)⟫ +
      ∑ a ∈ s, ⟪weitzenbockCurvature 1 R (ιMulti ℝ 1 ![b a]), ιMulti ℝ 1 ![b a]⟫ =
      2 * (∑ a ∈ s, ∑ c ∈ sᶜ, R.sect (b a) (b c) +
        ∑ a ∈ s, ∑ c ∈ s with a < c, R.sect (b a) (b c)) := by
  rw [inner_weitzenbockCurvature_frame]
  simp_rw [inner_weitzenbockCurvature_one, R.ricci_self_eq_sum_sect b]
  have h1 : ∀ a, ∑ c, R.sect (b a) (b c) =
      ∑ c ∈ s, R.sect (b a) (b c) + ∑ c ∈ sᶜ, R.sect (b a) (b c) :=
    fun a ↦ (Finset.sum_add_sum_compl s _).symm
  simp_rw [h1, Finset.sum_add_distrib]
  rw [sum_sum_symm s (fun a c ↦ R.sect (b a) (b c)) (fun a c ↦ R.sect_symm _ _)
    (fun a ↦ by simp [AlgCurvatureTensor.sect, R.self_eq_zero])]
  ring

/-- **Lemma 2.4, equation (8), literal Definition 1.1 form.** With an orthonormal basis
`e_0, …, e_{n-1}` whose first `r` vectors span `W`, `Θ = e_0 ∧ ⋯ ∧ e_{r-1}`:
`⟪q_r Θ, Θ⟫ + ∑_{a<r} ⟪q_1 e_a, e_a⟫ = 2 ∑_{a<r} ∑_{c>a} K(e_a, e_c) = 2 C_r(W)`. -/
theorem mixed_trace_firstVectors (R : AlgCurvatureTensor E) {n r : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E) (hs : (Finset.univ.filter fun a : Fin n ↦ a.val < r).card = r) :
    ⟪weitzenbockCurvature r R (ιMulti ℝ r (frame b _ hs)), ιMulti ℝ r (frame b _ hs)⟫ +
      ∑ a : Fin n with a.val < r, ⟪weitzenbockCurvature 1 R (ιMulti ℝ 1 ![b a]),
        ιMulti ℝ 1 ![b a]⟫ =
      2 * ∑ a : Fin n with a.val < r, ∑ c : Fin n with a < c, R.sect (b a) (b c) := by
  rw [mixed_trace]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun c : Fin n ↦ a < c)
    (fun c ↦ c.val < r), add_comm]
  congr 1 <;> refine Finset.sum_congr ?_ fun _ _ ↦ rfl <;> ext c <;>
    simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
      Fin.lt_def] <;> omega

end Lemma24


/-! ## Well-definedness of `C_r(W)` (Definition 1.1; BHJ Remark 1.2(iii)) -/

section WellDefined

variable [FiniteDimensional ℝ E]

/-- The sum in Definition 1.1, `∑_{a=1}^r ∑_{b=a+1}^n Sect(e_a ∧ e_b)`, for an orthonormal basis
`e_0, …, e_{n-1}` (0-indexed: `a < r`, `c > a`). -/
def defSum (R : AlgCurvatureTensor E) {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (r : ℕ) : ℝ :=
  ∑ a : Fin n with a.val < r, ∑ c : Fin n with a < c, R.sect (b a) (b c)

/-- `b` is adapted to the `r`-plane `W` (Definition 1.1): its first `r` vectors lie in `W`
and the remaining ones in `Wᗮ` (equivalently, the first `r` vectors are an orthonormal basis
of `W`, extended to `E`). -/
def IsAdaptedOrthonormalBasis {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (W : Submodule ℝ E) (r : ℕ) :
    Prop :=
  ∀ a : Fin n, (a.val < r → b a ∈ W) ∧ (r ≤ a.val → b a ∈ Wᗮ)

lemma defSum_eq_trace (R : AlgCurvatureTensor E) {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (r : ℕ) :
    defSum R b r = ∑ a : Fin n with a.val < r, R.ricci (b a) (b a) -
      (1 / 2) * ∑ a : Fin n with a.val < r, ∑ c : Fin n with c.val < r, R.sect (b a) (b c) := by
  set s : Finset (Fin n) := Finset.univ.filter fun a : Fin n ↦ a.val < r with hs
  have hsplit : defSum R b r =
      ∑ a ∈ s, ∑ c ∈ sᶜ, R.sect (b a) (b c) + ∑ a ∈ s, ∑ c ∈ s with a < c, R.sect (b a) (b c) := by
    rw [defSum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun c : Fin n ↦ a < c)
      (fun c ↦ c.val < r), add_comm]
    congr 1 <;> refine Finset.sum_congr ?_ fun _ _ ↦ rfl <;> ext c <;>
      simp only [hs, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
        Fin.lt_def] <;> omega
  have hric : ∀ a, R.ricci (b a) (b a) =
      ∑ c ∈ s, R.sect (b a) (b c) + ∑ c ∈ sᶜ, R.sect (b a) (b c) := fun a ↦ by
    rw [R.ricci_self_eq_sum_sect b, Finset.sum_add_sum_compl]
  rw [hsplit]
  simp_rw [hric, Finset.sum_add_distrib]
  rw [sum_sum_symm s (fun a c ↦ R.sect (b a) (b c)) (fun a c ↦ R.sect_symm _ _)
    (fun a ↦ by simp [AlgCurvatureTensor.sect, R.self_eq_zero])]
  ring

/-- Ricci curvature as a bilinear map. -/
def ricciₗ (R : AlgCurvatureTensor E) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ R.ricci
    (fun u u' v ↦ by simp only [R.ricci_eq_sum (stdOrthonormalBasis ℝ E),
      AlgCurvatureTensor.coe_def, map_add, LinearMap.add_apply, inner_add_left,
      Finset.sum_add_distrib])
    (fun c u v ↦ by simp only [R.ricci_eq_sum (stdOrthonormalBasis ℝ E),
      AlgCurvatureTensor.coe_def, map_smul, LinearMap.smul_apply, real_inner_smul_left,
      smul_eq_mul, Finset.mul_sum])
    (fun u v v' ↦ by simp only [R.ricci_eq_sum (stdOrthonormalBasis ℝ E),
      AlgCurvatureTensor.coe_def, map_add, LinearMap.add_apply, inner_add_left,
      Finset.sum_add_distrib])
    (fun c u v ↦ by simp only [R.ricci_eq_sum (stdOrthonormalBasis ℝ E),
      AlgCurvatureTensor.coe_def, map_smul, LinearMap.smul_apply, real_inner_smul_left,
      smul_eq_mul, Finset.mul_sum])

private def sectInner (R : AlgCurvatureTensor E) (P : E →ₗ[ℝ] E) (u : E) :
    E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v v' ↦ ⟪R (P u) (P v) (P v'), P u⟫)
    (fun v w v' ↦ by simp [AlgCurvatureTensor.coe_def, inner_add_left])
    (fun c v v' ↦ by simp [AlgCurvatureTensor.coe_def, real_inner_smul_left])
    (fun v v' w ↦ by simp [AlgCurvatureTensor.coe_def, inner_add_left])
    (fun c v v' ↦ by simp [AlgCurvatureTensor.coe_def, real_inner_smul_left])

private def sectOuter (R : AlgCurvatureTensor E) (P : E →ₗ[ℝ] E) (v : E) :
    E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u u' ↦ ⟪R (P u) (P v) (P v), P u'⟫)
    (fun u w u' ↦ by simp [AlgCurvatureTensor.coe_def, inner_add_left])
    (fun c u u' ↦ by simp [AlgCurvatureTensor.coe_def, real_inner_smul_left])
    (fun u u' w ↦ by simp [AlgCurvatureTensor.coe_def, inner_add_right])
    (fun c u u' ↦ by simp [AlgCurvatureTensor.coe_def, real_inner_smul_right])

lemma starProjection_adapted {n : ℕ} {b : OrthonormalBasis (Fin n) ℝ E} {W : Submodule ℝ E}
    {r : ℕ} (hb : IsAdaptedOrthonormalBasis b W r) (a : Fin n) :
    W.starProjection (b a) = if a.val < r then b a else 0 := by
  split_ifs with h
  · exact Submodule.starProjection_eq_self_iff.mpr ((hb a).1 h)
  · exact (Submodule.starProjection_apply_eq_zero_iff W).mpr ((hb a).2 (not_lt.mp h))

/-- **Well-definedness of `C_r(W)`.** The Definition 1.1 sum is the same for all orthonormal
bases adapted to `W` (the paper cites [BHJ, Remark 1.2(iii)]). -/
theorem defSum_eq_of_adapted (R : AlgCurvatureTensor E) {n : ℕ} {W : Submodule ℝ E} {r : ℕ}
    {b b' : OrthonormalBasis (Fin n) ℝ E} (hb : IsAdaptedOrthonormalBasis b W r)
    (hb' : IsAdaptedOrthonormalBasis b' W r) : defSum R b r = defSum R b' r := by
  classical
  set P : E →ₗ[ℝ] E := (W.starProjection : E →L[ℝ] E).toLinearMap with hP
  have hPb : ∀ {β : OrthonormalBasis (Fin n) ℝ E}, IsAdaptedOrthonormalBasis β W r →
      ∀ a, P (β a) = if a.val < r then β a else 0 := fun h a ↦ starProjection_adapted h a
  -- trace of Ricci over `W`
  have hric : ∀ {β : OrthonormalBasis (Fin n) ℝ E}, IsAdaptedOrthonormalBasis β W r →
      ∑ a : Fin n with a.val < r, R.ricci (β a) (β a) =
        ∑ i, (ricciₗ R).compl₁₂ P P (β i) (β i) := by
    intro β h
    rw [Finset.sum_filter]
    refine Fintype.sum_congr _ _ fun i ↦ ?_
    simp only [LinearMap.compl₁₂_apply, hPb h i]
    split_ifs <;> simp [ricciₗ]
  -- scalar curvature of `W`
  have hsc : ∀ {β : OrthonormalBasis (Fin n) ℝ E}, IsAdaptedOrthonormalBasis β W r →
      ∑ a : Fin n with a.val < r, ∑ c : Fin n with c.val < r, R.sect (β a) (β c) =
        ∑ i, ∑ j, sectInner R P (β i) (β j) (β j) := by
    intro β h
    rw [Finset.sum_filter]
    refine Fintype.sum_congr _ _ fun i ↦ ?_
    rw [Finset.sum_filter]
    simp only [sectInner, LinearMap.mk₂_apply, hPb h]
    by_cases hi : i.val < r
    · simp only [hi, ite_true]
      refine Fintype.sum_congr _ _ fun j ↦ ?_
      by_cases hj : j.val < r <;> simp [hj, AlgCurvatureTensor.sect]
    · simp [hi, AlgCurvatureTensor.coe_def]
  have hsc_inv : ∑ i, ∑ j, sectInner R P (b i) (b j) (b j) =
      ∑ i, ∑ j, sectInner R P (b' i) (b' j) (b' j) := by
    calc ∑ i, ∑ j, sectInner R P (b i) (b j) (b j)
        = ∑ i, ∑ k, sectInner R P (b i) (b' k) (b' k) :=
          Fintype.sum_congr _ _ fun i ↦ sum_bilin_orthonormalBasis _ b b'
      _ = ∑ k, ∑ i, sectOuter R P (b' k) (b i) (b i) := Finset.sum_comm
      _ = ∑ k, ∑ l, sectOuter R P (b' k) (b' l) (b' l) :=
          Fintype.sum_congr _ _ fun k ↦ sum_bilin_orthonormalBasis _ b b'
      _ = _ := Finset.sum_comm
  rw [defSum_eq_trace, defSum_eq_trace, hric hb, hric hb', hsc hb, hsc hb', hsc_inv,
    sum_bilin_orthonormalBasis _ b b']

/-- `2 C_{n-1} = Scal`: twice the Definition 1.1 sum with `r = n - 1` is the full double sum of
sectional curvatures. -/
theorem two_mul_defSum_top (R : AlgCurvatureTensor E) {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E) :
    2 * defSum R b (n - 1) = ∑ a, ∑ c, R.sect (b a) (b c) := by
  have h : defSum R b (n - 1) = ∑ a, ∑ c with a < c, R.sect (b a) (b c) := by
    rw [defSum, Finset.sum_filter]
    refine Fintype.sum_congr _ _ fun a ↦ ?_
    split_ifs with ha
    · rfl
    · symm
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hc
      exact absurd hc (by have := c.isLt; omega)
  rw [h, sum_sum_symm Finset.univ (fun a c ↦ R.sect (b a) (b c)) (fun a c ↦ R.sect_symm _ _)
    (fun a ↦ by simp [AlgCurvatureTensor.sect, R.self_eq_zero])]

/-- `C_1 = Ric`: the Definition 1.1 sum with `r = 1` is the Ricci curvature of the first vector. -/
theorem defSum_one (R : AlgCurvatureTensor E) {n : ℕ} (hn : 1 ≤ n)
    (b : OrthonormalBasis (Fin n) ℝ E) :
    defSum R b 1 = R.ricci (b ⟨0, hn⟩) (b ⟨0, hn⟩) := by
  have hs : (Finset.univ.filter fun a : Fin n ↦ a.val < 1) = {⟨0, hn⟩} := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff]; omega
  rw [defSum_eq_trace, hs]
  simp [AlgCurvatureTensor.sect, R.self_eq_zero]

/-- Ricci curvature is quadratic. -/
lemma ricci_smul_smul (R : AlgCurvatureTensor E) (c : ℝ) (u : E) :
    R.ricci (c • u) (c • u) = c ^ 2 * R.ricci u u := by
  rw [R.ricci_eq_sum (stdOrthonormalBasis ℝ E), R.ricci_eq_sum (stdOrthonormalBasis ℝ E),
    Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun i ↦ ?_
  simp only [AlgCurvatureTensor.coe_def, map_smul, LinearMap.smul_apply, real_inner_smul_left]
  ring

end WellDefined

end IntermediateCurvature
