module

public import RicciGeometry.Forms.Algebra
public import RicciGeometry.CurvatureOperator.DerivSkew
public import IntermediateCurvature.Foundations.Curvature

/-!
# The metric on covectors: `formToVec` and `formInner`
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function
open scoped Manifold ContDiff RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]


section Wedge

open Module exteriorPower

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Two `p`-vectors with the same pairing against all decomposable `p`-vectors are equal. -/
theorem eq_of_inner_ιMulti {p : ℕ} {a b : ⋀[ℝ]^p V}
    (h : ∀ v : Fin p → V, ⟪a, ιMulti ℝ p v⟫ = ⟪b, ιMulti ℝ p v⟫) : a = b := by
  have key : ∀ y : ⋀[ℝ]^p V, ⟪a, y⟫ = ⟪b, y⟫ := fun y ↦ by
    induction y using wedge_induction with
    | h0 => simp
    | hadd x y hx hy => rw [inner_add_right, inner_add_right, hx, hy]
    | hsmul c x hx => rw [inner_smul_right, inner_smul_right, hx]
    | hgen v => exact h v
  exact ext_inner_right ℝ key

theorem vecCons_update {q : ℕ} [DecidableEq (Fin q)] (v : V) (u : Fin q → V) (i : Fin q) (x : V) :
    (Matrix.vecCons v (Function.update u i x) : Fin (q + 1) → V) =
      Function.update (Matrix.vecCons v u) i.succ x := by
  ext k
  refine Fin.cases ?_ (fun k ↦ ?_) k
  · simp [(Fin.succ_ne_zero i).symm]
  · simp [Function.update_apply, Fin.succ_inj]

/-- `u ↦ v ∧ u₁ ∧ … ∧ u_q` as an alternating map. -/
def wedgeLeftAlt (v : V) (q : ℕ) : V [⋀^Fin q]→ₗ[ℝ] ⋀[ℝ]^(q + 1) V where
  toFun u := ιMulti ℝ (q + 1) (Matrix.vecCons v u)
  map_update_add' u i x y := by
    have := (ιMulti ℝ (q + 1) (M := V)).map_update_add (Matrix.vecCons v u) i.succ x y
    rw [vecCons_update, vecCons_update, vecCons_update]
    exact this
  map_update_smul' u i c x := by
    have := (ιMulti ℝ (q + 1) (M := V)).map_update_smul (Matrix.vecCons v u) i.succ c x
    rw [vecCons_update, vecCons_update]
    exact this
  map_eq_zero_of_eq' u i j h hne :=
    (ιMulti ℝ (q + 1) (M := V)).map_eq_zero_of_eq (Matrix.vecCons v u) (i := i.succ) (j := j.succ)
      (by simpa using h) (by simpa using hne)

/-- Left wedge with `v`: `⋀^q V → ⋀^{q+1} V`. -/
def wedgeLeft (v : V) (q : ℕ) : ⋀[ℝ]^q V →ₗ[ℝ] ⋀[ℝ]^(q + 1) V :=
  alternatingMapLinearEquiv (wedgeLeftAlt v q)

theorem wedgeLeft_ιMulti (v : V) {q : ℕ} (u : Fin q → V) :
    wedgeLeft v q (ιMulti ℝ q u) = ιMulti ℝ (q + 1) (Matrix.vecCons v u) := by
  rw [wedgeLeft, alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- Laplace expansion of the Gram determinant along the first column. -/
theorem inner_ιMulti_vecCons (v : V) {q : ℕ} (u : Fin q → V) (w : Fin (q + 1) → V) :
    ⟪ιMulti ℝ (q + 1) (Matrix.vecCons v u), ιMulti ℝ (q + 1) w⟫ =
      ∑ i : Fin (q + 1), (-1 : ℝ) ^ (i : ℕ) * (⟪v, w i⟫ * ⟪ιMulti ℝ q u, ιMulti ℝ q (i.removeNth w)⟫) := by
  rw [inner_ιMulti_ιMulti, Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_ιMulti_ιMulti, mul_assoc]
  congr 3

theorem inner_wedgeLeft_ιMulti (v : V) {q : ℕ} (ξ : ⋀[ℝ]^q V) (w : Fin (q + 1) → V) :
    ⟪wedgeLeft v q ξ, ιMulti ℝ (q + 1) w⟫ =
      ∑ i : Fin (q + 1), (-1 : ℝ) ^ (i : ℕ) * (⟪v, w i⟫ * ⟪ξ, ιMulti ℝ q (i.removeNth w)⟫) := by
  induction ξ using wedge_induction with
  | h0 => simp
  | hadd x y hx hy =>
    rw [map_add, inner_add_left, hx, hy, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_add_left]; ring
  | hsmul c x hx =>
    rw [map_smul, inner_smul_left, hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left]; simp only [conj_trivial]; ring
  | hgen u => rw [wedgeLeft_ιMulti, inner_ιMulti_vecCons]

end Wedge

/-- The metric isomorphism `Λ^p T*_xM ≃ ⋀^p T_xM` (Riesz in the Gram-determinant inner
product): `⟪formToVec α, v₁ ∧ … ∧ v_p⟫ = α(v₁, …, v_p)`. -/
def formToVec {p : ℕ} {x : M} (α : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) :
    ⋀[ℝ]^p (TangentSpace 𝓘(ℝ, E) x) :=
  (InnerProductSpace.toDual ℝ (⋀[ℝ]^p (TangentSpace 𝓘(ℝ, E) x))).symm
    (LinearMap.toContinuousLinearMap
      (exteriorPower.alternatingMapLinearEquiv α.toAlternatingMap))

/-- Pointwise inner product of forms (`e^{i₁} ∧ … ∧ e^{i_p}` orthonormal). -/
def formInner {p : ℕ} {x : M} (α β : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) : ℝ :=
  ⟪formToVec α, formToVec β⟫

theorem inner_formToVec_ιMulti {p : ℕ} {x : M} (a : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ)
    (v : Fin p → TangentSpace 𝓘(ℝ, E) x) :
    ⟪formToVec a, exteriorPower.ιMulti ℝ p v⟫ = a v := by
  rw [formToVec, InnerProductSpace.toDual_symm_apply]
  simp [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

theorem formToVec_wedge1_innerSL {p : ℕ} {x : M} (v : TangentSpace 𝓘(ℝ, E) x)
    (η : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) :
    formToVec (wedge1 (V := TangentSpace 𝓘(ℝ, E) x) (innerSL ℝ v) η) = wedgeLeft v p (formToVec η) := by
  refine eq_of_inner_ιMulti fun w ↦ ?_
  rw [inner_formToVec_ιMulti, inner_wedgeLeft_ιMulti, wedge1_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_formToVec_ιMulti]
  simp [innerSL_apply_apply]

/-! ### Linearity, injectivity and the basic properties of `formInner` -/

theorem formToVec_injective {p : ℕ} {x : M} :
    Function.Injective (formToVec : (TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) → _) := by
  intro a b h
  ext v
  rw [← inner_formToVec_ιMulti, ← inner_formToVec_ιMulti, h]

theorem formToVec_add {p : ℕ} {x : M} (a b : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) :
    formToVec (a + b) = formToVec a + formToVec b := by
  refine eq_of_inner_ιMulti fun v ↦ ?_
  rw [inner_add_left, inner_formToVec_ιMulti, inner_formToVec_ιMulti, inner_formToVec_ιMulti]
  rfl

theorem formToVec_smul {p : ℕ} {x : M} (c : ℝ) (a : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) :
    formToVec (c • a) = c • formToVec a := by
  refine eq_of_inner_ιMulti fun v ↦ ?_
  rw [inner_smul_left, inner_formToVec_ιMulti, inner_formToVec_ιMulti]
  simp

theorem formToVec_zero {p : ℕ} {x : M} :
    formToVec (0 : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) = 0 := by
  refine eq_of_inner_ιMulti fun v ↦ ?_
  rw [inner_formToVec_ιMulti, inner_zero_left]
  rfl

theorem formToVec_neg {p : ℕ} {x : M} (a : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) :
    formToVec (-a) = -formToVec a := by
  refine eq_of_inner_ιMulti fun v ↦ ?_
  rw [inner_neg_left, inner_formToVec_ιMulti, inner_formToVec_ιMulti]
  rfl

theorem formToVec_sub {p : ℕ} {x : M} (a b : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) :
    formToVec (a - b) = formToVec a - formToVec b := by
  rw [sub_eq_add_neg, formToVec_add, formToVec_neg, ← sub_eq_add_neg]

theorem formToVec_sum {p : ℕ} {x : M} {ι : Type*} (s : Finset ι)
    (f : ι → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) :
    formToVec (∑ i ∈ s, f i) = ∑ i ∈ s, formToVec (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using formToVec_zero
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, formToVec_add, ih]

/-- `formToVec` as a linear map. -/
def formToVecₗ {p : ℕ} {x : M} :
    (TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) →ₗ[ℝ] ⋀[ℝ]^p (TangentSpace 𝓘(ℝ, E) x) where
  toFun := formToVec
  map_add' := formToVec_add
  map_smul' := formToVec_smul

theorem formInner_comm {p : ℕ} {x : M} (α β : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) :
    formInner α β = formInner β α := real_inner_comm _ _

theorem formInner_add_left {p : ℕ} {x : M} (α α' β : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) :
    formInner (α + α') β = formInner α β + formInner α' β := by
  rw [formInner, formInner, formInner, formToVec_add, inner_add_left]

theorem formInner_add_right {p : ℕ} {x : M} (α β β' : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) :
    formInner α (β + β') = formInner α β + formInner α β' := by
  rw [formInner_comm, formInner_add_left, formInner_comm α, formInner_comm α]

theorem formInner_smul_left {p : ℕ} {x : M} (c : ℝ) (α β : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) :
    formInner (c • α) β = c * formInner α β := by
  rw [formInner, formInner, formToVec_smul]
  exact real_inner_smul_left _ _ _

theorem formInner_smul_right {p : ℕ} {x : M} (c : ℝ) (α β : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) :
    formInner α (c • β) = c * formInner α β := by
  rw [formInner_comm, formInner_smul_left, formInner_comm]

theorem formInner_neg_left {p : ℕ} {x : M} (α β : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) :
    formInner (-α) β = -formInner α β := by
  rw [formInner, formInner, formToVec_neg, inner_neg_left]

theorem formInner_neg_right {p : ℕ} {x : M} (α β : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) :
    formInner α (-β) = -formInner α β := by
  rw [formInner_comm, formInner_neg_left, formInner_comm]

theorem formInner_sub_left {p : ℕ} {x : M} (α α' β : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) :
    formInner (α - α') β = formInner α β - formInner α' β := by
  rw [formInner, formInner, formInner, formToVec_sub, inner_sub_left]

theorem formInner_sub_right {p : ℕ} {x : M} (α β β' : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) :
    formInner α (β - β') = formInner α β - formInner α β' := by
  rw [formInner_comm, formInner_sub_left, formInner_comm α, formInner_comm α]

theorem formInner_sum_left {p : ℕ} {x : M} {ι : Type*} (s : Finset ι)
    (f : ι → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ)
    (β : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) :
    formInner (∑ i ∈ s, f i) β = ∑ i ∈ s, formInner (f i) β := by
  rw [formInner, formToVec_sum, sum_inner]
  rfl

theorem formInner_sum_right {p : ℕ} {x : M} {ι : Type*} (s : Finset ι)
    (α : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ)
    (f : ι → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) :
    formInner α (∑ i ∈ s, f i) = ∑ i ∈ s, formInner α (f i) := by
  rw [formInner_comm, formInner_sum_left]
  exact Finset.sum_congr rfl fun i _ ↦ formInner_comm _ _

theorem formInner_self_nonneg {p : ℕ} {x : M} (α : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) :
    0 ≤ formInner α α :=
  real_inner_self_nonneg

theorem formInner_self_eq_zero {p : ℕ} {x : M} {α : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ} :
    formInner α α = 0 ↔ α = 0 := by
  rw [formInner, inner_self_eq_zero, ← formToVec_zero (p := p) (x := x)]
  exact formToVec_injective.eq_iff

theorem formInner_ιMulti {p : ℕ} {x : M} (a : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ)
    (v : Fin p → TangentSpace 𝓘(ℝ, E) x) :
    ⟪formToVec a, exteriorPower.ιMulti ℝ p v⟫ = a v := inner_formToVec_ιMulti a v

/-- `⟨α, β⟩ = ∑_I α(e_I) β(e_I)` over the orthonormal basis `e_I = e_{i₁} ∧ … ∧ e_{i_p}`
(`I` ranging over the `p`-element subsets) induced by an orthonormal basis `b`. -/
theorem formInner_eq_sum {p : ℕ} {x : M} {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) x))
    (α β : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) :
    formInner α β = ∑ s : Set.powersetCard ι p,
      α (fun i ↦ b (Set.powersetCard.ofFinEmbEquiv.symm s i)) *
        β (fun i ↦ b (Set.powersetCard.ofFinEmbEquiv.symm s i)) := by
  rw [formInner, ← (b.exteriorPower p).sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have h : (b.exteriorPower p) s = exteriorPower.ιMulti ℝ p
      (fun i ↦ b (Set.powersetCard.ofFinEmbEquiv.symm s i)) := by
    rw [← OrthonormalBasis.coe_toBasis, OrthonormalBasis.toBasis_exteriorPower,
      exteriorPower.basis_apply]
    rfl
  rw [h, inner_formToVec_ιMulti, real_inner_comm, inner_formToVec_ιMulti]

/-! ### Adjoints: `ε* = ι` and `(derivAct A)* = derivAct Aᵀ` -/

theorem inner_wedgeLeft_formToVec_interior {p : ℕ} {x : M} (v : TangentSpace 𝓘(ℝ, E) x)
    (β : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (p + 1)]→L[ℝ] ℝ) (ξ : ⋀[ℝ]^p (TangentSpace 𝓘(ℝ, E) x)) :
    ⟪ξ, formToVec (interior v β)⟫ = ⟪wedgeLeft v p ξ, formToVec β⟫ := by
  induction ξ using wedge_induction with
  | h0 => simp
  | hadd a b ha hb => rw [map_add, inner_add_left, inner_add_left, ha, hb]
  | hsmul c a ha =>
    have h1 : ⟪c • a, formToVec (interior v β)⟫ = c * ⟪a, formToVec (interior v β)⟫ :=
      real_inner_smul_left _ _ _
    rw [h1, ha, map_smul]
    exact (real_inner_smul_left _ _ _).symm
  | hgen u =>
    rw [wedgeLeft_ιMulti, real_inner_comm, real_inner_comm (formToVec β), inner_formToVec_ιMulti,
      inner_formToVec_ιMulti]
    rfl

/-- `ε* = ι` (printed p. 21): `⟨v^♭ ∧ η, β⟩ = ⟨η, ι_v β⟩`. -/
theorem formInner_wedge1_innerSL {p : ℕ} {x : M} (v : TangentSpace 𝓘(ℝ, E) x)
    (η : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ)
    (β : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    formInner (wedge1 (V := TangentSpace 𝓘(ℝ, E) x) (innerSL ℝ v) η) β =
      formInner η (interior v β) := by
  rw [formInner, formInner, formToVec_wedge1_innerSL, ← inner_wedgeLeft_formToVec_interior]

/-- `formToVec` intertwines `derivAct A` with the derivation extension of the adjoint. -/
theorem formToVec_derivAct {p : ℕ} {x : M} (A B : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (hAB : ∀ u w, ⟪B u, w⟫ = ⟪u, A w⟫) (α : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) :
    formToVec (derivAct (V := TangentSpace 𝓘(ℝ, E) x) A α) =
      wedgeDeriv p (B : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x) (formToVec α) := by
  refine eq_of_inner_ιMulti fun w ↦ ?_
  rw [inner_formToVec_ιMulti, derivAct_apply,
    inner_wedgeDeriv_adjoint (B : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x)
      (A : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x) hAB, wedgeDeriv_ιMulti,
    inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_formToVec_ιMulti]
  rfl

/-- `(derivAct A)* = derivAct Aᵀ` for the pointwise inner product of forms. -/
theorem formInner_derivAct {p : ℕ} {x : M} (A B : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (hAB : ∀ u w, ⟪A u, w⟫ = ⟪u, B w⟫) (α β : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) :
    formInner (derivAct (V := TangentSpace 𝓘(ℝ, E) x) A α) β =
      formInner α (derivAct (V := TangentSpace 𝓘(ℝ, E) x) B β) := by
  have hBA : ∀ u w, ⟪B u, w⟫ = ⟪u, A w⟫ := fun u w ↦ by
    rw [real_inner_comm, ← hAB, real_inner_comm]
  rw [formInner, formInner, formToVec_derivAct A B hBA α, formToVec_derivAct B A hAB β,
    inner_wedgeDeriv_adjoint _ _ hBA]

/-- `derivAct A` is skew-adjoint for the pointwise inner product when `A` is skew-adjoint. -/
theorem formInner_derivAct_skew {p : ℕ} {x : M}
    (A : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (hA : ∀ u w, ⟪A u, w⟫ = -⟪u, A w⟫) (α β : TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) :
    formInner (derivAct (V := TangentSpace 𝓘(ℝ, E) x) A α) β =
      -formInner α (derivAct (V := TangentSpace 𝓘(ℝ, E) x) A β) := by
  have h := formInner_derivAct A (-A)
    (fun u w ↦ by rw [hA, ContinuousLinearMap.neg_apply, inner_neg_right]) α β
  rw [h, derivAct_neg, formInner_neg_right]

/-! ### `formToVec` is a linear equivalence -/

theorem continuous_inner_ιMulti {p : ℕ} {x : M} (ξ : ⋀[ℝ]^p (TangentSpace 𝓘(ℝ, E) x)) :
    Continuous (fun v : Fin p → TangentSpace 𝓘(ℝ, E) x ↦ ⟪ξ, exteriorPower.ιMulti ℝ p v⟫) := by
  induction ξ using wedge_induction with
  | h0 => simpa using continuous_const
  | hadd a b ha hb =>
    simp only [inner_add_left]
    exact ha.add hb
  | hsmul c a ha =>
    have h1 : ∀ v : Fin p → TangentSpace 𝓘(ℝ, E) x,
        ⟪c • a, exteriorPower.ιMulti ℝ p v⟫ = c * ⟪a, exteriorPower.ιMulti ℝ p v⟫ := fun v ↦
      real_inner_smul_left _ _ _
    simp only [h1]
    exact ha.const_smul c
  | hgen u =>
    simp only [exteriorPower.inner_ιMulti_ιMulti]
    refine Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
    exact (innerSL ℝ (u j)).continuous.comp (continuous_apply i)

/-- The `p`-form with `α(v) = ⟪ξ, v₁ ∧ … ∧ v_p⟫` (inverse of `formToVec`). -/
def formOfVec {p : ℕ} {x : M} (ξ : ⋀[ℝ]^p (TangentSpace 𝓘(ℝ, E) x)) :
    TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ :=
  { toFun := fun v ↦ ⟪ξ, exteriorPower.ιMulti ℝ p v⟫
    map_update_add' := fun v i a b ↦ by
      rw [(exteriorPower.ιMulti ℝ p).map_update_add, inner_add_right]
    map_update_smul' := fun v i c a ↦ by
      rw [(exteriorPower.ιMulti ℝ p).map_update_smul]
      exact real_inner_smul_right _ _ _
    cont := continuous_inner_ιMulti ξ
    map_eq_zero_of_eq' := fun v i j h hne ↦ by
      rw [(exteriorPower.ιMulti ℝ p).map_eq_zero_of_eq v h hne, inner_zero_right] }

theorem formOfVec_apply {p : ℕ} {x : M} (ξ : ⋀[ℝ]^p (TangentSpace 𝓘(ℝ, E) x))
    (v : Fin p → TangentSpace 𝓘(ℝ, E) x) :
    formOfVec ξ v = ⟪ξ, exteriorPower.ιMulti ℝ p v⟫ := rfl

theorem formToVec_formOfVec {p : ℕ} {x : M} (ξ : ⋀[ℝ]^p (TangentSpace 𝓘(ℝ, E) x)) :
    formToVec (formOfVec ξ) = ξ :=
  eq_of_inner_ιMulti fun v ↦ by rw [inner_formToVec_ιMulti, formOfVec_apply]

theorem formToVec_surjective {p : ℕ} {x : M} :
    Function.Surjective
      (formToVec : (TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) → _) :=
  fun ξ ↦ ⟨formOfVec ξ, formToVec_formOfVec ξ⟩

/-- `formToVec` as a linear equivalence `Λ^p T*_xM ≃ₗ ⋀^p T_xM`. -/
def formToVecEquiv {p : ℕ} {x : M} :
    (TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) ≃ₗ[ℝ] ⋀[ℝ]^p (TangentSpace 𝓘(ℝ, E) x) :=
  LinearEquiv.ofBijective formToVecₗ ⟨formToVec_injective, formToVec_surjective⟩

end RicciGeometry
