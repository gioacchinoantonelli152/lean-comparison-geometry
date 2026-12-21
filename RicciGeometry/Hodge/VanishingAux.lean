module

public import RicciGeometry.Forms.Prop47
public import RicciGeometry.CurvatureOperator.WeitzenbockConstant
public import IntermediateCurvature.Foundations.CurvatureAlgebraRiemann

/-!
# Pointwise curvature facts for the vanishing theorems

Lecture notes,
Section 5 (Thm 5.3, Thm 5.5, Ex 5.12, Cor 5.13).

* `exists_vec_of_oneForm`: a `1`-form at `x` is `⟨u, ·⟩`.
* `formInner_weitz_one`: `⟨R_1 a, a⟩ = Ric(u, u)` for `a = ⟨u, ·⟩`.
* `formInner_weitz_one_nonneg` (`Ric ≥ 0`) and `formInner_weitz_one_pos` (`Ric > 0`).
* `inner_weitzenbockCurvature_top`: `⟨R_n w, w⟩ = 0` for the top-degree `n`-vectors, and
  `formInner_weitz_top`: the same for `R_n` on forms.
* `formInner_weitz_const_curv`: constant sectional curvature `k` gives `⟨R_α a, a⟩ = k α (n-α) |a|²`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Module exteriorPower
open scoped Manifold ContDiff RealInnerProductSpace

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

open IntermediateCurvature

universe u

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In top degree `p = dim E` the Weitzenböck term has vanishing quadratic form: `⋀^p E` is a line
spanned by the unit frame vector, on which `⟨q_p Θ, Θ⟩ = 0` (Lemma 2.4 (7) with `s` everything). -/
theorem inner_weitzenbockCurvature_top (R : AlgCurvatureTensor E) {p : ℕ}
    (hp : finrank ℝ E = p) (w : ⋀[ℝ]^p E) : ⟪weitzenbockCurvature p R w, w⟫ = 0 := by
  classical
  subst hp
  set b := stdOrthonormalBasis ℝ E with hb
  have hs : (Finset.univ : Finset (Fin (finrank ℝ E))).card = finrank ℝ E := by simp
  set Θ := ιMulti ℝ (finrank ℝ E) (frame b Finset.univ hs) with hΘ
  have h0 : ⟪weitzenbockCurvature (finrank ℝ E) R Θ, Θ⟫ = 0 := by
    rw [hΘ, inner_weitzenbockCurvature_frame R b Finset.univ hs]
    simp
  have hne : Θ ≠ 0 := by
    intro h
    have h1 : ⟪Θ, Θ⟫ = 1 := by
      rw [hΘ, inner_ιMulti_ιMulti]
      have : (Matrix.of fun i j ↦ ⟪frame b Finset.univ hs j, frame b Finset.univ hs i⟫) = 1 := by
        ext i j
        simp only [Matrix.of_apply, Matrix.one_apply]
        have := orthonormal_iff_ite.mp (frame_orthonormal b Finset.univ hs) j i
        rw [this]
        by_cases hij : j = i
        · simp [hij]
        · simp [hij, Ne.symm hij]
      rw [this, Matrix.det_one]
    rw [h, inner_zero_left] at h1
    exact zero_ne_one h1
  have h1 : finrank ℝ (⋀[ℝ]^(finrank ℝ E) E) = 1 := by
    rw [exteriorPower.finrank_eq, Nat.choose_self]
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' Θ hne).1 h1 w
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, h0]
  simp

end Algebra

section Manifold

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

theorem finrank_tangentSpace_euclidean (x : M) :
    finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) = n := by
  change finrank ℝ (𝔼 n) = n
  simp

/-- Every `1`-form at `x` is `⟨u, ·⟩` for a vector `u`. -/
theorem exists_vec_of_oneForm {x : M} (a : FormAt (𝔼 n) 1 x) :
    ∃ u : TangentSpace 𝓘(ℝ, 𝔼 n) x, ∀ v, a ![v] = ⟪u, v⟫ := by
  let ℓ : TangentSpace 𝓘(ℝ, 𝔼 n) x →ₗ[ℝ] ℝ := a.toMultilinearMap.toLinearMap ![0] 0
  have hℓ : ∀ v, ℓ v = a ![v] := fun v ↦ by
    show a.toMultilinearMap (Function.update ![0] 0 v) = _
    have : Function.update (![0] : Fin 1 → TangentSpace 𝓘(ℝ, 𝔼 n) x) 0 v = ![v] := by
      funext i; fin_cases i; simp
    rw [this]; rfl
  refine ⟨∑ i, ℓ (onb x i) • onb x i, fun v ↦ ?_⟩
  rw [← hℓ, sum_inner]
  conv_lhs => rw [← (onb x).sum_repr' v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, real_inner_smul_left, real_inner_comm, smul_eq_mul, mul_comm]

/-- `⟨R_1 a, a⟩ = Ric(u, u)` for `a = ⟨u, ·⟩` (printed: `R_1 α = Ric(α♯, ·)`, p. 22). -/
theorem formInner_weitz_one {x : M} (a : FormAt (𝔼 n) 1 x) (u : TangentSpace 𝓘(ℝ, 𝔼 n) x)
    (hu : ∀ v, a ![v] = ⟪u, v⟫) :
    formInner (weitz 1 a) a = (curvTensor x).ricci u u := by
  have e := formToVec_eq_ιMulti_one a u hu
  show ⟪formToVec (weitz 1 a), formToVec a⟫ = _
  rw [formToVec_weitz, e]
  exact IntermediateCurvature.inner_weitzenbockCurvature_one _ u u

theorem ne_zero_of_oneForm_ne_zero {x : M} {a : FormAt (𝔼 n) 1 x} (ha : a ≠ 0)
    {u : TangentSpace 𝓘(ℝ, 𝔼 n) x} (hu : ∀ v, a ![v] = ⟪u, v⟫) : u ≠ 0 := by
  rintro rfl
  apply ha
  apply formToVec_injective
  rw [formToVec_eq_ιMulti_one a 0 hu, formToVec_zero]
  exact (ιMulti ℝ 1).map_coord_zero 0 (by simp)

/-- `Ric ≥ 0` gives `⟨R_1 a, a⟩ ≥ 0` for every `1`-form. -/
theorem formInner_weitz_one_nonneg (hRic : RicciGE n M 0) (x : M) (a : FormAt (𝔼 n) 1 x) :
    0 ≤ formInner (weitz 1 a) a := by
  obtain ⟨u, hu⟩ := exists_vec_of_oneForm a
  rw [formInner_weitz_one a u hu]
  let e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
    (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x)).reindex
      (finCongr (finrank_tangentSpace_euclidean x))
  have := hRic x e u
  rw [sum_inner_riemannCurvature_eq_ricci x e u] at this
  simpa using this

/-- Pointwise `Ric > 0` (`0 < Ric(v,v)` for `v ≠ 0`) gives `⟨R_1 a, a⟩ > 0` for nonzero `1`-forms. -/
theorem formInner_weitz_one_pos
    (hRic : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, 𝔼 n) x), v ≠ 0 → 0 < (curvTensor x).ricci v v)
    (x : M) (a : FormAt (𝔼 n) 1 x) (ha : a ≠ 0) : 0 < formInner (weitz 1 a) a := by
  obtain ⟨u, hu⟩ := exists_vec_of_oneForm a
  rw [formInner_weitz_one a u hu]
  exact hRic x u (ne_zero_of_oneForm_ne_zero ha hu)

/-- In top degree `⟨R_n a, a⟩ = 0`. -/
theorem formInner_weitz_top (x : M) (a : FormAt (𝔼 n) n x) : formInner (weitz n a) a = 0 := by
  show ⟪formToVec (weitz n a), formToVec a⟫ = 0
  rw [formToVec_weitz]
  exact inner_weitzenbockCurvature_top (E := TangentSpace 𝓘(ℝ, 𝔼 n) x)
    (curvTensor (E := 𝔼 n) x) (finrank_tangentSpace_euclidean x) (formToVec a)

/-- Constant sectional curvature `k`: `⟨R_p a, a⟩ = k p (n-p) |a|²`. -/
theorem formInner_weitz_const_curv (k : ℝ)
    (hk : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, 𝔼 n) x), ‖v‖ = 1 → ‖w‖ = 1 →
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v w = 0 → sect x v w = k)
    (x : M) (p : ℕ) (a : FormAt (𝔼 n) p x) :
    formInner (weitz p a) a = (k * p * ((n : ℝ) - p)) * formInner a a := by
  show ⟪formToVec (weitz p a), formToVec a⟫ = _
  rw [formToVec_weitz, exercise_4_6_three_manifold k hk x p]
  simp only [LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left]
  rfl

end Manifold

end RicciGeometry
