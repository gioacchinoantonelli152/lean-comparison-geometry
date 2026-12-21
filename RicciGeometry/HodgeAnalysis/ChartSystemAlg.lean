module

public import RicciGeometry.HodgeAnalysis.AtlasRecon

/-!
# Algebra for the chart weak system

Pure linear algebra used to expand the covariant derivative of a form in an orthonormal frame:

* `exists_tupleCoeff`: the value of an alternating map on an arbitrary index tuple of a frame is a
  fixed linear combination (coefficients `0, ±1`) of its values on the sorted sub-tuples;
* `sum_smul_eq_of_orthonormal`: `u = ∑ᵢ g(aᵢ, u) aᵢ` for a `g`-orthonormal family of `n` vectors
  in an `n`-dimensional space with a positive definite symmetric bilinear form `g`;
* `sum_bilin_orthonormal`: `∑ᵢ B(bᵢ, bᵢ)` does not depend on the orthonormal basis;
* `detCAM`: the determinant as a continuous alternating map in the rows, and the determinant of the
  0/1 matrix of two increasing multi-indices;
* `contDiffOn_compCLM`: smoothness of `y ↦ (F y).compContinuousLinearMap (G y)`.
-/

@[expose] public section

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace RicciGeometry

local notation "emb" => Set.powersetCard.ofFinEmbEquiv.symm

/-! ### Tuples versus sorted sub-tuples -/

theorem exists_tupleCoeff_aux (p n : ℕ) (t : Fin p → Fin n) :
    ∃ σ : Set.powersetCard (Fin n) p → ℝ, ∀ (V : Type) [AddCommGroup V] [Module ℝ V]
      [TopologicalSpace V] (f : V [⋀^Fin p]→L[ℝ] ℝ) (e : Fin n → V),
      f (fun l ↦ e (t l)) = ∑ L, σ L * f (fun l ↦ e (emb L l)) := by
  classical
  by_cases ht : Function.Injective t
  · set S : Finset (Fin n) := Finset.univ.image t with hSdef
    have hS : S.card = p := by
      rw [hSdef, Finset.card_image_of_injective _ ht, Finset.card_univ, Fintype.card_fin]
    set g : Fin p ↪o Fin n := Finset.orderEmbOfFin S hS with hg
    have hrange : ∀ i, ∃ j, g j = t i := fun i ↦ by
      have : t i ∈ Set.range g := by
        rw [hg, Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      exact this
    choose σ hσ using hrange
    have hσi : Function.Injective σ := fun i j hij ↦ ht (by rw [← hσ i, ← hσ j, hij])
    let pm : Equiv.Perm (Fin p) := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσi)
    set s : Set.powersetCard (Fin n) p := Set.powersetCard.ofFinEmbEquiv g with hs
    have hemb : emb s = g := by rw [hs]; exact Equiv.symm_apply_apply _ _
    refine ⟨fun L ↦ if L = s then ((Equiv.Perm.sign pm : ℤˣ) : ℝ) else 0, ?_⟩
    intro V _ _ _ f e
    have key : (fun l ↦ e (t l)) = (fun l ↦ e (emb s l)) ∘ pm := by
      funext l
      simp only [Function.comp, hemb]
      show e (t l) = e (g (σ l))
      rw [hσ]
    have hperm := f.toAlternatingMap.map_perm (fun l ↦ e (emb s l)) pm
    have h1 : f (fun l ↦ e (t l)) = Equiv.Perm.sign pm • f (fun l ↦ e (emb s l)) := by
      rw [key]; exact hperm
    rw [h1]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Units.smul_def, zsmul_eq_mul]
  · refine ⟨fun _ ↦ 0, ?_⟩
    intro V _ _ _ f e
    have h0 : f (fun l ↦ e (t l)) = 0 :=
      f.map_eq_zero_of_not_injective _ (fun hi ↦ ht (Function.Injective.of_comp (f := e) hi))
    simp [h0]

/-- The coefficients of `exists_tupleCoeff_aux`, chosen. -/
def tupleCoeff (p n : ℕ) (t : Fin p → Fin n) : Set.powersetCard (Fin n) p → ℝ :=
  (exists_tupleCoeff_aux p n t).choose

theorem tupleCoeff_spec {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {p n : ℕ}
    (f : V [⋀^Fin p]→L[ℝ] ℝ) (e : Fin n → V) (t : Fin p → Fin n) :
    f (fun l ↦ e (t l)) = ∑ L, tupleCoeff p n t L * f (fun l ↦ e (emb L l)) :=
  (exists_tupleCoeff_aux p n t).choose_spec V f e

/-! ### Orthonormal expansion for a positive definite bilinear form -/

section Orthonormal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem sum_smul_eq_of_orthonormal {n : ℕ} (hn : Module.finrank ℝ E = n)
    (g : E →L[ℝ] E →L[ℝ] ℝ) (hpos : ∀ u : E, u ≠ 0 → 0 < g u u)
    (hsymm : ∀ u w, g u w = g w u) (a : Fin n → E)
    (ha : ∀ j k, g (a j) (a k) = if j = k then 1 else 0) (u : E) :
    ∑ i, g (a i) u • a i = u := by
  classical
  have hli : LinearIndependent ℝ a := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have := congrArg (fun w ↦ g (a k) w) hc
    simp only [map_sum, map_smul, ha, smul_eq_mul, mul_ite, mul_one, mul_zero, map_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
    simpa [eq_comm] using this
  have hspan : Submodule.span ℝ (Set.range a) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hn])
  set N : E := ∑ i, g (a i) u • a i - u with hN
  have hNj : ∀ j, g (a j) N = 0 := by
    intro j
    rw [hN, map_sub, map_sum]
    simp only [map_smul, ha, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, sub_self]
  have hall : ∀ w ∈ Submodule.span ℝ (Set.range a), g w N = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨j, rfl⟩ := hw; exact hNj j
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, add_apply, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, smul_apply, hx, smul_zero]
  have hNN : g N N = 0 := by
    have : N ∈ Submodule.span ℝ (Set.range a) := by rw [hspan]; trivial
    have h := hall N this
    rw [hsymm] at h; exact h
  by_contra hne
  have hN0 : N ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp (hN ▸ h0))
  exact absurd hNN (hpos N hN0).ne'

end Orthonormal

/-! ### Basis independence of a trace -/

theorem sum_bilin_orthonormal {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι κ : Type*} [Fintype ι] [Fintype κ] (b : OrthonormalBasis ι ℝ V)
    (f : OrthonormalBasis κ ℝ V) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    ∑ i, B (b i) (b i) = ∑ j, B (f j) (f j) := by
  classical
  have hgen : ∀ u w, B u w = ∑ j, ∑ k, ⟪f k, u⟫ * ⟪f j, w⟫ * B (f k) (f j) := by
    intro u w
    have h : B u w = B (∑ j, ⟪f j, u⟫ • f j) (∑ k, ⟪f k, w⟫ • f k) := by
      rw [f.sum_repr', f.sum_repr']
    rw [h]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hexp : ∀ i, B (b i) (b i) =
      ∑ j, ∑ k, ⟪f k, b i⟫ * ⟪b i, f j⟫ * B (f k) (f j) := by
    intro i
    rw [hgen]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_comm (b i) (f j)]
  calc ∑ i, B (b i) (b i)
      = ∑ i, ∑ j, ∑ k, ⟪f k, b i⟫ * ⟪b i, f j⟫ * B (f k) (f j) :=
        Finset.sum_congr rfl fun i _ ↦ hexp i
    _ = ∑ j, ∑ k, (∑ i, ⟪f k, b i⟫ * ⟪b i, f j⟫) * B (f k) (f j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]
    _ = ∑ j, B (f j) (f j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [b.sum_inner_mul_inner, f.inner_eq_ite, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-! ### The determinant as a continuous alternating map -/

/-- The determinant of a `p × p` matrix as a continuous alternating map in its rows. -/
def detCAM (p : ℕ) : (Fin p → ℝ) [⋀^Fin p]→L[ℝ] ℝ :=
  { (Matrix.detRowAlternating : (Fin p → ℝ) [⋀^Fin p]→ₗ[ℝ] ℝ) with
    cont := by
      show Continuous (fun m : Fin p → Fin p → ℝ ↦ Matrix.det (Matrix.of m))
      exact continuous_id.matrix_det }

theorem detCAM_apply (p : ℕ) (m : Fin p → Fin p → ℝ) :
    detCAM p m = Matrix.det (Matrix.of m) := rfl

/-- The determinant of the 0/1 matrix of two increasing multi-indices is the Kronecker delta. -/
theorem det_frame_delta {n p : ℕ} (J K : Set.powersetCard (Fin n) p) :
    (Matrix.of fun b a : Fin p ↦ if emb J a = emb K b then (1 : ℝ) else 0).det =
      if J = K then 1 else 0 := by
  classical
  by_cases h : J = K
  · subst h
    have : (Matrix.of fun b a : Fin p ↦ if emb J a = emb J b then (1 : ℝ) else 0) = 1 := by
      ext b a
      simp [Matrix.one_apply, (emb J).injective.eq_iff, eq_comm]
    rw [this, Matrix.det_one]; simp
  · simp only [h, ite_false]
    have : ∃ a, emb J a ∉ Set.range (emb K) := by
      by_contra hall
      push Not at hall
      apply h
      have hsub : (J : Finset (Fin n)) ⊆ K := by
        intro i hi
        have hi' : i ∈ Set.range (emb J) :=
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J i).2 hi
        obtain ⟨a, rfl⟩ := hi'
        exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem K _).1 (hall a)
      exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub
        (by rw [Set.powersetCard.card_eq, Set.powersetCard.card_eq]))
    obtain ⟨a, ha⟩ := this
    refine Matrix.det_eq_zero_of_column_eq_zero a fun b ↦ ?_
    have : emb J a ≠ emb K b := fun hb ↦ ha ⟨b, hb.symm⟩
    simp [this]

/-! ### Smoothness of pulling back an alternating map -/

theorem contDiffOn_compCLM {X E₁ E₂ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {p : ℕ} {s : Set X} {F : X → E₂ [⋀^Fin p]→L[ℝ] ℝ} {G : X → E₁ →L[ℝ] E₂}
    (hF : ContDiffOn ℝ ∞ F s) (hG : ContDiffOn ℝ ∞ G s) :
    ContDiffOn ℝ ∞ (fun x ↦ (F x).compContinuousLinearMap (G x)) s := by
  have h := (contMDiffOn_iff_contDiffOn.mpr hG).compContinuousLinearMapCLM (ι := Fin p)
    (F₃ := ℝ)
  exact ((contMDiffOn_iff_contDiffOn.mp h).clm_apply hF).congr fun x _ ↦ rfl

end RicciGeometry
