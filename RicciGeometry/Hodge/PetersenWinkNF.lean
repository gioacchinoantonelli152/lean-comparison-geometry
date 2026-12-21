module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Normal form of a skew-adjoint endomorphism (helper for Petersen–Wink, Lemma 2.2 (c))

For a skew-adjoint `A` on a finite-dimensional real inner product space there is an orthonormal
basis `b` and an involution `σ` with `A (b x) = θ x • b (σ x)`: `A` is a direct sum of
rotations of orthogonal planes and of a zero block.
-/

@[expose] public section

noncomputable section

open Module
open scoped RealInnerProductSpace

namespace RicciGeometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Normal-form data on an invariant subspace `U`. -/
def SkewNF (A : V →ₗ[ℝ] V) (U : Submodule ℝ V) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (b : ι → V) (σ : ι → ι) (θ : ι → ℝ),
    Orthonormal ℝ b ∧ (∀ i, b i ∈ U) ∧ U ≤ Submodule.span ℝ (Set.range b) ∧
      (∀ i, σ (σ i) = i) ∧ ∀ i, A (b i) = θ i • b (σ i)

theorem skewNF_base (A : V →ₗ[ℝ] V) (U : Submodule ℝ V) (h0 : ∀ x ∈ U, A x = 0) :
    SkewNF A U := by
  let b := stdOrthonormalBasis ℝ U
  refine ⟨Fin (finrank ℝ U), inferInstance, fun i ↦ (b i : V), id, fun _ ↦ 0, ?_,
    fun i ↦ (b i).2, ?_, fun _ ↦ rfl, fun i ↦ ?_⟩
  · exact b.orthonormal.comp_linearIsometry U.subtypeₗᵢ
  · intro x hx
    have h := congrArg (fun y : U ↦ (y : V)) (b.sum_repr' ⟨x, hx⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    rw [← h]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · simp [h0 _ (b i).2]

theorem skewNF_step (A : V →ₗ[ℝ] V) (hA : ∀ x y, ⟪A x, y⟫ = -⟪x, A y⟫) (U : Submodule ℝ V)
    (hU : ∀ x ∈ U, A x ∈ U) (x0 : V) (hx0 : x0 ∈ U) (hAx0 : A x0 ≠ 0) :
    ∃ (u w : V) (s : ℝ), u ∈ U ∧ 0 < s ∧ ⟪u, u⟫ = 1 ∧ ⟪w, w⟫ = 1 ∧ ⟪u, w⟫ = 0 ∧
      A u = s • w ∧ A w = (-s) • u := by
  classical
  let T : U →ₗ[ℝ] U := LinearMap.restrict (-(A ∘ₗ A))
    (fun x hx ↦ U.neg_mem (hU _ (hU _ hx)))
  have hTx : ∀ x : U, (T x : V) = -(A (A x)) := fun x ↦ rfl
  have hT : T.IsSymmetric := fun x y ↦ by
    rw [Submodule.coe_inner, Submodule.coe_inner, hTx, hTx, inner_neg_left, inner_neg_right,
      hA (A x) y, hA x (A y)]
    simp
  have hTinner : ∀ x : U, ⟪(x : V), (T x : V)⟫ = ⟪A x, A x⟫ := fun x ↦ by
    rw [hTx, inner_neg_right, ← hA]
  have hn : finrank ℝ U = finrank ℝ U := rfl
  obtain ⟨i, hi⟩ : ∃ i, hT.eigenvalues hn i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hT0 : ∀ x : U, T x = 0 := fun x ↦ by
      conv_lhs => rw [← (hT.eigenvectorBasis hn).sum_repr' x]
      simp [map_sum, map_smul, hT.apply_eigenvectorBasis, hcon]
    have h1 := hTinner ⟨x0, hx0⟩
    rw [hT0] at h1
    simp only [Submodule.coe_zero, inner_zero_right] at h1
    exact hAx0 (inner_self_eq_zero.mp h1.symm)
  set u' := hT.eigenvectorBasis hn i with hu'
  set μ := hT.eigenvalues hn i with hμ
  have hTu : T u' = μ • u' := hT.apply_eigenvectorBasis hn i
  have hu1 : ⟪(u' : V), (u' : V)⟫ = 1 := by
    have := (hT.eigenvectorBasis hn).orthonormal.1 i
    rw [← hu']  at this
    rw [real_inner_self_eq_norm_sq]
    have h2 : ‖(u' : V)‖ = 1 := by simpa using this
    rw [h2]; norm_num
  have hAAu : A (A (u' : V)) = -(μ • (u' : V)) := by
    have := hTx u'
    rw [hTu] at this
    simp only [Submodule.coe_smul] at this
    rw [this, neg_neg]
  have hAu2 : ⟪A (u' : V), A (u' : V)⟫ = μ := by
    have := hTinner u'
    rw [hTu] at this
    simp only [Submodule.coe_smul, inner_smul_right] at this
    rw [← this]
    rw [hu1, mul_one]
  have hμpos : 0 < μ := by
    rcases (real_inner_self_nonneg (x := A (u' : V))).lt_or_eq with h | h
    · rw [hAu2] at h; exact h
    · exfalso; rw [hAu2] at h; exact hi h.symm
  set s := Real.sqrt μ with hs
  have hspos : 0 < s := Real.sqrt_pos.mpr hμpos
  have hss : s * s = μ := Real.mul_self_sqrt hμpos.le
  have hu0 : ⟪(u' : V), A (u' : V)⟫ = 0 := by
    have := hA (u' : V) (u' : V)
    rw [real_inner_comm] at this
    linarith
  refine ⟨(u' : V), s⁻¹ • A (u' : V), s, u'.2, hspos, hu1, ?_, ?_, ?_, ?_⟩
  · rw [inner_smul_left, inner_smul_right, hAu2]
    simp only [conj_trivial]
    field_simp
    rw [← hss]; ring
  · rw [inner_smul_right, hu0, mul_zero]
  · rw [smul_smul, mul_inv_cancel₀ hspos.ne', one_smul]
  · rw [map_smul, hAAu, smul_neg, smul_smul, ← hss, neg_smul]
    field_simp

theorem skewNF_all (A : V →ₗ[ℝ] V) (hA : ∀ x y, ⟪A x, y⟫ = -⟪x, A y⟫) :
    ∀ (n : ℕ) (U : Submodule ℝ V), finrank ℝ U = n → (∀ x ∈ U, A x ∈ U) → SkewNF A U := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U hn hU
  by_cases h0 : ∀ x ∈ U, A x = 0
  · exact skewNF_base A U h0
  push Not at h0
  obtain ⟨x0, hx0, hAx0⟩ := h0
  obtain ⟨u, w, s, huU, hs, huu, hww, huw, hAu, hAw⟩ := skewNF_step A hA U hU x0 hx0 hAx0
  set U' : Submodule ℝ V := U ⊓ (ℝ ∙ u)ᗮ ⊓ (ℝ ∙ w)ᗮ with hU'
  have hmem : ∀ x, x ∈ U' ↔ x ∈ U ∧ ⟪u, x⟫ = 0 ∧ ⟪w, x⟫ = 0 := fun x ↦ by
    simp only [hU', Submodule.mem_inf, Submodule.mem_orthogonal_singleton_iff_inner_right]
    tauto
  have hlt : finrank ℝ U' < n := by
    rw [← hn]
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne (fun x hx ↦ ((hmem x).mp hx).1) fun h ↦ ?_
    have : u ∈ U' := h ▸ huU
    have := ((hmem u).mp this).2.1
    rw [huu] at this
    exact one_ne_zero this
  have hwU : w ∈ U := by
    have h1 := U.smul_mem s⁻¹ (hU u huU)
    rwa [hAu, smul_smul, inv_mul_cancel₀ hs.ne', one_smul] at h1
  have hinv : ∀ x ∈ U', A x ∈ U' := fun x hx ↦ by
    obtain ⟨h1, h2, h3⟩ := (hmem x).mp hx
    refine (hmem _).mpr ⟨hU _ h1, ?_, ?_⟩
    · have := hA u x
      rw [hAu, real_inner_smul_left, h3, mul_zero] at this
      linarith
    · have := hA w x
      rw [hAw, real_inner_smul_left, h2, mul_zero] at this
      linarith
  obtain ⟨ι', _, b', σ', θ', hon', hmem', hsp', hσ', hAb'⟩ := ih _ hlt U' rfl hinv
  have hub : ∀ i, ⟪u, b' i⟫ = 0 := fun i ↦ ((hmem _).mp (hmem' i)).2.1
  have hwb : ∀ i, ⟪w, b' i⟫ = 0 := fun i ↦ ((hmem _).mp (hmem' i)).2.2
  have hwu : ⟪w, u⟫ = 0 := by rw [real_inner_comm]; exact huw
  have hun : ‖u‖ = 1 := by
    have h := huu; rw [real_inner_self_eq_norm_sq] at h; nlinarith [norm_nonneg u]
  have hwn : ‖w‖ = 1 := by
    have h := hww; rw [real_inner_self_eq_norm_sq] at h; nlinarith [norm_nonneg w]
  refine ⟨ι' ⊕ Bool, inferInstance, Sum.elim b' (fun t ↦ if t then u else w),
    Sum.map σ' (fun t ↦ !t), Sum.elim θ' (fun t ↦ if t then s else -s), ?_, ?_, ?_, ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    rintro (i | i) (j | j)
    · simpa using orthonormal_iff_ite.mp hon' i j
    · cases j
      · simp [real_inner_comm, hwb]
      · simp [real_inner_comm, hub]
    · cases i
      · simp [hwb]
      · simp [hub]
    · cases i <;> cases j <;> simp [huw, hwu, hun, hwn]
  · rintro (i | j)
    · exact ((hmem _).mp (hmem' i)).1
    · cases j
      · exact hwU
      · exact huU
  · intro x hx
    have hx1 : x - ⟪u, x⟫ • u - ⟪w, x⟫ • w ∈ U' := by
      refine (hmem _).mpr ⟨U.sub_mem (U.sub_mem hx (U.smul_mem _ huU)) (U.smul_mem _ hwU), ?_, ?_⟩
      · simp only [inner_sub_right, real_inner_smul_right, huu, huw]; ring
      · simp only [inner_sub_right, real_inner_smul_right, hwu, hww]; ring
    have h2 := hsp' hx1
    have h3 : Submodule.span ℝ (Set.range b') ≤
        Submodule.span ℝ (Set.range (Sum.elim b' (fun t : Bool ↦ if t then u else w))) :=
      Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩)
    have hu' : u ∈ Submodule.span ℝ (Set.range (Sum.elim b' (fun t : Bool ↦ if t then u else w))) :=
      Submodule.subset_span ⟨Sum.inr true, by simp⟩
    have hw' : w ∈ Submodule.span ℝ (Set.range (Sum.elim b' (fun t : Bool ↦ if t then u else w))) :=
      Submodule.subset_span ⟨Sum.inr false, by simp⟩
    have hx' : x = (x - ⟪u, x⟫ • u - ⟪w, x⟫ • w) + ⟪u, x⟫ • u + ⟪w, x⟫ • w := by abel
    rw [hx']
    exact Submodule.add_mem _ (Submodule.add_mem _ (h3 h2) (Submodule.smul_mem _ _ hu'))
      (Submodule.smul_mem _ _ hw')
  · rintro (i | j)
    · simp [hσ']
    · cases j <;> simp
  · rintro (i | j)
    · simp [hAb']
    · cases j
      · simp [hAw]
      · simp [hAu]

/-- **Normal form of a skew-adjoint endomorphism.** -/
theorem exists_skew_normal_form (A : V →ₗ[ℝ] V) (hA : ∀ x y, ⟪A x, y⟫ = -⟪x, A y⟫) :
    ∃ (N : ℕ) (b : OrthonormalBasis (Fin N) ℝ V) (σ : Fin N → Fin N) (θ : Fin N → ℝ),
      (∀ i, σ (σ i) = i) ∧ ∀ i, A (b i) = θ i • b (σ i) := by
  obtain ⟨ι, _, b, σ, θ, hon, -, hsp, hσ, hAb⟩ :=
    skewNF_all A hA _ ⊤ rfl (fun _ _ ↦ Submodule.mem_top)
  let B : OrthonormalBasis ι ℝ V := OrthonormalBasis.mk hon (by simpa using hsp)
  have hB : ∀ i, B i = b i := fun i ↦ by simp [B]
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, B.reindex e, fun i ↦ e (σ (e.symm i)), fun i ↦ θ (e.symm i),
    fun i ↦ by simp [hσ], fun i ↦ ?_⟩
  simp [hB, hAb]

end RicciGeometry
