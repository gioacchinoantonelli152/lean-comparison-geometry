module

public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Bounded diagonal operators in a Hilbert basis

For a Hilbert basis `b` of a real Hilbert space `H` and a bounded `f : ι → ℝ`, `hmDiag b f hf` is
the bounded operator `x ↦ Σ f i ⟪b i, x⟫ b i`. It is built through the isometry
`b.repr : H ≃ₗᵢ ℓ²(ι)` and pointwise multiplication. Basic algebra (`add`, `sub`, `smul`, `mul`),
the norm bound `‖hmDiag b f hf‖ ≤ C`, symmetry, positivity and the Parseval formulas are proved.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped RealInnerProductSpace Topology ENNReal

set_option linter.unusedSectionVars false

namespace RicciGeometry

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pointwise multiplication of an `ℓ²` sequence by a bounded sequence. -/
def hmMulL2 (f : ι → ℝ) (hf : ∃ C, ∀ i, |f i| ≤ C) (y : lp (fun _ : ι ↦ ℝ) 2) :
    lp (fun _ : ι ↦ ℝ) 2 :=
  ⟨fun i ↦ f i * y i, by
    obtain ⟨C, hC⟩ := hf
    refine memℓp_gen ?_
    have hs := (lp.memℓp y).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    refine Summable.of_nonneg_of_le (fun i ↦ by positivity) (fun i ↦ ?_) (hs.mul_left (C ^ 2))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Real.norm_eq_abs]
    rw [mul_pow]
    have h1 : |f i| ≤ C := hC i
    have h2 : |f i| ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact mul_le_mul_of_nonneg_right h2 (by positivity)⟩

theorem hmMulL2_apply (f : ι → ℝ) (hf : ∃ C, ∀ i, |f i| ≤ C) (y : lp (fun _ : ι ↦ ℝ) 2) (i : ι) :
    hmMulL2 f hf y i = f i * y i := rfl

theorem hmMulL2_norm_le (f : ι → ℝ) (hf : ∃ C, ∀ i, |f i| ≤ C) {C : ℝ} (hC : ∀ i, |f i| ≤ C)
    (y : lp (fun _ : ι ↦ ℝ) 2) : ‖hmMulL2 f hf y‖ ≤ |C| * ‖y‖ := by
  have h := lp.norm_const_smul_le (E := fun _ : ι ↦ ℝ) (p := 2) (by simp) C y
  refine le_trans (lp.norm_mono (by simp) (y := C • y) fun i ↦ ?_) (by simpa using h)
  simp only [hmMulL2_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hC i).trans (le_abs_self C)) (abs_nonneg _)

variable (b : HilbertBasis ι ℝ H)

/-- The (a priori discontinuous) linear map underlying `hmDiag`. -/
def hmDiagLin (f : ι → ℝ) (hf : ∃ C, ∀ i, |f i| ≤ C) : H →ₗ[ℝ] H where
  toFun x := b.repr.symm (hmMulL2 f hf (b.repr x))
  map_add' x y := by
    rw [← map_add]
    congr 1
    refine lp.ext (funext fun i ↦ ?_)
    simp [hmMulL2_apply, mul_add]
  map_smul' c x := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    refine lp.ext (funext fun i ↦ ?_)
    simp [hmMulL2_apply]
    ring

theorem hmDiagLin_norm_le (f : ι → ℝ) (hf : ∃ C, ∀ i, |f i| ≤ C) {C : ℝ}
    (hC : ∀ i, |f i| ≤ C) (x : H) : ‖hmDiagLin b f hf x‖ ≤ |C| * ‖x‖ := by
  simp only [hmDiagLin, LinearMap.coe_mk, AddHom.coe_mk, LinearIsometryEquiv.norm_map]
  simpa using hmMulL2_norm_le f hf hC (b.repr x)

/-- The bounded diagonal operator `Σ f i ⟪b i, ·⟫ b i`. -/
def hmDiag (f : ι → ℝ) (hf : ∃ C, ∀ i, |f i| ≤ C) : H →L[ℝ] H :=
  (hmDiagLin b f hf).mkContinuous |hf.choose| (hmDiagLin_norm_le b f hf hf.choose_spec)

variable {b}

theorem hmDiag_apply (f : ι → ℝ) (hf : ∃ C, ∀ i, |f i| ≤ C) (x : H) :
    hmDiag b f hf x = b.repr.symm (hmMulL2 f hf (b.repr x)) := rfl

/-- Coordinates of a diagonal operator. -/
theorem hmDiag_repr (f : ι → ℝ) (hf : ∃ C, ∀ i, |f i| ≤ C) (x : H) (i : ι) :
    b.repr (hmDiag b f hf x) i = f i * b.repr x i := by
  rw [hmDiag_apply, LinearIsometryEquiv.apply_symm_apply]; rfl

theorem hmDiag_hasSum (f : ι → ℝ) (hf : ∃ C, ∀ i, |f i| ≤ C) (x : H) :
    HasSum (fun i ↦ (f i * b.repr x i) • b i) (hmDiag b f hf x) :=
  b.hasSum_repr_symm (hmMulL2 f hf (b.repr x))

theorem hmDiag_norm_le {f : ι → ℝ} (hf : ∃ C, ∀ i, |f i| ≤ C) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ i, |f i| ≤ C) : ‖hmDiag b f hf‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun x ↦ ?_
  have := hmDiagLin_norm_le b f hf hC x
  rwa [abs_of_nonneg hC0] at this

/-- Two bounded operators with the same coordinates in `b` coincide. -/
theorem hmDiag_ext {T S : H →L[ℝ] H} (h : ∀ x i, b.repr (T x) i = b.repr (S x) i) : T = S := by
  ext x
  exact b.repr.injective (lp.ext (funext fun i ↦ h x i))

theorem hmDiag_add (f g : ι → ℝ) (hf : ∃ C, ∀ i, |f i| ≤ C) (hg : ∃ C, ∀ i, |g i| ≤ C)
    (hfg : ∃ C, ∀ i, |(f + g) i| ≤ C) :
    hmDiag b (f + g) hfg = hmDiag b f hf + hmDiag b g hg := by
  refine hmDiag_ext (b := b) fun x i ↦ ?_
  simp [hmDiag_repr, add_mul]

theorem hmDiag_sub (f g : ι → ℝ) (hf : ∃ C, ∀ i, |f i| ≤ C) (hg : ∃ C, ∀ i, |g i| ≤ C)
    (hfg : ∃ C, ∀ i, |(f - g) i| ≤ C) :
    hmDiag b (f - g) hfg = hmDiag b f hf - hmDiag b g hg := by
  refine hmDiag_ext (b := b) fun x i ↦ ?_
  simp [hmDiag_repr, sub_mul]

theorem hmDiag_smul (c : ℝ) (f : ι → ℝ) (hf : ∃ C, ∀ i, |f i| ≤ C)
    (hcf : ∃ C, ∀ i, |(c • f) i| ≤ C) :
    hmDiag b (c • f) hcf = c • hmDiag b f hf := by
  refine hmDiag_ext (b := b) fun x i ↦ ?_
  simp [hmDiag_repr]
  ring

theorem hmDiag_mul (f g : ι → ℝ) (hf : ∃ C, ∀ i, |f i| ≤ C) (hg : ∃ C, ∀ i, |g i| ≤ C)
    (hfg : ∃ C, ∀ i, |(f * g) i| ≤ C) :
    hmDiag b (f * g) hfg = hmDiag b f hf ∘L hmDiag b g hg := by
  refine hmDiag_ext (b := b) fun x i ↦ ?_
  simp [hmDiag_repr]
  ring

theorem hmDiag_one (hf : ∃ C, ∀ i, |(1 : ι → ℝ) i| ≤ C) :
    hmDiag b (1 : ι → ℝ) hf = ContinuousLinearMap.id ℝ H :=
  hmDiag_ext (b := b) fun x i ↦ by simp [hmDiag_repr]

theorem hmDiag_zero (hf : ∃ C, ∀ i, |(0 : ι → ℝ) i| ≤ C) :
    hmDiag b (0 : ι → ℝ) hf = 0 :=
  hmDiag_ext (b := b) fun x i ↦ by simp [hmDiag_repr]

/-- Parseval for the coordinates of any vector. -/
theorem hmBasis_hasSum_sq (y : H) : HasSum (fun i ↦ b.repr y i ^ 2) (‖y‖ ^ 2) := by
  have := b.hasSum_inner_mul_inner y y
  rw [real_inner_self_eq_norm_sq] at this
  convert this using 1
  ext i
  rw [real_inner_comm (b i) y, ← HilbertBasis.repr_apply_apply, sq]

theorem hmDiag_inner_hasSum (f : ι → ℝ) (hf : ∃ C, ∀ i, |f i| ≤ C) (x y : H) :
    HasSum (fun i ↦ f i * (b.repr x i * b.repr y i)) ⟪hmDiag b f hf x, y⟫ := by
  have := b.hasSum_inner_mul_inner (hmDiag b f hf x) y
  convert this using 1
  ext i
  rw [real_inner_comm, ← HilbertBasis.repr_apply_apply, hmDiag_repr, ← HilbertBasis.repr_apply_apply]
  ring

theorem hmDiag_isSymmetric (f : ι → ℝ) (hf : ∃ C, ∀ i, |f i| ≤ C) :
    ((hmDiag b f hf : H →L[ℝ] H) : H →ₗ[ℝ] H).IsSymmetric := by
  intro x y
  have h1 := hmDiag_inner_hasSum (b := b) f hf x y
  have h2 := hmDiag_inner_hasSum (b := b) f hf y x
  have h3 : ⟪hmDiag b f hf y, x⟫ = ⟪x, hmDiag b f hf y⟫ := real_inner_comm _ _
  simp only [ContinuousLinearMap.coe_coe]
  rw [← h3]
  refine h1.unique ?_
  convert h2 using 1
  ext i; ring

theorem hmDiag_inner_self_nonneg {f : ι → ℝ} (hf : ∃ C, ∀ i, |f i| ≤ C) (hn : ∀ i, 0 ≤ f i)
    (x : H) : 0 ≤ ⟪hmDiag b f hf x, x⟫ :=
  (hmDiag_inner_hasSum f hf x x).nonneg fun i ↦ mul_nonneg (hn i) (mul_self_nonneg _)

/-- Applying a diagonal operator to a basis vector. -/
theorem hmDiag_basis (f : ι → ℝ) (hf : ∃ C, ∀ i, |f i| ≤ C) (j : ι) :
    hmDiag b f hf (b j) = f j • b j := by
  classical
  have h := hmDiag_hasSum (b := b) f hf (b j)
  have hc : ∀ i, b.repr (b j) i = if i = j then 1 else 0 := fun i ↦ by
    rw [HilbertBasis.repr_apply_apply]
    exact (orthonormal_iff_ite.1 b.orthonormal) i j
  have h2 : HasSum (fun i ↦ (f i * b.repr (b j) i) • b i) (f j • b j) := by
    convert hasSum_ite_eq j (f j • b j) using 1
    ext i
    by_cases hi : i = j
    · subst hi; simp [hc]
    · simp [hc, hi]
  exact h.unique h2

/-- A bounded operator diagonal on the basis is `hmDiag`. -/
theorem hmDiag_eq_of_basis (T : H →L[ℝ] H) (f : ι → ℝ) (hf : ∃ C, ∀ i, |f i| ≤ C)
    (hT : ∀ i, T (b i) = f i • b i) : T = hmDiag b f hf := by
  ext x
  have h1 := (b.hasSum_repr x).mapL T
  have h2 := hmDiag_hasSum (b := b) f hf x
  refine h1.unique ?_
  convert h2 using 1
  ext i
  simp only [map_smul, hT, smul_smul]
  ring_nf

end RicciGeometry
