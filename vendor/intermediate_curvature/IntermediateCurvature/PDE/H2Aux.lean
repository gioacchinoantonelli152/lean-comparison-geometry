module

public import IntermediateCurvature.PDE.Caccioppoli
public import IntermediateCurvature.PDE.Local
public import IntermediateCurvature.PDE.WeakDerivRiesz

/-!
# Difference quotients of weak derivatives and of weak equations (P3, R5 support)

* `integral_mul_slope_eq_neg`: `∫ f (φ(· + h v) - φ)/h = -∫ D_{-h}^v f · φ` (turns `L²` bounds on
  `D_{-h} f` into the hypothesis of `exists_hasWeakLineDerivOn_of_slope_bound`).
* `HasWeakLineDerivOn.slope`: the difference quotient of `f` has the difference quotient of `∂f`
  as weak derivative (on a set `U'` with `U' + a ⊆ U`).
* `integral_inner_sub_comp_add_eq_zero`: translating a weak equation `∫ ⟪H, ∇ψ⟫ = 0`.
* `L²` helpers.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Function Metric
open scoped Topology ContDiff RealInnerProductSpace ENNReal

namespace IntermediateCurvature.PDE

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem integral_sq_eq_eLpNorm_sq {f : V → ℝ} (hf : MemLp f 2) :
    ∫ x, f x ^ 2 = (eLpNorm f 2).toReal ^ 2 := by
  have h := integral_mul_eq_inner hf hf
  rw [real_inner_self_eq_norm_sq, Lp.norm_toLp] at h
  rw [← h]
  congr 1; funext x; ring

theorem abs_integral_mul_le_sqrt {f g : V → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) :
    |∫ x, f x * g x| ≤ Real.sqrt (∫ x, f x ^ 2) * (eLpNorm g 2).toReal := by
  rw [integral_sq_eq_eLpNorm_sq hf, Real.sqrt_sq ENNReal.toReal_nonneg]
  exact abs_integral_mul_le hf hg

theorem integrable_inner_of_memLp {f g : V → V} (hf : MemLp f 2) (hg : MemLp g 2) :
    Integrable (fun x ↦ ⟪f x, g x⟫) :=
  (hf.norm.integrable_mul hg.norm).mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)

theorem continuous_gradient_of_contDiff {φ : V → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (gradient φ) :=
  (InnerProductSpace.toDual ℝ V).symm.continuous.comp (hφ.continuous_fderiv (by simp))

theorem memLp_gradient_of_contDiff {φ : V → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    MemLp (gradient φ) 2 :=
  (continuous_gradient_of_contDiff hφ).memLp_of_hasCompactSupport
    ((hφc.fderiv (𝕜 := ℝ)).comp_left (g := (InnerProductSpace.toDual ℝ V).symm) (by simp))

theorem memLp_comp_add {F : Type*} [NormedAddCommGroup F] {f : V → F} (hf : MemLp f 2) (a : V) :
    MemLp (fun x ↦ f (x + a)) 2 :=
  hf.comp_measurePreserving (measurePreserving_add_right volume a)

theorem memLp_slope {f : V → ℝ} (hf : MemLp f 2) (a : V) (s : ℝ) :
    MemLp (fun x ↦ (f (x + a) - f x) / s) 2 := by
  have := ((memLp_comp_add hf a).sub hf).const_mul s⁻¹
  refine this.ae_eq (Eventually.of_forall fun x ↦ ?_)
  simp [div_eq_inv_mul]

theorem integral_comp_add_mul {f φ : V → ℝ} (a : V) :
    ∫ x, f (x + a) * φ x = ∫ y, f y * φ (y + -a) := by
  have := integral_add_right_eq_self (μ := volume) (fun y ↦ f y * φ (y + -a)) a
  simpa only [add_neg_cancel_right] using this

/-- **Translation identity**: `∫ f (φ(· + h v) - φ)/h = -∫ D_{-h}^v f · φ`. -/
theorem integral_mul_slope_eq_neg {f : V → ℝ} (hf : MemLp f 2) {φ : V → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (v : V) (h : ℝ) :
    ∫ x, f x * ((φ (x + h • v) - φ x) / h) =
      -∫ x, (f (x + (-h) • v) - f x) / (-h) * φ x := by
  have hφm : MemLp φ 2 := hφ.continuous.memLp_of_hasCompactSupport hφc
  have i1 : Integrable (fun x ↦ f x * φ (x + h • v)) := hf.integrable_mul (memLp_comp_add hφm _)
  have i0 : Integrable (fun x ↦ f x * φ x) := hf.integrable_mul hφm
  have i2 : Integrable (fun x ↦ f (x + (-h) • v) * φ x) :=
    (memLp_comp_add hf _).integrable_mul hφm
  have htr : ∫ x, f (x + (-h) • v) * φ x = ∫ x, f x * φ (x + h • v) := by
    rw [integral_comp_add_mul]; simp [neg_smul]
  have e1 : (fun x ↦ f x * ((φ (x + h • v) - φ x) / h)) =
      fun x ↦ h⁻¹ * (f x * φ (x + h • v) - f x * φ x) := by
    funext x; rw [div_eq_inv_mul]; ring
  have e2 : (fun x ↦ (f (x + (-h) • v) - f x) / (-h) * φ x) =
      fun x ↦ -h⁻¹ * (f (x + (-h) • v) * φ x - f x * φ x) := by
    funext x; rw [div_eq_inv_mul, inv_neg]; ring
  rw [e1, e2, integral_const_mul, integral_const_mul, integral_sub i1 i0, integral_sub i2 i0,
    htr]
  ring

theorem IsTestFunctionOn.comp_add {U U' : Set V} {φ : V → ℝ} (hφ : IsTestFunctionOn U' φ)
    {a : V} (hU' : ∀ x ∈ U', x + a ∈ U) : IsTestFunctionOn U (fun y ↦ φ (y + -a)) := by
  refine ⟨(isTestFunctionOn_univ_comp_add hφ.1 hφ.2.1 (-a)).1,
    (isTestFunctionOn_univ_comp_add hφ.1 hφ.2.1 (-a)).2.1, ?_⟩
  have hcl : IsClosed ((fun y : V ↦ y + -a) ⁻¹' tsupport φ) :=
    (isClosed_tsupport φ).preimage (continuous_id.add continuous_const)
  refine (closure_minimal (s := support fun y ↦ φ (y + -a))
    (t := (fun y : V ↦ y + -a) ⁻¹' tsupport φ) (fun y hy ↦ subset_tsupport φ hy) hcl).trans
    fun y hy ↦ ?_
  have := hU' _ (hφ.2.2 hy)
  simpa using this

/-- Difference quotients of weak derivatives. -/
theorem HasWeakLineDerivOn.slope {U U' : Set V} {f g : V → ℝ} {e a : V}
    (h : HasWeakLineDerivOn U f e g) (hf : MemLp f 2) (hg : MemLp g 2) (hU'U : U' ⊆ U)
    (hU' : ∀ x ∈ U', x + a ∈ U) (s : ℝ) :
    HasWeakLineDerivOn U' (fun x ↦ (f (x + a) - f x) / s) e (fun x ↦ (g (x + a) - g x) / s) := by
  refine ⟨((memLp_slope hf a s).locallyIntegrable one_le_two).locallyIntegrableOn _,
    ((memLp_slope hg a s).locallyIntegrable one_le_two).locallyIntegrableOn _, fun φ hφ ↦ ?_⟩
  have hψ := hφ.comp_add hU'
  have e1 := h.2.2 _ hψ
  have e0 := h.2.2 _ (hφ.mono hU'U)
  have hd : ∀ y, fderiv ℝ (fun y ↦ φ (y + -a)) y e = fderiv ℝ φ (y + -a) e := fun y ↦ by
    rw [fderiv_comp_add_right]
  simp only [hd] at e1
  have hφm : MemLp φ 2 := hφ.continuous.memLp_of_hasCompactSupport hφ.2.1
  have hdφ := hφ.fderiv_apply e
  have hdφm : MemLp (fun x ↦ fderiv ℝ φ x e) 2 :=
    hdφ.continuous.memLp_of_hasCompactSupport hdφ.2.1
  have i1 : Integrable (fun x ↦ f (x + a) * fderiv ℝ φ x e) :=
    (memLp_comp_add hf a).integrable_mul hdφm
  have i0 : Integrable (fun x ↦ f x * fderiv ℝ φ x e) := hf.integrable_mul hdφm
  have j1 : Integrable (fun x ↦ g (x + a) * φ x) := (memLp_comp_add hg a).integrable_mul hφm
  have j0 : Integrable (fun x ↦ g x * φ x) := hg.integrable_mul hφm
  have t1 : ∫ x, f (x + a) * fderiv ℝ φ x e = ∫ y, f y * fderiv ℝ φ (y + -a) e :=
    integral_comp_add_mul a
  have t2 : ∫ x, g (x + a) * φ x = ∫ y, g y * φ (y + -a) := integral_comp_add_mul a
  have e3 : (fun x ↦ (f (x + a) - f x) / s * fderiv ℝ φ x e) =
      fun x ↦ s⁻¹ * (f (x + a) * fderiv ℝ φ x e - f x * fderiv ℝ φ x e) := by
    funext x; rw [div_eq_inv_mul]; ring
  have e4 : (fun x ↦ (g (x + a) - g x) / s * φ x) =
      fun x ↦ s⁻¹ * (g (x + a) * φ x - g x * φ x) := by
    funext x; rw [div_eq_inv_mul]; ring
  rw [e3, e4, integral_const_mul, integral_const_mul, integral_sub i1 i0, integral_sub j1 j0,
    t1, t2, e1, e0]
  ring

/-- Translating a weak equation `∫ ⟪H, ∇ψ⟫ = 0`. -/
theorem integral_inner_sub_comp_add_eq_zero {O U' : Set V} {H : V → V} (hH : MemLp H 2)
    (heq : ∀ ψ, IsTestFunctionOn O ψ → ∫ x, ⟪H x, gradient ψ x⟫ = 0) {a : V} (hU'O : U' ⊆ O)
    (hU' : ∀ x ∈ U', x + a ∈ O) {φ : V → ℝ} (hφ : IsTestFunctionOn U' φ) :
    ∫ x, ⟪H (x + a) - H x, gradient φ x⟫ = 0 := by
  have hψ := hφ.comp_add hU'
  have e1 := heq _ hψ
  have e0 := heq _ (hφ.mono hU'O)
  have hg : ∀ y, gradient (fun y ↦ φ (y + -a)) y = gradient φ (y + -a) := fun y ↦ by
    simp only [gradient]; rw [fderiv_comp_add_right]
  simp only [hg] at e1
  have hgm := memLp_gradient_of_contDiff hφ.1 hφ.2.1
  have i1 := integrable_inner_of_memLp (memLp_comp_add hH a) hgm
  have i0 := integrable_inner_of_memLp hH hgm
  have t : ∫ x, ⟪H (x + a), gradient φ x⟫ = ∫ y, ⟪H y, gradient φ (y + -a)⟫ := by
    have := integral_add_right_eq_self (μ := volume) (fun y ↦ ⟪H y, gradient φ (y + -a)⟫) a
    simpa only [add_neg_cancel_right] using this
  simp only [inner_sub_left]
  rw [integral_sub i1 i0, t, e1, e0, sub_zero]

/-- A locally `L²` function times a test function is globally `L²`. -/
theorem MemLpLoc.memLp_mul {Ω : Set V} {f χ : V → ℝ} (hf : MemLpLoc Ω 2 f)
    (hχ : IsTestFunctionOn Ω χ) : MemLp (fun x ↦ χ x * f x) 2 := by
  have hK : IsCompact (tsupport χ) := hχ.2.1
  obtain ⟨C, hC⟩ := hχ.continuous.bounded_above_of_compact_support hχ.2.1
  have h1 : MemLp (fun x ↦ χ x * f x) 2 (volume.restrict (tsupport χ)) := by
    refine ((hf _ hχ.2.2 hK).const_mul C).of_le
      (hχ.continuous.aestronglyMeasurable.mul (hf _ hχ.2.2 hK).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hC x).trans (le_abs_self C)) (norm_nonneg _)
      |>.trans_eq (by simp [Real.norm_eq_abs])
  rw [← memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet] at h1
  refine h1.ae_eq (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ tsupport χ
  · simp [indicator_of_mem hx]
  · simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]

end IntermediateCurvature.PDE
