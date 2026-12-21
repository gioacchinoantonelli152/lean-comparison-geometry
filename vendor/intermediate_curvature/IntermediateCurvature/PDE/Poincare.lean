module

public import IntermediateCurvature.PDE.ChartTransfer2
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# A one-directional Poincaré inequality with a cut-off (Euclidean part)

* **`tube_poincare`**: for `f ∈ C¹(V)`, a cut-off `0 ≤ χ ≤ 1`, a unit vector `e` and an affine
  function `ℓ = ⟪·, e⟫ - c ≤ 0` with `|ℓ| ≤ L` on `tsupport χ`, if `∂_e χ ≤ 0` outside a compact
  set `O` and `∂_e χ ≤ Λ` everywhere, then
  `∫ χ f² ≤ 2 L Λ ∫_O f² + 4 L² ∫_{tsupport χ} ‖∇f‖²`.
  Proof: integrate `∂_e (ℓ f²)` against `χ` and absorb.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Function Metric
open scoped ContDiff Topology RealInnerProductSpace

namespace IntermediateCurvature.PDE

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem fderiv_apply_eq_zero_of_notMem_tsupport {χ : V → ℝ} {y : V} (hy : y ∉ tsupport χ)
    (e : V) : fderiv ℝ χ y e = 0 := by
  rw [(notMem_tsupport_iff_eventuallyEq.mp hy).fderiv_eq]; simp

/-- Elementary absorption inequality. -/
theorem neg_two_mul_le_of_abs {ℓ χ f d g L : ℝ} (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) (hℓ : |ℓ| ≤ L)
    (hdg : |d| ≤ g) :
    -(2 * ℓ * χ * f * d) ≤ χ * f ^ 2 / 2 + 2 * L ^ 2 * g ^ 2 := by
  have hL : 0 ≤ L := (abs_nonneg _).trans hℓ
  have hg : 0 ≤ g := (abs_nonneg _).trans hdg
  have h1 : |ℓ * f * d| ≤ L * (|f| * g) := by
    rw [abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul hℓ (mul_le_mul_of_nonneg_left hdg (abs_nonneg _)) (by positivity) hL
  have h2 : -(2 * ℓ * χ * f * d) ≤ 2 * χ * (L * (|f| * g)) := by
    have := neg_abs_le (ℓ * f * d)
    have e : -(2 * ℓ * χ * f * d) = 2 * χ * -(ℓ * f * d) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left ((neg_le.mpr this).trans h1) (by positivity)
  have h3 : 2 * L * (|f| * g) ≤ f ^ 2 / 2 + 2 * L ^ 2 * g ^ 2 := by
    nlinarith [sq_nonneg (|f| - 2 * L * g), sq_abs f]
  have h4 : χ * (2 * L ^ 2 * g ^ 2) ≤ 2 * L ^ 2 * g ^ 2 :=
    mul_le_of_le_one_left (by positivity) hχ1
  nlinarith [mul_le_mul_of_nonneg_left h3 hχ0]

/-- **One-directional Poincaré inequality with a cut-off.** -/
theorem tube_poincare {f χ : V → ℝ} (hf : ContDiff ℝ 1 f) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχ01 : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1) {e : V} (he : ‖e‖ = 1)
    {c L Λ : ℝ} (hL : ∀ y ∈ tsupport χ, ⟪y, e⟫ ≤ c ∧ c - ⟪y, e⟫ ≤ L) (hL0 : 0 ≤ L)
    (hΛ0 : 0 ≤ Λ) {O : Set V} (hO : IsCompact O) (hneg : ∀ y ∉ O, fderiv ℝ χ y e ≤ 0)
    (hΛ : ∀ y, fderiv ℝ χ y e ≤ Λ) :
    ∫ y, χ y * f y ^ 2 ≤
      2 * L * Λ * (∫ y in O, f y ^ 2) + 4 * L ^ 2 * ∫ y in tsupport χ, ‖gradient f y‖ ^ 2 := by
  set ℓ : V → ℝ := fun y ↦ innerSL ℝ e y - c with hℓdef
  have hℓv : ∀ y, ℓ y = ⟪y, e⟫ - c := fun y ↦ by
    show innerSL ℝ e y - c = ⟪y, e⟫ - c
    rw [innerSL_apply_apply, real_inner_comm]
  have hK : IsCompact (tsupport χ) := hχc
  have hfd : ∀ y, HasFDerivAt f (fderiv ℝ f y) y := fun y ↦
    (hf.differentiable one_ne_zero y).hasFDerivAt
  have hℓd : ∀ y, HasFDerivAt ℓ (innerSL ℝ e) y := fun y ↦
    (innerSL ℝ e).hasFDerivAt.sub_const c
  have hFd : ∀ y, HasFDerivAt (fun y ↦ ℓ y * (f y * f y))
      (ℓ y • (f y • fderiv ℝ f y + f y • fderiv ℝ f y) + (f y * f y) • innerSL ℝ e) y :=
    fun y ↦ (hℓd y).mul ((hfd y).mul (hfd y))
  have hFc : ContDiff ℝ 1 (fun y ↦ ℓ y * (f y * f y)) :=
    ((innerSL ℝ e).contDiff.sub contDiff_const).mul (hf.mul hf)
  -- integration by parts
  have hibp := (hasWeakLineDerivOn_of_contDiff hFc univ e).2.2 χ
    (isTestFunctionOn_univ hχ hχc)
  have hee : innerSL ℝ e e = 1 := by
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, he, one_pow]
  have hder : ∀ y, fderiv ℝ (fun y ↦ ℓ y * (f y * f y)) y e =
      2 * ℓ y * f y * fderiv ℝ f y e + f y ^ 2 := fun y ↦ by
    rw [(hFd y).fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hee]
    ring
  simp_rw [hder] at hibp
  -- continuity and integrability
  have hfc : Continuous f := hf.continuous
  have hdf : Continuous fun y ↦ fderiv ℝ f y e :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdχ : Continuous fun y ↦ fderiv ℝ χ y e :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hℓc : Continuous ℓ := (innerSL ℝ e).continuous.sub continuous_const
  have hint : ∀ {g : V → ℝ}, Continuous g → (∀ y ∉ tsupport χ, g y = 0) → Integrable g :=
    fun hg hs ↦ hg.integrable_of_hasCompactSupport (HasCompactSupport.intro hK hs)
  have hχ0 : ∀ y ∉ tsupport χ, χ y = 0 := fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  have hdχ0 : ∀ y ∉ tsupport χ, fderiv ℝ χ y e = 0 :=
    fun y hy ↦ fderiv_apply_eq_zero_of_notMem_tsupport hy e
  have iA : Integrable fun y ↦ χ y * f y ^ 2 :=
    hint (hχ.continuous.mul (hfc.pow 2)) fun y hy ↦ by simp [hχ0 y hy]
  have iB : Integrable fun y ↦ ℓ y * (f y * f y) * fderiv ℝ χ y e :=
    hint ((hℓc.mul (hfc.mul hfc)).mul hdχ) fun y hy ↦ by simp [hdχ0 y hy]
  have iC : Integrable fun y ↦ 2 * ℓ y * χ y * f y * fderiv ℝ f y e :=
    hint ((((continuous_const.mul hℓc).mul hχ.continuous).mul hfc).mul hdf)
      fun y hy ↦ by simp [hχ0 y hy]
  have iD : Integrable fun y ↦ (2 * ℓ y * f y * fderiv ℝ f y e + f y ^ 2) * χ y :=
    hint ((((continuous_const.mul hℓc).mul hfc).mul hdf).add (hfc.pow 2) |>.mul hχ.continuous)
      fun y hy ↦ by simp [hχ0 y hy]
  -- the identity `∫ χ f² = -∫ ℓ f² ∂χ - ∫ 2 ℓ χ f ∂f`
  have hid : ∫ y, χ y * f y ^ 2 =
      -(∫ y, ℓ y * (f y * f y) * fderiv ℝ χ y e) - ∫ y, 2 * ℓ y * χ y * f y * fderiv ℝ f y e := by
    rw [hibp]
    have e1 : ∫ y, (2 * ℓ y * f y * fderiv ℝ f y e + f y ^ 2) * χ y =
        (∫ y, 2 * ℓ y * χ y * f y * fderiv ℝ f y e) + ∫ y, χ y * f y ^ 2 := by
      refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y ↦ ?_)) (integral_add iC iA)
      simp only
      ring
    rw [e1]; ring
  -- pointwise bounds
  have hO' : MeasurableSet O := hO.measurableSet
  have hgc : Continuous fun y ↦ ‖gradient f y‖ ^ 2 :=
    (continuousOn_univ.mp (continuousOn_gradient isOpen_univ hf.contDiffOn)).norm.pow 2
  have b1 : ∫ y, -(ℓ y * (f y * f y) * fderiv ℝ χ y e) ≤
      ∫ y, L * Λ * O.indicator (fun y ↦ f y ^ 2) y := by
    refine integral_mono iB.neg ((((hfc.pow 2).continuousOn.integrableOn_compact hO).integrable_indicator
      hO').const_mul _) fun y ↦ ?_
    by_cases hy : y ∈ tsupport χ
    · obtain ⟨h1, h2⟩ := hL y hy
      have hℓy : 0 ≤ -ℓ y := by rw [hℓv]; linarith
      have hℓL : -ℓ y ≤ L := by rw [hℓv]; linarith
      by_cases hyO : y ∈ O
      · rw [indicator_of_mem hyO]
        have : -(ℓ y * (f y * f y) * fderiv ℝ χ y e) = (-ℓ y) * f y ^ 2 * fderiv ℝ χ y e := by
          ring
        rw [this]
        calc (-ℓ y) * f y ^ 2 * fderiv ℝ χ y e ≤ (-ℓ y) * f y ^ 2 * Λ :=
              mul_le_mul_of_nonneg_left (hΛ y) (by positivity)
          _ ≤ L * f y ^ 2 * Λ := by gcongr
          _ = L * Λ * f y ^ 2 := by ring
      · rw [indicator_of_notMem hyO, mul_zero]
        have : -(ℓ y * (f y * f y) * fderiv ℝ χ y e) = ((-ℓ y) * f y ^ 2) * fderiv ℝ χ y e := by
          ring
        rw [this]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hneg y hyO)
    · rw [hdχ0 y hy]
      simp only [mul_zero, neg_zero]
      exact mul_nonneg (mul_nonneg hL0 hΛ0) (indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
  have b2 : ∫ y, -(2 * ℓ y * χ y * f y * fderiv ℝ f y e) ≤
      ∫ y, (χ y * f y ^ 2 / 2 +
        2 * L ^ 2 * (tsupport χ).indicator (fun y ↦ ‖gradient f y‖ ^ 2) y) := by
    refine integral_mono iC.neg ((iA.div_const 2).add
      (((hgc.continuousOn.integrableOn_compact hK).integrable_indicator hK.measurableSet).const_mul _))
      fun y ↦ ?_
    by_cases hy : y ∈ tsupport χ
    · obtain ⟨h1, h2⟩ := hL y hy
      rw [indicator_of_mem hy]
      have hd : |fderiv ℝ f y e| ≤ ‖gradient f y‖ := by
        rw [← inner_gradient_apply']
        calc |⟪gradient f y, e⟫| ≤ ‖gradient f y‖ * ‖e‖ := abs_real_inner_le_norm _ _
          _ = ‖gradient f y‖ := by rw [he, mul_one]
      have hℓ : |ℓ y| ≤ L := by
        rw [hℓv, abs_le]; constructor <;> linarith
      exact neg_two_mul_le_of_abs (hχ01 y).1 (hχ01 y).2 hℓ hd
    · rw [hχ0 y hy]
      simp only [mul_zero, zero_mul, neg_zero, zero_div, zero_add]
      exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
  simp only [integral_neg] at b1 b2
  rw [integral_const_mul, integral_indicator hO'] at b1
  rw [integral_add (iA.div_const 2) (((hgc.continuousOn.integrableOn_compact hK).integrable_indicator
    hK.measurableSet).const_mul _), integral_div, integral_const_mul,
    integral_indicator hK.measurableSet] at b2
  have b1' : -(∫ y, ℓ y * (f y * f y) * fderiv ℝ χ y e) ≤ L * Λ * ∫ y in O, f y ^ 2 := b1
  have b2' : -(∫ y, 2 * ℓ y * χ y * f y * fderiv ℝ f y e) ≤
      (∫ y, χ y * f y ^ 2) / 2 + 2 * L ^ 2 * ∫ y in tsupport χ, ‖gradient f y‖ ^ 2 := b2
  linarith
