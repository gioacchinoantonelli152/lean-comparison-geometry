module

public import RicciGeometry.HodgeAnalysis.PrimitiveL2

/-!
# Sobolev primitives along a direction: weak derivatives

For `h ∈ L²` with bounded support, `primLine e h` has weak line derivative `h` in the direction `e`
(`hasWeakLineDerivOn_primLine`), and if `h` has weak line derivative `g` (also `L²`, bounded
support) in a direction `v`, then `primLine e h` has weak line derivative `primLine e g` in the
direction `v` (`hasWeakLineDerivOn_primLine_of_deriv`).  Both are global (`Ω = univ`):
the primitive at `x` depends on `h` on the half line through `x`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Function Metric
open scoped Topology ContDiff RealInnerProductSpace ENNReal

namespace RicciGeometry

open IntermediateCurvature.PDE

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem exists_radius_tsupport {φ : V → ℝ} (hφ : HasCompactSupport φ) :
    ∃ R1 : ℝ, 0 ≤ R1 ∧ ∀ x : V, R1 < ‖x‖ → x ∉ tsupport φ := by
  obtain ⟨r, hr⟩ := hφ.isCompact.isBounded.subset_closedBall (0 : V)
  refine ⟨max r 0, le_max_right _ _, fun x hx hxs ↦ ?_⟩
  have := hr hxs
  simp only [mem_closedBall, dist_zero_right] at this
  linarith [le_max_left r 0]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem fderiv_apply_eq_zero_of_notMem {φ : V → ℝ} {x : V} (hx : x ∉ tsupport φ) (v : V) :
    fderiv ℝ φ x v = 0 := by
  have : x ∉ tsupport (fun y ↦ fderiv ℝ φ y v) := fun h ↦ hx ((tsupport_fderiv_apply_subset ℝ v) h)
  exact image_eq_zero_of_notMem_tsupport (f := fun y ↦ fderiv ℝ φ y v) this

/-- `L²_loc` and `L¹_loc` of the primitive, packaged. -/
theorem locallyIntegrableOn_primLine {e : V} (he : ‖e‖ = 1) {h : V → ℝ} {R : ℝ}
    (hh : MemLp h 2 volume) (hR : ∀ x, R < ‖x‖ → h x = 0) (Ω : Set V) :
    LocallyIntegrableOn (primLine e h) Ω :=
  (((memLpLoc_primLine he hh hR).mono_exponent one_le_two).locallyIntegrableOn
    isOpen_univ).mono_set (subset_univ _)

/-- **(b)** `∂_e (primLine e h) = h` weakly. -/
theorem hasWeakLineDerivOn_primLine {e : V} (he : ‖e‖ = 1) {h : V → ℝ} {R : ℝ}
    (hh : MemLp h 2 volume) (hR : ∀ x, R < ‖x‖ → h x = 0) (Ω : Set V) :
    HasWeakLineDerivOn Ω (primLine e h) e h := by
  have hint : Integrable h := integrable_of_memLp_two_support hh hR
  refine ⟨locallyIntegrableOn_primLine he hh hR Ω,
    hint.locallyIntegrable.locallyIntegrableOn _, fun φ hφ ↦ ?_⟩
  obtain ⟨R1, hR1, hφR⟩ := exists_radius_tsupport hφ.hasCompactSupport
  have hR0 : ∀ x, max R 0 < ‖x‖ → h x = 0 :=
    fun x hx ↦ hR x (lt_of_le_of_lt (le_max_left _ _) hx)
  set T := max R 0 + R1 + 1 with hT
  have hψ : Continuous fun x ↦ fderiv ℝ φ x e :=
    ((contDiff_infty_iff_fderiv.1 hφ.contDiff).2.continuous).clm_apply continuous_const
  have hψR : ∀ x, R1 < ‖x‖ → fderiv ℝ φ x e = 0 :=
    fun x hx ↦ fderiv_apply_eq_zero_of_notMem (hφR x hx) e
  have hφ0 : ∀ x, R1 < ‖x‖ → φ x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport (hφR x hx)
  have hT0 : 0 ≤ T := by linarith [le_max_right R 0]
  rw [integral_primLine_mul he hint hR0 hψ hψR (by linarith) hT0, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  beta_reduce
  by_cases hy : max R 0 < ‖y‖
  · simp [hR0 y hy]
  · rw [show coprimInt e T (fun x ↦ fderiv ℝ φ x e) y = - φ y from by
      rw [← fderiv_coprimInt_apply hφ.contDiff e T y e]
      exact fderiv_coprimInt_dir hφ.contDiff he hR1 hφ0 (by linarith) (not_lt.1 hy)]
    ring

/-- A bump function equal to `1` on the closed ball of radius `ρ + 1`. -/
theorem exists_bump_one (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ χ : V → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ ∀ x, ‖x‖ < ρ + 1 → χ x = 1 := by
  let b : ContDiffBump (0 : V) := ⟨ρ + 1, ρ + 2, by linarith, by linarith⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun x hx ↦ ?_⟩
  exact b.one_of_mem_closedBall (by simpa using hx.le)

/-- **(c)** If `∂_v h = g` weakly, then `∂_v (primLine e h) = primLine e g` weakly. -/
theorem hasWeakLineDerivOn_primLine_of_deriv {e v : V} (he : ‖e‖ = 1) {h g : V → ℝ} {R : ℝ}
    (hh : MemLp h 2 volume) (hg : MemLp g 2 volume) (hR : ∀ x, R < ‖x‖ → h x = 0)
    (hgR : ∀ x, R < ‖x‖ → g x = 0) (hd : HasWeakLineDerivOn univ h v g) (Ω : Set V) :
    HasWeakLineDerivOn Ω (primLine e h) v (primLine e g) := by
  have hint : Integrable h := integrable_of_memLp_two_support hh hR
  have hintg : Integrable g := integrable_of_memLp_two_support hg hgR
  refine ⟨locallyIntegrableOn_primLine he hh hR Ω, locallyIntegrableOn_primLine he hg hgR Ω,
    fun φ hφ ↦ ?_⟩
  obtain ⟨R1, hR1, hφR⟩ := exists_radius_tsupport hφ.hasCompactSupport
  set R0 := max R 0 with hR0def
  have hR0 : ∀ x, R0 < ‖x‖ → h x = 0 := fun x hx ↦ hR x (lt_of_le_of_lt (le_max_left _ _) hx)
  have hgR0 : ∀ x, R0 < ‖x‖ → g x = 0 := fun x hx ↦ hgR x (lt_of_le_of_lt (le_max_left _ _) hx)
  have hR0nn : 0 ≤ R0 := le_max_right _ _
  set T := R0 + R1 + 1 with hT
  have hT0 : 0 ≤ T := by linarith
  have hφ0 : ∀ x, R1 < ‖x‖ → φ x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport (hφR x hx)
  have hψ : Continuous fun x ↦ fderiv ℝ φ x v :=
    ((contDiff_infty_iff_fderiv.1 hφ.contDiff).2.continuous).clm_apply continuous_const
  have hψR : ∀ x, R1 < ‖x‖ → fderiv ℝ φ x v = 0 :=
    fun x hx ↦ fderiv_apply_eq_zero_of_notMem (hφR x hx) v
  set Φ := coprimInt e T φ with hΦ
  have hΦs : ContDiff ℝ ∞ Φ := contDiff_coprimInt hφ.contDiff e T
  obtain ⟨χ, hχs, hχc, hχ1⟩ := exists_bump_one (V := V) R0 hR0nn
  have hφu : IsTestFunctionOn univ φ := hφ.mono (subset_univ _)
  have hχt : IsTestFunctionOn univ χ := ⟨hχs, hχc, subset_univ _⟩
  have hψ2 : IsTestFunctionOn univ (fun x ↦ χ x * Φ x) := hχt.mul_right hΦs
  have e1 := hd.integral_eq hψ2
  have dual1 := integral_primLine_mul he hint hR0 hψ hψR (by linarith) hT0
  have dual2 := integral_primLine_mul he hintg hgR0 hφu.continuous hφ0 (by linarith) hT0
  rw [dual1, dual2]
  have A : ∫ y, h y * coprimInt e T (fun x ↦ fderiv ℝ φ x v) y =
      ∫ y, h y * fderiv ℝ (fun x ↦ χ x * Φ x) y v := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    beta_reduce
    by_cases hy : R0 < ‖y‖
    · simp [hR0 y hy]
    · have hy' : ‖y‖ < R0 + 1 := by linarith [not_lt.1 hy]
      have hev : χ =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds
          (show y ∈ {x : V | ‖x‖ < R0 + 1} from hy')) fun z hz ↦ hχ1 z hz
      have hdχ : fderiv ℝ χ y = 0 := by rw [hev.fderiv_eq]; simp
      have hprod : fderiv ℝ (fun x ↦ χ x * Φ x) y v =
          fderiv ℝ χ y v * Φ y + χ y * fderiv ℝ Φ y v := by
        rw [fderiv_fun_mul (hχs.differentiable (by simp) y) (hΦs.differentiable (by simp) y)]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
        ring
      rw [hprod, hdχ, hχ1 y hy', ← fderiv_coprimInt_apply hφ.contDiff e T y v]
      simp [hΦ]
  have B : ∫ y, g y * (χ y * Φ y) = ∫ y, g y * Φ y := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    beta_reduce
    by_cases hy : R0 < ‖y‖
    · simp [hgR0 y hy]
    · rw [hχ1 y (by linarith [not_lt.1 hy])]; ring
  rw [A, e1, B]

end RicciGeometry
