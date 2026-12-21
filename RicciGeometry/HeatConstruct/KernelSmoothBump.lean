module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Cutting off a locally smooth function with a bump

If `f` is `C^∞` on a ball and `c` is a bump function supported in a smaller ball, then `c * f` is
globally `C^∞`, and its `m`-th derivative is bounded by a constant (depending only on `c` and `m`)
times a bound for the derivatives of order `≤ m` of `f` on the support of `c`.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace RicciGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [HasContDiffBump E]

/-- The derivatives of a bump function are globally bounded. -/
theorem heatKSm_bump_bound {y₀ : E} (c : ContDiffBump y₀) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖iteratedFDeriv ℝ m c x‖ ≤ B := by
  have h1 : Continuous (iteratedFDeriv ℝ m c) :=
    c.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨B, hB⟩ := (c.hasCompactSupport.iteratedFDeriv m).exists_bound_of_continuous h1
  exact ⟨max B 0, le_max_right _ _, fun x => (hB x).trans (le_max_left _ _)⟩

/-- A bump times a function smooth on a larger ball is globally smooth. -/
theorem heatKSm_bump_mul_contDiff {y₀ : E} (c : ContDiffBump y₀) {f : E → ℝ} {ρ : ℝ}
    (hρ : c.rOut < ρ) (hf : ContDiffOn ℝ ∞ f (ball y₀ ρ)) :
    ContDiff ℝ ∞ (fun y => c y * f y) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ closedBall y₀ c.rOut
  · have hxb : x ∈ ball y₀ ρ := closedBall_subset_ball hρ hx
    exact c.contDiff.contDiffAt.mul (hf.contDiffAt (isOpen_ball.mem_nhds hxb))
  · have ho : IsOpen (tsupport c)ᶜ := (isClosed_tsupport _).isOpen_compl
    have hxt : x ∈ (tsupport c)ᶜ := by rwa [mem_compl_iff, c.tsupport_eq]
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds hxt] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]

/-- The `m`-th derivative of a bump times `f` is bounded by `K * B`, where `B` bounds the
derivatives of order `≤ m` of `f` on the closed support ball of the bump. -/
theorem heatKSm_bump_mul_bound {y₀ : E} (c : ContDiffBump y₀) {ρ : ℝ}
    (hρ : c.rOut < ρ) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {f : E → ℝ}, ContDiffOn ℝ ∞ f (ball y₀ ρ) → ∀ B : ℝ, 0 ≤ B →
      (∀ k ≤ m, ∀ y ∈ closedBall y₀ c.rOut, ‖iteratedFDeriv ℝ k f y‖ ≤ B) →
      ∀ x, ‖iteratedFDeriv ℝ m (fun y => c y * f y) x‖ ≤ K * B := by
  have hb : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖iteratedFDeriv ℝ j c x‖ ≤ B :=
    fun j => heatKSm_bump_bound c j
  choose Bc hBc0 hBc using hb
  refine ⟨∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * Bc i,
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hBc0 i),
    fun {f} hf B hB0 hB x => ?_⟩
  by_cases hx : x ∈ closedBall y₀ c.rOut
  · have hxb : x ∈ ball y₀ ρ := closedBall_subset_ball hρ hx
    have hm : (m : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    have h1 := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (f := fun y => c y)
      (g := f) c.contDiff.contDiffOn hf isOpen_ball.uniqueDiffOn hxb hm
    rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball hxb] at h1
    refine h1.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball hxb,
      iteratedFDerivWithin_of_isOpen _ isOpen_ball hxb]
    have e1 := hBc i x
    have e2 := hB (m - i) (Nat.sub_le _ _) x hx
    calc (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i c x‖ * ‖iteratedFDeriv ℝ (m - i) f x‖
        ≤ (m.choose i : ℝ) * Bc i * B := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left e1 (Nat.cast_nonneg _)) e2
            (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hBc0 i))
      _ = _ := by ring
  · have h0 : iteratedFDeriv ℝ m (fun y => c y * f y) x = 0 := by
      by_contra hne
      have h1 := support_iteratedFDeriv_subset (𝕜 := ℝ) (f := fun y => c y * f y) m hne
      have h2 : x ∈ tsupport c := tsupport_mul_subset_left h1
      rw [c.tsupport_eq] at h2
      exact hx h2
    rw [h0, norm_zero]
    exact mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hBc0 i)) hB0

end RicciGeometry
