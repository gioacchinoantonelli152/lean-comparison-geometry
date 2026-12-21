module

public import RicciGeometry.HeatConstruct.KernelSmoothBump
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Abstract smoothness of heat-type series

Families `f i : X → ℝ` of smooth functions whose `m`-th derivatives are bounded by
`C_m (1+λ_i)^{m+q} w_i` (`heatKSmPB`) are stable under products and precomposition with linear
maps of norm `≤ 1`; the time factor `c(s) exp(-λ_i s)` with a bump `c` supported away from `0`
satisfies such a bound; and a series of such functions with summable weights is `C^∞`.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace RicciGeometry

variable {ι : Type*} {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Polynomial-times-weight bounds for the derivatives of a family of smooth functions. -/
def heatKSmPB (lam : ι → ℝ) (q : ℕ) (w : ι → ℝ) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (f : ι → X → ℝ) : Prop :=
  (∀ i, ContDiff ℝ ∞ (f i)) ∧ ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ i x, ‖iteratedFDeriv ℝ m (f i) x‖ ≤ C * ((1 + lam i) ^ (m + q) * w i)

theorem heatKSmPB_mul {lam : ι → ℝ} (hl : ∀ i, 0 ≤ lam i) {q₁ q₂ : ℕ} {w₁ w₂ : ι → ℝ}
    (hw₁ : ∀ i, 0 ≤ w₁ i) {f g : ι → X → ℝ}
    (hf : heatKSmPB lam q₁ w₁ f) (hg : heatKSmPB lam q₂ w₂ g) :
    heatKSmPB lam (q₁ + q₂) (fun i => w₁ i * w₂ i) (fun i x => f i x * g i x) := by
  refine ⟨fun i => (hf.1 i).mul (hg.1 i), fun m => ?_⟩
  have hb1 : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i x,
      ‖iteratedFDeriv ℝ j (f i) x‖ ≤ C * ((1 + lam i) ^ (j + q₁) * w₁ i) := hf.2
  have hb2 : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i x,
      ‖iteratedFDeriv ℝ j (g i) x‖ ≤ C * ((1 + lam i) ^ (j + q₂) * w₂ i) := hg.2
  choose C1 hC1 hB1 using hb1
  choose C2 hC2 hB2 using hb2
  refine ⟨∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (C1 j * C2 (m - j)),
    Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hC1 j) (hC2 _)),
    fun i x => ?_⟩
  have hN : (m : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  refine (norm_iteratedFDeriv_mul_le (hf.1 i) (hg.1 i) x hN).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have h1 := hB1 j i x
  have h2 := hB2 (m - j) i x
  have hp : (1 + lam i) ^ (j + q₁) * (1 + lam i) ^ (m - j + q₂) = (1 + lam i) ^ (m + (q₁ + q₂)) := by
    rw [← pow_add]; congr 1; omega
  have e : (m.choose j : ℝ) * (C1 j * C2 (m - j)) *
      ((1 + lam i) ^ (m + (q₁ + q₂)) * (w₁ i * w₂ i)) =
      (m.choose j : ℝ) * (C1 j * ((1 + lam i) ^ (j + q₁) * w₁ i)) *
        (C2 (m - j) * ((1 + lam i) ^ (m - j + q₂) * w₂ i)) := by
    rw [← hp]; ring
  rw [e]
  have hnn : 0 ≤ (m.choose j : ℝ) * (C1 j * ((1 + lam i) ^ (j + q₁) * w₁ i)) := by
    have := hl i
    have := hw₁ i
    have := hC1 j
    positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _) hnn

theorem heatKSmPB_comp {lam : ι → ℝ} {q : ℕ} {w : ι → ℝ} {f : ι → Y → ℝ}
    (hf : heatKSmPB lam q w f) (L : X →L[ℝ] Y) (hL : ‖L‖ ≤ 1) :
    heatKSmPB lam q w (fun i x => f i (L x)) := by
  refine ⟨fun i => (hf.1 i).comp L.contDiff, fun m => ?_⟩
  obtain ⟨C, hC, hB⟩ := hf.2 m
  refine ⟨C, hC, fun i x => ?_⟩
  have hN : (m : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have e : iteratedFDeriv ℝ m (fun x => f i (L x)) x =
      (iteratedFDeriv ℝ m (f i) (L x)).compContinuousLinearMap fun _ => L :=
    L.iteratedFDeriv_comp_right (hf.1 i) x hN
  rw [e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : ∏ _j : Fin m, ‖L‖ ≤ 1 := by
    rw [Finset.prod_const]
    exact pow_le_one₀ (norm_nonneg _) hL
  calc ‖iteratedFDeriv ℝ m (f i) (L x)‖ * ∏ _j : Fin m, ‖L‖
      ≤ ‖iteratedFDeriv ℝ m (f i) (L x)‖ * 1 := by gcongr
    _ ≤ _ := by rw [mul_one]; exact hB i (L x)

/-- A family of constants (functions constant in the variable). -/
theorem heatKSmPB_const {lam : ι → ℝ} (hl : ∀ i, 0 ≤ lam i) (b : ι → ℝ) :
    heatKSmPB lam 0 (fun i => |b i|) (fun i (_ : X) => b i) := by
  refine ⟨fun i => contDiff_const, fun m => ⟨1, zero_le_one, fun i x => ?_⟩⟩
  have hp : 1 ≤ (1 + lam i) ^ (m + 0) := one_le_pow₀ (by linarith [hl i])
  cases m with
  | zero =>
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, one_mul]
    nlinarith [abs_nonneg (b i)]
  | succ m =>
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
    have := hl i
    simp only [Pi.zero_apply, norm_zero]
    positivity

/-- The time factor: a bump supported in `(0, ∞)` times `exp(-λ_i s)`. -/
theorem heatKSmPB_time {lam : ι → ℝ} (hl : ∀ i, 0 ≤ lam i) {t₀ : ℝ} (c : ContDiffBump t₀)
    (hc : c.rOut < t₀) :
    heatKSmPB lam 0 (fun i => Real.exp (-lam i * (t₀ - c.rOut)))
      (fun i s => c s * Real.exp (-lam i * s)) := by
  have hρ : c.rOut < t₀ := hc
  have hfc : ∀ i, ContDiffOn ℝ ∞ (fun s : ℝ => Real.exp (-lam i * s)) (ball t₀ t₀) :=
    fun i => (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn
  refine ⟨fun i => heatKSm_bump_mul_contDiff c hρ (hfc i), fun m => ?_⟩
  obtain ⟨K, hK, hKb⟩ := heatKSm_bump_mul_bound c hρ m
  refine ⟨K, hK, fun i x => ?_⟩
  have hB0 : 0 ≤ (1 + lam i) ^ m * Real.exp (-lam i * (t₀ - c.rOut)) := by
    have := hl i
    positivity
  have key := hKb (hfc i) _ hB0 (fun k hk y hy => ?_) x
  · simpa using key
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp_const_mul]
    have hy' : t₀ - c.rOut ≤ y := by
      have := (abs_le.1 (mem_closedBall.1 hy)).1
      linarith
    have hli := hl i
    rw [norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg hli, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 : Real.exp (-lam i * y) ≤ Real.exp (-lam i * (t₀ - c.rOut)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h2 : lam i ^ k ≤ (1 + lam i) ^ m :=
      (pow_le_pow_left₀ hli (by linarith) k).trans (pow_le_pow_right₀ (by linarith) hk)
    exact mul_le_mul h2 h1 (Real.exp_pos _).le (by positivity)

/-- A series of such functions with summable weights is `C^∞`. -/
theorem heatKSmPB_contDiff_tsum {lam : ι → ℝ} {q : ℕ} {w : ι → ℝ} {G : ι → X → ℝ}
    (hG : heatKSmPB lam q w G) (hS : ∀ p : ℕ, Summable (fun i => (1 + lam i) ^ p * w i)) :
    ContDiff ℝ ∞ (fun x => ∑' i, G i x) := by
  choose C hC hB using hG.2
  exact contDiff_tsum hG.1 (v := fun k i => C k * ((1 + lam i) ^ (k + q) * w i))
    (fun k _ => (hS (k + q)).mul_left _) (fun k i x _ => hB k i x)

end RicciGeometry
