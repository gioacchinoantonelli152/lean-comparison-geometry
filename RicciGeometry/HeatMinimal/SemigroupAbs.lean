module

public import RicciGeometry.HeatMinimal.DiagAbs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# The abstract heat semigroup `P_t = D(e^{-λ t})`

For a Hilbert basis `b` of a real Hilbert space `H` and multipliers `lam i ≥ 0`:

* `hmSG b lam hl t := hmDiag b (exp (-lam · max t 0))`. The `max t 0` makes the definition honest for
  all real `t` (it is the identity for `t ≤ 0`); all semigroup statements are for `t ≥ 0`.
* `hmSG_add`, `hmSG_zero`, `hmSG_isSymmetric`, `hmSG_norm_le_one`, `hmSG_inner_self_nonneg`,
  `hmSG_tendsto_id` (strong continuity at `0⁺`);
* `hmSG_contDiffOn`: `C^∞` in operator norm on `(0,∞)` (uniform estimate on the multipliers),
  `hmSG_iteratedDeriv`: `∂ₜʲ P_t = D((-λ)ʲ e^{-λ t})`;
* `hmSG_pow_bound`: `‖D((1+λ)ʲ e^{-λ t})‖ ≤ C (1 + t⁻ʲ)`;
* `hmSG_res_pow`: `G ^ N ∘ D((1+λ)^N e^{-λ t}) = P_t` when `G b_i = (1+λ_i)⁻¹ b_i`.
-/

@[expose] public section

noncomputable section

open Set Filter Real
open scoped RealInnerProductSpace Topology ContDiff

set_option linter.unusedSectionVars false

namespace RicciGeometry

section Scalar

/-- `a ^ k * exp (-a t) ≤ k! * t⁻¹ ^ k` for `a ≥ 0`, `t > 0`. -/
theorem hmPowExp_le (k : ℕ) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    a ^ k * exp (-a * t) ≤ k.factorial * (t⁻¹) ^ k := by
  have h1 := Real.pow_div_factorial_le_exp (a * t) (mul_nonneg ha ht.le) k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h2 : (a * t) ^ k ≤ k.factorial * exp (a * t) := by
    calc (a * t) ^ k ≤ exp (a * t) * k.factorial := (div_le_iff₀ hf).1 h1
      _ = _ := mul_comm _ _
  calc a ^ k * exp (-a * t) = (t⁻¹) ^ k * ((a * t) ^ k * exp (-(a * t))) := by
        have hu : (t⁻¹) ^ k * t ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ ht.ne', one_pow]
        rw [mul_pow, neg_mul]
        linear_combination (-(a ^ k * exp (-(a * t)))) * hu
    _ ≤ (t⁻¹) ^ k * (k.factorial * exp (a * t) * exp (-(a * t))) := by
        gcongr
    _ = k.factorial * (t⁻¹) ^ k := by
        rw [mul_assoc, ← Real.exp_add]; simp; ring

/-- A crude Taylor bound for the exponential. -/
theorem hmExp_taylor (y : ℝ) : |exp y - 1 - y| ≤ 3 * y ^ 2 * exp |y| := by
  have he : 1 ≤ exp |y| := Real.one_le_exp (abs_nonneg y)
  by_cases hy : |y| ≤ 1
  · have := Real.abs_exp_sub_one_sub_id_le hy
    nlinarith [sq_nonneg y]
  · push Not at hy
    have hy2 : 1 ≤ y ^ 2 := by nlinarith [abs_nonneg y, sq_abs y]
    have e1 : exp y ≤ exp |y| := Real.exp_le_exp.2 (le_abs_self y)
    have e2 : |y| ≤ y ^ 2 := by nlinarith [sq_abs y]
    have key : exp |y| ≤ y ^ 2 * exp |y| := by nlinarith
    calc |exp y - 1 - y| ≤ |exp y - 1| + |y| := abs_sub _ _
      _ ≤ |exp y| + 1 + |y| := by
          have := abs_sub (exp y) 1; rw [abs_one] at this; linarith
      _ ≤ 3 * y ^ 2 * exp |y| := by
          rw [abs_of_pos (Real.exp_pos y)]
          nlinarith [mul_le_mul_of_nonneg_right e2 (Real.exp_pos |y|).le]

/-- The multiplier `(-a)^j e^{-a t}`. -/
def hmMult {ι : Type*} (lam : ι → ℝ) (j : ℕ) (t : ℝ) (i : ι) : ℝ :=
  (-lam i) ^ j * exp (-lam i * t)

theorem abs_hmMult_le {ι : Type*} {lam : ι → ℝ} (hl : ∀ i, 0 ≤ lam i) (j : ℕ) {t : ℝ}
    (ht : 0 < t) (i : ι) : |hmMult lam j t i| ≤ j.factorial * (t⁻¹) ^ j := by
  have := hmPowExp_le j (hl i) ht
  rw [hmMult, abs_mul, abs_pow, abs_neg, abs_of_nonneg (hl i), abs_of_pos (Real.exp_pos _)]
  exact this

theorem hmMult_bdd {ι : Type*} {lam : ι → ℝ} (hl : ∀ i, 0 ≤ lam i) (j : ℕ) {t : ℝ}
    (ht : 0 < t) : ∃ C, ∀ i, |hmMult lam j t i| ≤ C :=
  ⟨_, abs_hmMult_le hl j ht⟩

/-- Remainder in the derivative of the multipliers. -/
theorem hmMult_remainder {a : ℝ} (ha : 0 ≤ a) (j : ℕ) {t h : ℝ} (ht : 0 < t) (hh : |h| ≤ t / 2) :
    |(-a) ^ j * exp (-a * (t + h)) - (-a) ^ j * exp (-a * t) - h * ((-a) ^ (j + 1) * exp (-a * t))|
      ≤ 3 * h ^ 2 * ((j + 2).factorial * ((t / 2)⁻¹) ^ (j + 2)) := by
  set y := -a * h with hy
  have e1 : (-a) ^ j * exp (-a * (t + h)) - (-a) ^ j * exp (-a * t)
      - h * ((-a) ^ (j + 1) * exp (-a * t)) = (-a) ^ j * exp (-a * t) * (exp y - 1 - y) := by
    rw [show -a * (t + h) = -a * t + y by rw [hy]; ring, Real.exp_add, pow_succ, hy]
    ring
  rw [e1, abs_mul, abs_mul, abs_pow, abs_neg, abs_of_nonneg ha, abs_of_pos (Real.exp_pos _)]
  have hyabs : |y| = a * |h| := by
    rw [hy, abs_mul, abs_neg, abs_of_nonneg ha]
  have hyle : |y| ≤ a * (t / 2) := by rw [hyabs]; exact mul_le_mul_of_nonneg_left hh ha
  have t1 := hmExp_taylor y
  have hexp : exp (-a * t) * exp |y| ≤ exp (-a * (t / 2)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith
  have hy2 : y ^ 2 = a ^ 2 * h ^ 2 := by rw [hy]; ring
  have t2 := hmPowExp_le (j + 2) ha (by linarith : 0 < t / 2)
  calc a ^ j * exp (-a * t) * |exp y - 1 - y|
      ≤ a ^ j * exp (-a * t) * (3 * y ^ 2 * exp |y|) := by gcongr
    _ = 3 * h ^ 2 * (a ^ (j + 2) * (exp (-a * t) * exp |y|)) := by rw [hy2]; ring
    _ ≤ 3 * h ^ 2 * (a ^ (j + 2) * exp (-a * (t / 2))) := by gcongr
    _ ≤ _ := by gcongr

theorem hmPow_le {a : ℝ} (ha : 0 ≤ a) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    (1 + a) ^ j * exp (-a * t) ≤ 2 ^ j * j.factorial * (1 + (t⁻¹) ^ j) := by
  have h1 : (1 + a) ^ j ≤ 2 ^ j * (1 + a ^ j) := by
    have h2 : 1 + a ≤ 2 * max 1 a := by
      rcases le_total 1 a with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    calc (1 + a) ^ j ≤ (2 * max 1 a) ^ j := pow_le_pow_left₀ (by positivity) h2 j
      _ = 2 ^ j * max 1 a ^ j := mul_pow _ _ _
      _ ≤ 2 ^ j * (1 + a ^ j) := by
          gcongr
          rcases le_total 1 a with h | h
          · rw [max_eq_right h]; linarith [one_pos (α := ℝ)]
          · rw [max_eq_left h, one_pow]; linarith [pow_nonneg ha j]
  have h3 : exp (-a * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith
  have h4 := hmPowExp_le j ha ht
  have hf : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero j)
  have hp : (0 : ℝ) ≤ (t⁻¹) ^ j := by positivity
  calc (1 + a) ^ j * exp (-a * t) ≤ 2 ^ j * (1 + a ^ j) * exp (-a * t) := by gcongr
    _ = 2 ^ j * (exp (-a * t) + a ^ j * exp (-a * t)) := by ring
    _ ≤ 2 ^ j * (1 + j.factorial * (t⁻¹) ^ j) := by gcongr
    _ ≤ 2 ^ j * (j.factorial * (1 + (t⁻¹) ^ j)) := by
        gcongr; nlinarith
    _ = _ := by ring

end Scalar

section Semigroup

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hl : ∀ i, 0 ≤ lam i)

include hl

theorem hmExp_bdd (t : ℝ) : ∃ C, ∀ i, |exp (-lam i * max t 0)| ≤ C :=
  ⟨1, fun i ↦ by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [hl i, le_max_right t 0]⟩

omit hl in
theorem hmDiag_congr {f g : ι → ℝ} (h : f = g) (hf : ∃ C, ∀ i, |f i| ≤ C)
    (hg : ∃ C, ∀ i, |g i| ≤ C) : hmDiag b f hf = hmDiag b g hg := by
  subst h; rfl

/-- The abstract heat semigroup `P_t = Σ e^{-λ_i t} ⟪b_i, ·⟫ b_i` (for `t ≤ 0` it is the identity,
because of `max t 0`). -/
def hmSG (t : ℝ) : H →L[ℝ] H :=
  hmDiag b (fun i ↦ exp (-lam i * max t 0)) (hmExp_bdd hl t)

/-- The `j`-th time derivative of the semigroup: `D((-λ)^j e^{-λ t})` for `t > 0`, and `0`
otherwise (a total-function convenience for the calculus on `(0,∞)`). -/
def hmSGd (j : ℕ) (t : ℝ) : H →L[ℝ] H :=
  if ht : 0 < t then hmDiag b (hmMult lam j t) (hmMult_bdd hl j ht) else 0

theorem hmSGd_pos (j : ℕ) {t : ℝ} (ht : 0 < t) :
    hmSGd b hl j t = hmDiag b (hmMult lam j t) (hmMult_bdd hl j ht) := by simp only [hmSGd, ht, ↓reduceDIte]

theorem hmSG_eq_hmSGd {t : ℝ} (ht : 0 < t) : hmSG b hl t = hmSGd b hl 0 t := by
  rw [hmSGd_pos b hl 0 ht, hmSG]
  refine hmDiag_congr b ?_ _ _
  funext i
  simp [hmMult, max_eq_left ht.le]

theorem hmSG_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    hmSG b hl (s + t) = hmSG b hl s ∘L hmSG b hl t := by
  simp only [hmSG]
  rw [← hmDiag_mul (b := b) _ _ (hmExp_bdd hl s) (hmExp_bdd hl t) (by
    refine ⟨1, fun i ↦ ?_⟩
    simp only [Pi.mul_apply]
    rw [abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)), ← Real.exp_add, Real.exp_le_one_iff]
    nlinarith [hl i, le_max_right s 0, le_max_right t 0, mul_nonneg (hl i) (le_max_right s 0),
      mul_nonneg (hl i) (le_max_right t 0)])]
  refine hmDiag_congr b ?_ _ _
  funext i
  simp only [Pi.mul_apply, ← Real.exp_add]
  rw [max_eq_left hs, max_eq_left ht, max_eq_left (add_nonneg hs ht)]
  congr 1; ring

theorem hmSG_zero : hmSG b hl 0 = ContinuousLinearMap.id ℝ H := by
  rw [hmSG, ← hmDiag_one (b := b) ⟨1, by simp⟩]
  refine hmDiag_congr b ?_ _ _
  funext i; simp

theorem hmSG_isSymmetric (t : ℝ) : ((hmSG b hl t : H →L[ℝ] H) : H →ₗ[ℝ] H).IsSymmetric :=
  hmDiag_isSymmetric _ _

theorem hmSG_norm_le_one (t : ℝ) : ‖hmSG b hl t‖ ≤ 1 :=
  hmDiag_norm_le _ zero_le_one fun i ↦ by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [hl i, le_max_right t 0]

theorem hmSG_inner_self_nonneg (t : ℝ) (x : H) : 0 ≤ ⟪hmSG b hl t x, x⟫ :=
  hmDiag_inner_self_nonneg _ (fun _ ↦ (Real.exp_pos _).le) x

/-- Strong continuity at `0⁺`. -/
theorem hmSG_tendsto_id (x : H) : Tendsto (fun t ↦ hmSG b hl t x) (𝓝[>] 0) (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrep : ∀ t i, b.repr (hmSG b hl t x - x) i = (exp (-lam i * max t 0) - 1) * b.repr x i := by
    intro t i
    simp only [map_sub, lp.coeFn_sub, Pi.sub_apply, hmSG, hmDiag_repr]
    ring
  have hsq : ∀ t, ‖hmSG b hl t x - x‖ ^ 2 =
      ∑' i, ((exp (-lam i * max t 0) - 1) * b.repr x i) ^ 2 := fun t ↦ by
    rw [← (hmBasis_hasSum_sq (b := b) (hmSG b hl t x - x)).tsum_eq]
    exact tsum_congr fun i ↦ by rw [hrep]
  have hT : Tendsto (fun t ↦ ∑' i, ((exp (-lam i * max t 0) - 1) * b.repr x i) ^ 2)
      (𝓝[>] 0) (𝓝 (∑' _ : ι, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun i ↦ b.repr x i ^ 2)
      (hmBasis_hasSum_sq x).summable (fun i ↦ ?_) (Eventually.of_forall fun t i ↦ ?_)
    · have hc : Continuous fun t : ℝ ↦ ((exp (-lam i * max t 0) - 1) * b.repr x i) ^ 2 := by
        fun_prop
      have := hc.tendsto 0
      simp only [max_self, mul_zero, Real.exp_zero, sub_self, zero_mul] at this
      rw [show ((0 : ℝ)) ^ 2 = 0 by norm_num] at this
      exact this.mono_left nhdsWithin_le_nhds
    · have h0 : 0 ≤ exp (-lam i * max t 0) := (Real.exp_pos _).le
      have h1 : exp (-lam i * max t 0) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [hl i, le_max_right t 0]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  rw [tsum_zero] at hT
  have := (hT.sqrt)
  simp only [Real.sqrt_zero] at this
  refine this.congr fun t ↦ ?_
  rw [← hsq, Real.sqrt_sq (norm_nonneg _), norm_sub_rev]

omit hl in
theorem hmDiag_comb {f₁ f₂ f₃ : ι → ℝ} (h₁ : ∃ C, ∀ i, |f₁ i| ≤ C) (h₂ : ∃ C, ∀ i, |f₂ i| ≤ C)
    (h₃ : ∃ C, ∀ i, |f₃ i| ≤ C) (c : ℝ) (hg : ∃ C, ∀ i, |f₁ i - f₂ i - c * f₃ i| ≤ C) :
    hmDiag b f₁ h₁ - hmDiag b f₂ h₂ - c • hmDiag b f₃ h₃ =
      hmDiag b (fun i ↦ f₁ i - f₂ i - c * f₃ i) hg := by
  refine hmDiag_ext (b := b) fun x i ↦ ?_
  simp only [sub_apply, smul_apply, map_sub, map_smul,
    lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hmDiag_repr]
  ring

/-- The semigroup is differentiable in operator norm on `(0,∞)`, with derivative `hmSGd (j+1)`.
The proof is a uniform estimate on the multipliers. -/
theorem hmSGd_hasDerivAt (j : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (hmSGd b hl j) (hmSGd b hl (j + 1) t) t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : ℝ ↦ h ^ 2) ?_
    (Asymptotics.isLittleO_pow_id (by norm_num))
  set K : ℝ := 3 * ((j + 2).factorial * ((t / 2)⁻¹) ^ (j + 2)) with hK
  have hK0 : 0 ≤ K := by positivity
  refine Asymptotics.IsBigO.of_bound K ?_
  have hball : ∀ᶠ h in 𝓝 (0 : ℝ), |h| < t / 2 := by
    have := Metric.ball_mem_nhds (0 : ℝ) (by linarith : 0 < t / 2)
    filter_upwards [this] with h hh
    simpa [Metric.mem_ball, dist_eq_norm] using hh
  filter_upwards [hball] with h hh
  have hpos : 0 < t + h := by have := abs_lt.1 hh; linarith
  have hg : ∃ C, ∀ i, |hmMult lam j (t + h) i - hmMult lam j t i - h * hmMult lam (j + 1) t i| ≤ C :=
    ⟨3 * h ^ 2 * ((j + 2).factorial * ((t / 2)⁻¹) ^ (j + 2)), fun i ↦ by
      simpa only [hmMult] using hmMult_remainder (hl i) j ht hh.le⟩
  have e : hmSGd b hl j (t + h) - hmSGd b hl j t - h • hmSGd b hl (j + 1) t =
      hmDiag b (fun i ↦ hmMult lam j (t + h) i - hmMult lam j t i - h * hmMult lam (j + 1) t i)
        hg := by
    rw [hmSGd_pos b hl j hpos, hmSGd_pos b hl j ht, hmSGd_pos b hl (j + 1) ht]
    exact hmDiag_comb b _ _ _ h hg
  rw [e, Real.norm_eq_abs, abs_pow, sq_abs]
  have := hmDiag_norm_le (b := b) hg (C := 3 * h ^ 2 * ((j + 2).factorial * ((t / 2)⁻¹) ^ (j + 2)))
    (by positivity) fun i ↦ by simpa only [hmMult] using hmMult_remainder (hl i) j ht hh.le
  calc _ ≤ _ := this
    _ = K * h ^ 2 := by rw [hK]; ring

theorem hmSGd_contDiffOn (k : ℕ) : ∀ j : ℕ, ContDiffOn ℝ k (hmSGd b hl j) (Ioi 0) := by
  induction k with
  | zero =>
    intro j
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun t ht ↦ (hmSGd_hasDerivAt b hl j ht).continuousAt.continuousWithinAt
  | succ k ih =>
    intro j
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun t ht ↦ (hmSGd_hasDerivAt b hl j ht).differentiableAt.differentiableWithinAt,
      fun h ↦ ?_, ?_⟩
    · exact absurd h (by simp)
    · exact (ih (j + 1)).congr fun t ht ↦ (hmSGd_hasDerivAt b hl j ht).deriv

/-- **`C^∞` in operator norm** on `(0,∞)`. -/
theorem hmSG_contDiffOn : ContDiffOn ℝ ∞ (hmSG b hl) (Ioi 0) := by
  rw [contDiffOn_infty]
  intro k
  exact (hmSGd_contDiffOn b hl k 0).congr fun t ht ↦ hmSG_eq_hmSGd b hl ht

/-- **Derivatives**: `∂ₜʲ P_t = D((-λ)ʲ e^{-λ t})` for `t > 0`. -/
theorem hmSG_iteratedDeriv (j : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDerivWithin j (hmSG b hl) (Ioi 0) t =
      hmDiag b (hmMult lam j t) (hmMult_bdd hl j ht) := by
  have key : ∀ j : ℕ, EqOn (iteratedDerivWithin j (hmSG b hl) (Ioi 0)) (hmSGd b hl j) (Ioi 0) := by
    intro j
    induction j with
    | zero =>
      intro t ht
      rw [iteratedDerivWithin_zero]
      exact hmSG_eq_hmSGd b hl ht
    | succ j ih =>
      intro t ht
      rw [iteratedDerivWithin_succ]
      calc derivWithin (iteratedDerivWithin j (hmSG b hl) (Ioi 0)) (Ioi 0) t
          = derivWithin (hmSGd b hl j) (Ioi 0) t := derivWithin_congr ih (ih ht)
        _ = hmSGd b hl (j + 1) t :=
          ((hmSGd_hasDerivAt b hl j ht).hasDerivWithinAt).derivWithin
            (isOpen_Ioi.uniqueDiffWithinAt ht)
  exact (key j ht).trans (hmSGd_pos b hl j ht)

theorem hmPow_bdd (j : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ C, ∀ i, |(1 + lam i) ^ j * exp (-lam i * t)| ≤ C :=
  ⟨2 ^ j * j.factorial * (1 + (t⁻¹) ^ j), fun i ↦ by
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg (by linarith [hl i]) _) (Real.exp_pos _).le)]
    exact hmPow_le (hl i) j ht⟩

/-- **Smoothing bound**: `‖D((1+λ)ʲ e^{-λ t})‖ ≤ C (1 + t⁻ʲ)` for `t > 0`. -/
theorem hmSG_pow_bound (j : ℕ) :
    ∃ C : ℝ, ∀ t (ht : 0 < t),
      ‖hmDiag b (fun i ↦ (1 + lam i) ^ j * exp (-lam i * t)) (hmPow_bdd hl j ht)‖ ≤
        C * (1 + (t⁻¹) ^ j) :=
  ⟨2 ^ j * j.factorial, fun t ht ↦ hmDiag_norm_le _ (by positivity) fun i ↦ by
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg (by linarith [hl i]) _) (Real.exp_pos _).le)]
    exact hmPow_le (hl i) j ht⟩

/-- **Resolvent identity**: `G ^ N ∘ D((1+λ)^N e^{-λ t}) = P_t` when `G b_i = (1+λ_i)⁻¹ b_i`. -/
theorem hmSG_res_pow (G : H →L[ℝ] H) (hG : ∀ i, G (b i) = (1 + lam i)⁻¹ • b i) (N : ℕ)
    {t : ℝ} (ht : 0 < t) :
    (G ^ N) ∘L hmDiag b (fun i ↦ (1 + lam i) ^ N * exp (-lam i * t)) (hmPow_bdd hl N ht) =
      hmSG b hl t := by
  have hb1 : ∃ C, ∀ i, |((1 + lam i)⁻¹) ^ N| ≤ C := ⟨1, fun i ↦ by
    have h0 : 0 < 1 + lam i := by linarith [hl i]
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith [hl i]))⟩
  have hpow : ∀ (n : ℕ) (i : ι), (G ^ n) (b i) = ((1 + lam i)⁻¹) ^ n • b i := by
    intro n i
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      show G ((G ^ n) (b i)) = _
      rw [ih, map_smul, hG, smul_smul, pow_succ]
  have hGN : G ^ N = hmDiag b (fun i ↦ ((1 + lam i)⁻¹) ^ N) hb1 :=
    hmDiag_eq_of_basis _ _ _ fun i ↦ hpow N i
  have hfun : (fun i ↦ ((1 + lam i)⁻¹) ^ N) * (fun i ↦ (1 + lam i) ^ N * exp (-lam i * t)) =
      fun i ↦ exp (-lam i * max t 0) := by
    funext i
    have h0 : (1 + lam i) ≠ 0 := by linarith [hl i]
    simp only [Pi.mul_apply, max_eq_left ht.le]
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ h0, one_pow, one_mul]
  rw [hGN, ← hmDiag_mul (b := b) _ _ hb1 (hmPow_bdd hl N ht) (by rw [hfun]; exact hmExp_bdd hl t),
    hmSG]
  exact hmDiag_congr b hfun _ _

end Semigroup

end RicciGeometry
