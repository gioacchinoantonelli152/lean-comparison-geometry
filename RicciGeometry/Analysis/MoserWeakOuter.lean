module

public import RicciGeometry.Analysis.WeakSobolevTrunc
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Outer functions for the weak Moser step

For `0 < ε` and `p ≥ 1` the smooth outer functions `Φ` (power `t ↦ t^p` truncated to *linear growth*)
and `H` (the matching test function, `H ≈ t^{2p-1}`), used with `v = u + ε ≥ ε`:

* `Φ' = p g`, `H' = (2p-1) g²` with a common smooth bounded `g ≥ 0`;
* `Φ = t^p` on `[ε, N]`, `0 ≤ Φ ≤ t^p` on `[ε, ∞)`, `H ≥ 0` everywhere, `H ≤ t^{2p-1}` on `[ε, ∞)`;
* `H ≤ ((2p-1)/p) g Φ` on `[ε, ∞)` (what the pointwise Caccioppoli algebra needs).

Unlike `exists_smooth_rpow_trunc` the tails are linear, not constant: the cross term
`2ηH(u)⟪V, ∇η⟫` of the weak Caccioppoli inequality is then absorbed by `H' > 0` also on `{u > N}`.
-/

@[expose] public section

noncomputable section

open Set intervalIntegral
open scoped ContDiff NNReal

namespace RicciGeometry

/-- Left cutoff of width `ε / (2p)` below `ε` (`= 1` on `[ε, ∞)`, `= 0` below `ε(1 - 1/(2p))`). -/
def mwLeft (ε p t : ℝ) : ℝ := Real.smoothTransition (2 * p * t / ε - (2 * p - 1))

/-- The common derivative profile `g = ρ^{p-1} · mwLeft`. -/
def mwG (ε N p t : ℝ) : ℝ := truncClamp ε N t ^ (p - 1) * mwLeft ε p t

/-- `Φ(t) = ε^p + ∫_ε^t p g`. -/
def mwPhi (ε N p t : ℝ) : ℝ := ε ^ p + ∫ s in ε..t, p * mwG ε N p s

/-- `H(t) = ε^{2p-1} + ∫_ε^t (2p-1) g²`. -/
def mwH (ε N p t : ℝ) : ℝ := ε ^ (2 * p - 1) + ∫ s in ε..t, (2 * p - 1) * mwG ε N p s ^ 2

variable {ε N p : ℝ}

theorem mwLeft_nonneg (ε p t : ℝ) : 0 ≤ mwLeft ε p t := Real.smoothTransition.nonneg _

theorem mwLeft_le_one (ε p t : ℝ) : mwLeft ε p t ≤ 1 := Real.smoothTransition.le_one _

theorem mwLeft_eq_one (hε : 0 < ε) (hp : 1 ≤ p) {t : ℝ} (ht : ε ≤ t) : mwLeft ε p t = 1 := by
  unfold mwLeft
  refine Real.smoothTransition.one_of_one_le ?_
  have : 2 * p * ε / ε = 2 * p := by field_simp
  have h2 : 2 * p * ε / ε ≤ 2 * p * t / ε := by gcongr
  linarith

theorem mwLeft_eq_zero (hε : 0 < ε) {t : ℝ} (ht : t ≤ ε - ε / (2 * p)) (hp : 1 ≤ p) :
    mwLeft ε p t = 0 := by
  unfold mwLeft
  refine Real.smoothTransition.zero_of_nonpos ?_
  have hp0 : 0 < p := by linarith
  have : 2 * p * t / ε ≤ 2 * p - 1 := by
    rw [div_le_iff₀ hε]
    have : 2 * p * (ε - ε / (2 * p)) = (2 * p - 1) * ε := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left ht (by linarith : (0 : ℝ) ≤ 2 * p)]
  linarith

theorem contDiff_mwLeft (ε p : ℝ) : ContDiff ℝ ∞ (mwLeft ε p) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem truncClamp_pos (hε : 0 < ε) (t : ℝ) : 0 < truncClamp ε N t :=
  (half_pos hε).trans_le (le_truncClamp hε t)

theorem contDiff_mwG (hε : 0 < ε) (N p : ℝ) : ContDiff ℝ ∞ (mwG ε N p) :=
  ((contDiff_truncClamp ε N).rpow_const_of_ne fun t ↦ (truncClamp_pos hε t).ne').mul
    (contDiff_mwLeft ε p)

theorem mwG_nonneg (hε : 0 < ε) (t : ℝ) : 0 ≤ mwG ε N p t :=
  mul_nonneg (Real.rpow_nonneg (truncClamp_pos hε t).le _) (mwLeft_nonneg _ _ _)

theorem mwG_eq (hε : 0 < ε) (hp : 1 ≤ p) {t : ℝ} (ht : ε ≤ t) :
    mwG ε N p t = truncClamp ε N t ^ (p - 1) := by
  unfold mwG; rw [mwLeft_eq_one hε hp ht, mul_one]

theorem mwG_le (hε : 0 < ε) (hp : 1 ≤ p) (t : ℝ) :
    mwG ε N p t ≤ truncClamp ε N (N + 1) ^ (p - 1) := by
  unfold mwG
  calc truncClamp ε N t ^ (p - 1) * mwLeft ε p t ≤ truncClamp ε N t ^ (p - 1) * 1 :=
        mul_le_mul_of_nonneg_left (mwLeft_le_one _ _ _)
          (Real.rpow_nonneg (truncClamp_pos hε t).le _)
    _ ≤ _ := by
        rw [mul_one]
        exact Real.rpow_le_rpow (truncClamp_pos hε t).le (truncClamp_le ε N t) (by linarith)

/-- Monotonicity on `[a, ∞)` from a nonnegative derivative there. -/
theorem monotoneOn_Ici_of_hasDerivAt {F F' : ℝ → ℝ} {a : ℝ} (hF : ∀ t, a ≤ t → HasDerivAt F (F' t) t)
    (h : ∀ t, a ≤ t → 0 ≤ F' t) : MonotoneOn F (Ici a) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici a) ?_ ?_ ?_
  · exact fun t ht ↦ (hF t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact (hF t (le_of_lt ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    rw [(hF t (le_of_lt ht)).deriv]
    exact h t (le_of_lt ht)

/-- Comparison on `[a, ∞)` of two functions from the initial value and the derivatives. -/
theorem le_Ici_of_hasDerivAt {f g f' g' : ℝ → ℝ} {a : ℝ} (hf : ∀ t, a ≤ t → HasDerivAt f (f' t) t)
    (hg : ∀ t, a ≤ t → HasDerivAt g (g' t) t) (h0 : f a ≤ g a)
    (hd : ∀ t, a ≤ t → f' t ≤ g' t) : ∀ t, a ≤ t → f t ≤ g t := by
  have hm := monotoneOn_Ici_of_hasDerivAt (F := fun t ↦ g t - f t) (F' := fun t ↦ g' t - f' t)
    (fun t ht ↦ (hg t ht).sub (hf t ht)) fun t ht ↦ by linarith [hd t ht]
  intro t ht
  have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simp only at this
  linarith

theorem truncClamp_at (ε N : ℝ) : truncClamp ε N ε = ε := by simp [truncClamp]

/-- `ρ ≤ t` on `[ε, ∞)`. -/
theorem truncClamp_le_self {t : ℝ} (ht : ε ≤ t) : truncClamp ε N t ≤ t := by
  refine le_Ici_of_hasDerivAt (f := truncClamp ε N) (g := id) (f' := truncWeight ε N)
    (g' := fun _ ↦ 1) (fun t _ ↦ hasDerivAt_truncClamp ε N t) (fun t _ ↦ hasDerivAt_id t)
    (by simp [truncClamp_at]) (fun t _ ↦ truncWeight_le_one ε N t) t ht

/-- `ρ ≤ ε` on `(-∞, ε]`. -/
theorem truncClamp_le_of_le {t : ℝ} (ht : t ≤ ε) : truncClamp ε N t ≤ ε := by
  have := monotone_truncClamp ε N ht
  rwa [truncClamp_at] at this

theorem hasDerivAt_mwPhi (hε : 0 < ε) (N p t : ℝ) :
    HasDerivAt (mwPhi ε N p) (p * mwG ε N p t) t :=
  ((((contDiff_mwG hε N p).continuous.const_mul p).integral_hasStrictDerivAt ε t).hasDerivAt).const_add
    (ε ^ p)

theorem hasDerivAt_mwH (hε : 0 < ε) (N p t : ℝ) :
    HasDerivAt (mwH ε N p) ((2 * p - 1) * mwG ε N p t ^ 2) t :=
  ((((contDiff_mwG hε N p).continuous.pow 2 |>.const_mul (2 * p - 1)).integral_hasStrictDerivAt
    ε t).hasDerivAt).const_add (ε ^ (2 * p - 1))

theorem contDiff_mwPhi (hε : 0 < ε) (N p : ℝ) : ContDiff ℝ ∞ (mwPhi ε N p) := by
  rw [contDiff_infty_iff_deriv]
  have : deriv (mwPhi ε N p) = fun t ↦ p * mwG ε N p t := funext fun t ↦ (hasDerivAt_mwPhi hε N p t).deriv
  rw [this]
  exact ⟨fun t ↦ (hasDerivAt_mwPhi hε N p t).differentiableAt, contDiff_const.mul (contDiff_mwG hε N p)⟩

theorem contDiff_mwH (hε : 0 < ε) (N p : ℝ) : ContDiff ℝ ∞ (mwH ε N p) := by
  rw [contDiff_infty_iff_deriv]
  have : deriv (mwH ε N p) = fun t ↦ (2 * p - 1) * mwG ε N p t ^ 2 :=
    funext fun t ↦ (hasDerivAt_mwH hε N p t).deriv
  rw [this]
  exact ⟨fun t ↦ (hasDerivAt_mwH hε N p t).differentiableAt,
    contDiff_const.mul ((contDiff_mwG hε N p).pow 2)⟩

theorem mwPhi_at (ε N p : ℝ) : mwPhi ε N p ε = ε ^ p := by simp [mwPhi]

theorem mwH_at (ε N p : ℝ) : mwH ε N p ε = ε ^ (2 * p - 1) := by simp [mwH]

theorem rpow_sq_aux {x : ℝ} (hx : 0 ≤ x) (a : ℝ) : (x ^ a) ^ 2 = x ^ (a * 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

theorem mwPhi_eq (hε : 0 < ε) (hp : 1 ≤ p) {t : ℝ} (h1 : ε ≤ t) (h2 : t ≤ N) :
    mwPhi ε N p t = t ^ p := by
  unfold mwPhi
  have : ∫ s in ε..t, p * mwG ε N p s = ∫ s in ε..t, p * s ^ (p - 1) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le h1] at hs
      rw [mwG_eq hε hp hs.1, truncClamp_eq hε hs.1 (hs.2.trans h2)]
  rw [this, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
  have hp0 : p ≠ 0 := by positivity
  simp only [sub_add_cancel]
  field_simp
  ring

theorem mwPhi_nonneg (hε : 0 < ε) (hp : 1 ≤ p) {t : ℝ} (ht : ε ≤ t) : ε ^ p ≤ mwPhi ε N p t := by
  have hm := monotoneOn_Ici_of_hasDerivAt (F := mwPhi ε N p) (F' := fun t ↦ p * mwG ε N p t)
    (a := ε) (fun t _ ↦ hasDerivAt_mwPhi hε N p t) fun t _ ↦
      mul_nonneg (by linarith) (mwG_nonneg hε t)
  have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  rwa [mwPhi_at] at this

theorem mwH_mono (hε : 0 < ε) (hp : 1 ≤ p) : Monotone (mwH ε N p) := by
  refine monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_mwH hε N p t).differentiableAt) fun t ↦ ?_
  rw [(hasDerivAt_mwH hε N p t).deriv]
  exact mul_nonneg (by linarith) (sq_nonneg _)

theorem mwG_eq_zero (hε : 0 < ε) (hp : 1 ≤ p) {t : ℝ} (ht : t ≤ ε - ε / (2 * p)) :
    mwG ε N p t = 0 := by
  unfold mwG; rw [mwLeft_eq_zero hε ht hp, mul_zero]

theorem mwH_nonneg (hε : 0 < ε) (hp : 1 ≤ p) (t : ℝ) : 0 ≤ mwH ε N p t := by
  have hp0 : 0 < p := by linarith
  have hεp2 : 0 < ε / (2 * p) := by positivity
  set a := ε - ε / (2 * p) with ha
  have hεa : ε - a = ε / (2 * p) := by rw [ha]; ring
  have haε : a ≤ ε := by rw [ha]; linarith
  have hφ : Continuous fun s ↦ (2 * p - 1) * mwG ε N p s ^ 2 :=
    ((contDiff_mwG hε N p).continuous.pow 2).const_mul _
  -- value at `a`
  have hHa : 0 ≤ mwH ε N p a := by
    have hint : ∫ s in a..ε, (2 * p - 1) * mwG ε N p s ^ 2 ≤
        ∫ s in a..ε, (2 * p - 1) * ε ^ (2 * p - 2) :=
      intervalIntegral.integral_mono_on haε (hφ.intervalIntegrable _ _) (by simp) fun s hs ↦ by
        have hg : mwG ε N p s ≤ ε ^ (p - 1) := by
          unfold mwG
          calc truncClamp ε N s ^ (p - 1) * mwLeft ε p s ≤ truncClamp ε N s ^ (p - 1) * 1 :=
                mul_le_mul_of_nonneg_left (mwLeft_le_one _ _ _)
                  (Real.rpow_nonneg (truncClamp_pos hε s).le _)
            _ ≤ ε ^ (p - 1) := by
                rw [mul_one]
                exact Real.rpow_le_rpow (truncClamp_pos hε s).le (truncClamp_le_of_le hs.2)
                  (by linarith)
        have h2 : mwG ε N p s ^ 2 ≤ ε ^ (2 * p - 2) := by
          calc mwG ε N p s ^ 2 ≤ (ε ^ (p - 1)) ^ 2 :=
                pow_le_pow_left₀ (mwG_nonneg hε s) hg 2
            _ = ε ^ (2 * p - 2) := by
                rw [rpow_sq_aux hε.le]; congr 1; ring
        exact mul_le_mul_of_nonneg_left h2 (by linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul, hεa] at hint
    have hmwH : mwH ε N p a =
        ε ^ (2 * p - 1) - ∫ s in a..ε, (2 * p - 1) * mwG ε N p s ^ 2 := by
      unfold mwH
      rw [intervalIntegral.integral_symm a ε]; ring
    have e : ε ^ (2 * p - 1) = ε * ε ^ (2 * p - 2) := by
      rw [show 2 * p - 1 = 1 + (2 * p - 2) by ring, Real.rpow_add hε, Real.rpow_one]
    have hεq : 0 ≤ ε ^ (2 * p - 2) := Real.rpow_nonneg hε.le _
    have h3 : ε / (2 * p) * ((2 * p - 1) * ε ^ (2 * p - 2)) ≤ ε * ε ^ (2 * p - 2) := by
      have : (2 * p - 1) / (2 * p) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      calc ε / (2 * p) * ((2 * p - 1) * ε ^ (2 * p - 2))
          = ((2 * p - 1) / (2 * p)) * (ε * ε ^ (2 * p - 2)) := by field_simp
        _ ≤ 1 * (ε * ε ^ (2 * p - 2)) := by gcongr
        _ = _ := one_mul _
    rw [hmwH]
    linarith
  rcases le_total a t with h | h
  · exact hHa.trans (mwH_mono hε hp h)
  · have h0 : ∫ s in t..a, (2 * p - 1) * mwG ε N p s ^ 2 = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))]
      · simp
      · intro s hs
        rw [uIcc_of_le h] at hs
        simp only
        rw [mwG_eq_zero hε hp (hs.2.trans ha.le)]; simp
    have h1 := intervalIntegral.integral_interval_sub_left
      (f := fun s ↦ (2 * p - 1) * mwG ε N p s ^ 2) (μ := MeasureTheory.volume) (a := ε) (b := a)
      (c := t) (hφ.intervalIntegrable _ _) (hφ.intervalIntegrable _ _)
    have : mwH ε N p t = mwH ε N p a := by
      unfold mwH
      rw [h0] at h1
      linarith
    rw [this]; exact hHa

theorem mwG_le_self (hε : 0 < ε) (hp : 1 ≤ p) {t : ℝ} (ht : ε ≤ t) :
    mwG ε N p t ≤ t ^ (p - 1) := by
  rw [mwG_eq hε hp ht]
  exact Real.rpow_le_rpow (truncClamp_pos hε t).le (truncClamp_le_self ht) (by linarith)

theorem mwPhi_le (hε : 0 < ε) (hp : 1 ≤ p) {t : ℝ} (ht : ε ≤ t) : mwPhi ε N p t ≤ t ^ p := by
  refine le_Ici_of_hasDerivAt (f := mwPhi ε N p) (g := fun t ↦ t ^ p)
    (f' := fun t ↦ p * mwG ε N p t) (g' := fun t ↦ p * t ^ (p - 1))
    (fun t _ ↦ hasDerivAt_mwPhi hε N p t)
    (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hε.trans_le ht).ne'))
    (by rw [mwPhi_at]) (fun t ht ↦ ?_) t ht
  exact mul_le_mul_of_nonneg_left (mwG_le_self hε hp ht) (by linarith)

theorem mwH_le (hε : 0 < ε) (hp : 1 ≤ p) {t : ℝ} (ht : ε ≤ t) :
    mwH ε N p t ≤ t ^ (2 * p - 1) := by
  refine le_Ici_of_hasDerivAt (f := mwH ε N p) (g := fun t ↦ t ^ (2 * p - 1))
    (f' := fun t ↦ (2 * p - 1) * mwG ε N p t ^ 2) (g' := fun t ↦ (2 * p - 1) * t ^ (2 * p - 1 - 1))
    (fun t _ ↦ hasDerivAt_mwH hε N p t)
    (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hε.trans_le ht).ne'))
    (by rw [mwH_at]) (fun t ht ↦ ?_) t ht
  have ht0 : 0 ≤ t := (hε.trans_le ht).le
  have h1 : mwG ε N p t ^ 2 ≤ (t ^ (p - 1)) ^ 2 :=
    pow_le_pow_left₀ (mwG_nonneg hε t) (mwG_le_self hε hp ht) 2
  rw [rpow_sq_aux ht0] at h1
  have e : 2 * p - 1 - 1 = (p - 1) * 2 := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h1 (by linarith)

theorem mwH_le_mul (hε : 0 < ε) (hp : 1 ≤ p) {t : ℝ} (ht : ε ≤ t) :
    mwH ε N p t ≤ ((2 * p - 1) / p) * mwG ε N p t * mwPhi ε N p t := by
  have hp0 : 0 < p := by linarith
  set c : ℝ := (2 * p - 1) / p with hc
  have hcp : c * p = 2 * p - 1 := by rw [hc]; field_simp
  have hc1 : 1 ≤ c := by rw [hc, le_div_iff₀ hp0]; linarith
  have hρ : ∀ t, HasDerivAt (fun y ↦ truncClamp ε N y ^ (p - 1))
      (truncWeight ε N t * (p - 1) * truncClamp ε N t ^ (p - 1 - 1)) t := fun t ↦
    (hasDerivAt_truncClamp ε N t).rpow_const (Or.inl (truncClamp_pos hε t).ne')
  have hder : ∀ t, ε ≤ t → HasDerivAt
      (fun y ↦ c * truncClamp ε N y ^ (p - 1) * mwPhi ε N p y - mwH ε N p y)
      (c * (truncWeight ε N t * (p - 1) * truncClamp ε N t ^ (p - 1 - 1)) * mwPhi ε N p t +
        c * truncClamp ε N t ^ (p - 1) * (p * mwG ε N p t) -
        (2 * p - 1) * mwG ε N p t ^ 2) t := fun t _ ↦
    (((hρ t).const_mul c).mul (hasDerivAt_mwPhi hε N p t)).sub (hasDerivAt_mwH hε N p t)
  have hm := monotoneOn_Ici_of_hasDerivAt (a := ε) hder (fun t ht ↦ by
    have hg := mwG_eq (N := N) hε hp ht
    rw [hg]
    have h0 : c * truncClamp ε N t ^ (p - 1) * (p * truncClamp ε N t ^ (p - 1)) -
        (2 * p - 1) * (truncClamp ε N t ^ (p - 1)) ^ 2 = 0 := by rw [← hcp]; ring
    have h1 : 0 ≤ c * (truncWeight ε N t * (p - 1) * truncClamp ε N t ^ (p - 1 - 1)) *
        mwPhi ε N p t := by
      have hΦ0 : 0 ≤ mwPhi ε N p t := (Real.rpow_pos_of_pos hε p).le.trans
        (mwPhi_nonneg (N := N) hε hp ht)
      have h2 := Real.rpow_nonneg (truncClamp_pos (N := N) hε t).le (p - 1 - 1)
      have h3 := truncWeight_nonneg ε N t
      have h4 : 0 ≤ p - 1 := by linarith
      exact mul_nonneg (mul_nonneg (by linarith) (mul_nonneg (mul_nonneg h3 h4) h2)) hΦ0
    linarith)
  have h0 : 0 ≤ c * truncClamp ε N ε ^ (p - 1) * mwPhi ε N p ε - mwH ε N p ε := by
    rw [truncClamp_at, mwPhi_at, mwH_at]
    have e : ε ^ (p - 1) * ε ^ p = ε ^ (2 * p - 1) := by
      rw [← Real.rpow_add hε]; congr 1; ring
    have : c * ε ^ (p - 1) * ε ^ p = c * ε ^ (2 * p - 1) := by rw [mul_assoc, e]
    rw [this]
    nlinarith [Real.rpow_pos_of_pos hε (2 * p - 1)]
  have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simp only at this
  rw [mwG_eq (N := N) hε hp ht]
  linarith

theorem exists_mw_outer (hε : 0 < ε) (hp : 1 ≤ p) (N : ℝ) :
    ∃ Φ H g : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ H ∧ (∃ L : ℝ≥0, ∀ t, ‖deriv Φ t‖ ≤ L) ∧
      (∃ L : ℝ≥0, ∀ t, ‖deriv H t‖ ≤ L) ∧ (∀ t, 0 ≤ H t) ∧
      (∀ t, ε ≤ t → t ≤ N → Φ t = t ^ p) ∧
      ∀ t, ε ≤ t → 0 ≤ g t ∧ deriv Φ t = p * g t ∧ deriv H t = (2 * p - 1) * g t ^ 2 ∧
        0 ≤ Φ t ∧ Φ t ≤ t ^ p ∧ H t ≤ t ^ (2 * p - 1) ∧ H t ≤ ((2 * p - 1) / p) * g t * Φ t := by
  have hp0 : 0 < p := by linarith
  set B := truncClamp ε N (N + 1) ^ (p - 1) with hB
  have hB0 : 0 ≤ B := Real.rpow_nonneg (truncClamp_pos hε _).le _
  refine ⟨mwPhi ε N p, mwH ε N p, mwG ε N p, contDiff_mwPhi hε N p, contDiff_mwH hε N p,
    ⟨Real.toNNReal (p * B), fun t ↦ ?_⟩, ⟨Real.toNNReal ((2 * p - 1) * B ^ 2), fun t ↦ ?_⟩,
    mwH_nonneg hε hp, fun t h1 h2 ↦ mwPhi_eq hε hp h1 h2, fun t ht ↦ ?_⟩
  · rw [(hasDerivAt_mwPhi hε N p t).deriv, Real.norm_of_nonneg (mul_nonneg hp0.le (mwG_nonneg hε t)),
      Real.coe_toNNReal _ (by positivity)]
    exact mul_le_mul_of_nonneg_left (mwG_le hε hp t) hp0.le
  · rw [(hasDerivAt_mwH hε N p t).deriv, Real.norm_of_nonneg (mul_nonneg (by linarith) (sq_nonneg _)),
      Real.coe_toNNReal _ (mul_nonneg (by linarith) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mwG_nonneg hε t) (mwG_le hε hp t) 2)
      (by linarith)
  · exact ⟨mwG_nonneg hε t, (hasDerivAt_mwPhi hε N p t).deriv, (hasDerivAt_mwH hε N p t).deriv,
      (Real.rpow_pos_of_pos hε p).le.trans (mwPhi_nonneg (N := N) hε hp ht), mwPhi_le hε hp ht,
      mwH_le hε hp ht, mwH_le_mul hε hp ht⟩

end RicciGeometry
