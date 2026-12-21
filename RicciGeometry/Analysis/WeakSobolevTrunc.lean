module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Smooth truncated powers (truncations `G_N`)

The chain rule in `H^{1,2}_loc` (`IsH12LocLimit.comp_smooth`) needs *smooth* outer functions with
bounded derivative (the approximants of `IsH12LocLimit` are `C^∞`).  For `0 < ε < N` we build a smooth
nondecreasing `ρ` with `ρ(t) = t` and `ρ'(t) = 1` on `[ε, N]`, `0 ≤ ρ' ≤ 1`, bounded between two positive
constants, and then `G = ρ^q`, smooth with bounded derivative and `G(t) = t^q`, `G'(t) = q t^{q-1}` on
`[ε, N]` (a `C¹` truncation would leave the class of smooth approximants).
-/

@[expose] public section

noncomputable section

open Set intervalIntegral
open scoped ContDiff NNReal

namespace RicciGeometry

/-- The smooth weight `χ`: `0 ≤ χ ≤ 1`, `χ = 1` on `[ε, N]`, `χ = 0` outside `(ε/2, N+1)`. -/
def truncWeight (ε N t : ℝ) : ℝ :=
  Real.smoothTransition ((2 * t - ε) / ε) * Real.smoothTransition (N + 1 - t)

theorem contDiff_truncWeight (ε N : ℝ) : ContDiff ℝ ∞ (truncWeight ε N) := by
  unfold truncWeight
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem truncWeight_nonneg (ε N t : ℝ) : 0 ≤ truncWeight ε N t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem truncWeight_le_one (ε N t : ℝ) : truncWeight ε N t ≤ 1 :=
  (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem truncWeight_eq_one {ε N t : ℝ} (hε : 0 < ε) (h1 : ε ≤ t) (h2 : t ≤ N) :
    truncWeight ε N t = 1 := by
  unfold truncWeight
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le] <;> try linarith
  rw [le_div_iff₀ hε]; linarith

theorem truncWeight_eq_zero_left {ε N t : ℝ} (hε : 0 < ε) (h : t ≤ ε / 2) :
    truncWeight ε N t = 0 := by
  unfold truncWeight
  rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
  rw [div_nonpos_iff]; right; exact ⟨by linarith, hε.le⟩

theorem truncWeight_eq_zero_right {ε N t : ℝ} (h : N + 1 ≤ t) : truncWeight ε N t = 0 := by
  unfold truncWeight
  rw [Real.smoothTransition.zero_of_nonpos (x := N + 1 - t) (by linarith), mul_zero]

/-- `ρ(t) = ε + ∫_ε^t χ`. -/
def truncClamp (ε N t : ℝ) : ℝ := ε + ∫ s in ε..t, truncWeight ε N s

theorem hasDerivAt_truncClamp (ε N t : ℝ) :
    HasDerivAt (truncClamp ε N) (truncWeight ε N t) t :=
  (((contDiff_truncWeight ε N).continuous.integral_hasStrictDerivAt ε t).hasDerivAt).const_add ε

theorem deriv_truncClamp (ε N : ℝ) : deriv (truncClamp ε N) = truncWeight ε N :=
  funext fun t ↦ (hasDerivAt_truncClamp ε N t).deriv

theorem contDiff_truncClamp (ε N : ℝ) : ContDiff ℝ ∞ (truncClamp ε N) := by
  rw [contDiff_infty_iff_deriv, deriv_truncClamp]
  exact ⟨fun t ↦ (hasDerivAt_truncClamp ε N t).differentiableAt, contDiff_truncWeight ε N⟩

theorem monotone_truncClamp (ε N : ℝ) : Monotone (truncClamp ε N) :=
  monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_truncClamp ε N t).differentiableAt) fun t ↦ by
    rw [deriv_truncClamp]; exact truncWeight_nonneg ε N t

theorem truncClamp_eq {ε N t : ℝ} (hε : 0 < ε) (h1 : ε ≤ t) (h2 : t ≤ N) :
    truncClamp ε N t = t := by
  unfold truncClamp
  have : ∫ s in ε..t, truncWeight ε N s = ∫ s in ε..t, (1 : ℝ) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le h1] at hs
      exact truncWeight_eq_one hε hs.1 (hs.2.trans h2)
  rw [this]; simp

private theorem integrableW (ε N a b : ℝ) :
    IntervalIntegrable (truncWeight ε N) MeasureTheory.volume a b :=
  (contDiff_truncWeight ε N).continuous.intervalIntegrable a b

theorem truncClamp_eq_left {ε N t : ℝ} (hε : 0 < ε) (h : t ≤ ε / 2) :
    truncClamp ε N t = truncClamp ε N (ε / 2) := by
  have h1 := intervalIntegral.integral_interval_sub_left (f := truncWeight ε N)
    (μ := MeasureTheory.volume) (a := ε) (b := ε / 2) (c := t) (integrableW _ _ _ _)
    (integrableW _ _ _ _)
  have h0 : ∫ s in t..ε / 2, truncWeight ε N s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))]
    · simp
    · intro s hs
      rw [uIcc_of_le h] at hs
      exact truncWeight_eq_zero_left hε hs.2
  unfold truncClamp
  rw [h0] at h1
  linarith

theorem truncClamp_eq_right {ε N t : ℝ} (h : N + 1 ≤ t) :
    truncClamp ε N t = truncClamp ε N (N + 1) := by
  have h1 := intervalIntegral.integral_interval_sub_left (f := truncWeight ε N)
    (μ := MeasureTheory.volume) (a := ε) (b := t) (c := N + 1) (integrableW _ _ _ _)
    (integrableW _ _ _ _)
  have h0 : ∫ s in (N + 1)..t, truncWeight ε N s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))]
    · simp
    · intro s hs
      rw [uIcc_of_le h] at hs
      exact truncWeight_eq_zero_right hs.1
  unfold truncClamp
  rw [h0] at h1
  linarith

theorem le_truncClamp {ε N : ℝ} (hε : 0 < ε) (t : ℝ) : ε / 2 ≤ truncClamp ε N t := by
  have hmid : ε / 2 ≤ truncClamp ε N (ε / 2) := by
    unfold truncClamp
    have h1 : ∫ s in (ε / 2)..ε, truncWeight ε N s ≤ ∫ s in (ε / 2)..ε, (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by linarith) (integrableW _ _ _ _)
        (by simp) fun s _ ↦ truncWeight_le_one ε N s
    have h2 := intervalIntegral.integral_symm (f := truncWeight ε N) (μ := MeasureTheory.volume) (ε / 2) ε
    simp at h1
    linarith
  rcases le_total t (ε / 2) with h | h
  · rw [truncClamp_eq_left hε h]; exact hmid
  · exact hmid.trans (monotone_truncClamp ε N h)

theorem truncClamp_le (ε N : ℝ) (t : ℝ) : truncClamp ε N t ≤ truncClamp ε N (N + 1) := by
  rcases le_total t (N + 1) with h | h
  · exact monotone_truncClamp ε N h
  · rw [truncClamp_eq_right h]

/-- **Smooth truncated powers.** For `0 < ε < N` and any exponent `q` there is a smooth `G` with
bounded derivative, `G > 0`, `G(t) = t^q` and `G'(t) = q t^{q-1}` on `[ε, N]`. -/
theorem exists_smooth_rpow_trunc {ε N : ℝ} (hε : 0 < ε) (q : ℝ) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ (∀ t, 0 < G t) ∧
      (∀ t, ε ≤ t → t ≤ N → G t = t ^ q ∧ deriv G t = q * t ^ (q - 1)) ∧
      ∃ L : ℝ≥0, ∀ t, ‖deriv G t‖ ≤ L := by
  set ρ := truncClamp ε N with hρ
  have hpos : ∀ t, 0 < ρ t := fun t ↦ (half_pos hε).trans_le (le_truncClamp hε t)
  have hder : ∀ t, HasDerivAt (fun y ↦ ρ y ^ q) (truncWeight ε N t * q * ρ t ^ (q - 1)) t :=
    fun t ↦ (hasDerivAt_truncClamp ε N t).rpow_const (Or.inl (hpos t).ne')
  refine ⟨fun y ↦ ρ y ^ q, (contDiff_truncClamp ε N).rpow_const_of_ne fun t ↦ (hpos t).ne',
    fun t ↦ Real.rpow_pos_of_pos (hpos t) q, fun t h1 h2 ↦ ?_, ?_⟩
  · refine ⟨by simp only [hρ, truncClamp_eq hε h1 h2], ?_⟩
    have e : ρ t = t := truncClamp_eq hε h1 h2
    rw [(hder t).deriv, truncWeight_eq_one hε h1 h2, e]
    ring
  · obtain ⟨B, hB⟩ := (isCompact_Icc (a := ε / 2) (b := truncClamp ε N (N + 1))).exists_bound_of_continuousOn
      (f := fun s : ℝ ↦ s ^ (q - 1))
      (fun s hs ↦ (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [hs.1, half_pos hε] : s ≠ 0))).continuousWithinAt)
    refine ⟨Real.toNNReal (|q| * B), fun t ↦ ?_⟩
    rw [(hder t).deriv, norm_mul, norm_mul]
    have hw : ‖truncWeight ε N t‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (truncWeight_nonneg ε N t)]; exact truncWeight_le_one ε N t
    have hB' := hB (ρ t) ⟨le_truncClamp hε t, truncClamp_le ε N t⟩
    have hB0 : 0 ≤ B := (norm_nonneg _).trans hB'
    calc ‖truncWeight ε N t‖ * ‖q‖ * ‖ρ t ^ (q - 1)‖ ≤ 1 * |q| * B := by
          rw [Real.norm_eq_abs q]; gcongr
      _ ≤ _ := by simp [Real.coe_toNNReal _ (by positivity : 0 ≤ |q| * B)]
