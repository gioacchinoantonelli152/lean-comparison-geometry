module

public import IntermediateCurvature.PDE.Poincare

/-!
# The tube cut-off (Euclidean part)

**`exists_tube_cutoff`**: given points `yc ≠ xc` and `r, s > 0`, a smooth cut-off
`χ(y) = α(⟪y - yc, e⟫) β(P(y - yc))` (`e = (xc - yc)/|xc - yc|`, `P` the projection onto `e^⊥`, `β` a
bump of radius `r/4`) with the hypotheses of `tube_poincare`: `∂_e χ ≤ 0` outside `B̄(yc, r)`,
support in `B̄(yc, |xc - yc| + 2s + r)`, and `χ = 1` near `xc`.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Function Metric
open scoped ContDiff Topology RealInnerProductSpace

namespace IntermediateCurvature.PDE

/-- The longitudinal profile: `0` below `-r/2`, `1` on `[-r/4, d + s]`, `0` above `d + 2s`. -/
def tubeProfile (r s d : ℝ) (t : ℝ) : ℝ :=
  Real.smoothTransition ((t + r / 2) / (r / 4)) * Real.smoothTransition ((d + 2 * s - t) / s)

section Profile

variable {r s d : ℝ}

theorem contDiff_tubeProfile : ContDiff ℝ ∞ (tubeProfile r s d) :=
  ((Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_id.add contDiff_const).div_const _)).mul
    ((Real.smoothTransition.contDiff (n := ⊤)).comp ((contDiff_const.sub contDiff_id).div_const _))

theorem tubeProfile_nonneg (t : ℝ) : 0 ≤ tubeProfile r s d t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem tubeProfile_le_one (t : ℝ) : tubeProfile r s d t ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

theorem tubeProfile_eq_zero_of_le (hr : 0 < r) {t : ℝ} (ht : t ≤ -(r / 2)) :
    tubeProfile r s d t = 0 := by
  rw [tubeProfile, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by linarith) (by positivity)), zero_mul]

theorem tubeProfile_eq_zero_of_ge (hs : 0 < s) {t : ℝ} (ht : d + 2 * s ≤ t) :
    tubeProfile r s d t = 0 := by
  rw [tubeProfile, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by linarith) hs.le), mul_zero]

theorem tubeProfile_eq_one (hr : 0 < r) (hs : 0 < s) {t : ℝ} (h1 : -(r / 4) ≤ t)
    (h2 : t ≤ d + s) : tubeProfile r s d t = 1 := by
  rw [tubeProfile, Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le,
    one_mul]
  · rw [le_div_iff₀ hs]; linarith
  · rw [le_div_iff₀ (by positivity)]; linarith

theorem deriv_tubeProfile_nonpos (hr : 0 < r) (hs : 0 < s) {t : ℝ}
    (ht : t < -(r / 2) ∨ -(r / 4) < t) : deriv (tubeProfile r s d) t ≤ 0 := by
  rcases ht with ht | ht
  · have hev : tubeProfile r s d =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds ht] with t' ht'
      exact tubeProfile_eq_zero_of_le hr (le_of_lt ht')
    rw [hev.deriv_eq, deriv_const]
  · set α₂ : ℝ → ℝ := fun t ↦ Real.smoothTransition ((d + 2 * s - t) / s) with hα₂
    have hev : tubeProfile r s d =ᶠ[𝓝 t] α₂ := by
      filter_upwards [Ioi_mem_nhds ht] with t' ht'
      rw [tubeProfile, Real.smoothTransition.one_of_one_le, one_mul]
      rw [le_div_iff₀ (by positivity)]; linarith [mem_Ioi.mp ht']
    have hanti : Antitone α₂ := fun a b hab ↦
      Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hs.le)
    have hd : DifferentiableAt ℝ α₂ t :=
      ((Real.smoothTransition.contDiff (n := 1)).comp
        ((contDiff_const.sub contDiff_id).div_const _)).differentiable one_ne_zero t
    rw [hev.deriv_eq]
    exact hd.hasDerivAt.nonpos_of_antitone hanti

end Profile

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The tube cut-off.** -/
theorem exists_tube_cutoff {yc xc : V} (hne : xc ≠ yc) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∃ χ : V → ℝ, ∃ e : V, ∃ c L Λ t : ℝ, 0 < t ∧
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧ ‖e‖ = 1 ∧
      (∀ y ∈ tsupport χ, ⟪y, e⟫ ≤ c ∧ c - ⟪y, e⟫ ≤ L) ∧ 0 ≤ L ∧ 0 ≤ Λ ∧
      (∀ y ∉ closedBall yc r, fderiv ℝ χ y e ≤ 0) ∧ (∀ y, fderiv ℝ χ y e ≤ Λ) ∧
      tsupport χ ⊆ closedBall yc (‖xc - yc‖ + 2 * s + r) ∧ ∀ y ∈ ball xc t, χ y = 1 := by
  set d := ‖xc - yc‖ with hd
  have hd0 : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set e : V := d⁻¹ • (xc - yc) with he
  have hen : ‖e‖ = 1 := by
    rw [he, norm_smul, norm_inv, norm_norm, ← hd, inv_mul_cancel₀ hd0.ne']
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hen, one_pow]
  have hde : xc - yc = d • e := by rw [he, smul_smul, mul_inv_cancel₀ hd0.ne', one_smul]
  set ℓ₀ : V → ℝ := fun y ↦ ⟪y - yc, e⟫ with hℓ₀
  set P : V → V := fun y ↦ (y - yc) - ℓ₀ y • e with hP
  set b : ContDiffBump (0 : V) := ⟨r / 8, r / 4, by positivity, by linarith⟩ with hb
  set α := tubeProfile r s d with hα
  set χ : V → ℝ := fun y ↦ α (ℓ₀ y) * b (P y) with hχ
  have hℓ₀c : ContDiff ℝ ∞ ℓ₀ := (contDiff_id.sub contDiff_const).inner ℝ contDiff_const
  have hPc : ContDiff ℝ ∞ P := (contDiff_id.sub contDiff_const).sub (hℓ₀c.smul contDiff_const)
  have hχc : ContDiff ℝ ∞ χ := (contDiff_tubeProfile.comp hℓ₀c).mul (b.contDiff.comp hPc)
  have hdec : ∀ y, ‖y - yc‖ ≤ |ℓ₀ y| + ‖P y‖ := fun y ↦ by
    have : y - yc = ℓ₀ y • e + P y := by simp only [hP]; abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hen, mul_one, Real.norm_eq_abs]
  have hbz : ∀ y, b.rOut ≤ ‖P y‖ → b (P y) = 0 := fun y hy ↦ by
    refine notMem_support.mp fun h ↦ ?_
    rw [b.support_eq, mem_ball, dist_zero_right] at h
    exact absurd hy (not_le.2 h)
  -- support
  set S : Set V := {y | ℓ₀ y ∈ Icc (-(r / 2)) (d + 2 * s)} ∩ {y | ‖P y‖ ≤ r / 4} with hS
  have hSc : IsClosed S := (isClosed_Icc.preimage hℓ₀c.continuous).inter
    (isClosed_le hPc.continuous.norm continuous_const)
  have hts : tsupport χ ⊆ S := closure_minimal (fun y hy ↦ by
    have h1 : α (ℓ₀ y) ≠ 0 := left_ne_zero_of_mul hy
    have h2 : b (P y) ≠ 0 := right_ne_zero_of_mul hy
    have hm1 : -(r / 2) < ℓ₀ y := by
      by_contra h; push_neg at h; exact h1 (tubeProfile_eq_zero_of_le hr h)
    have hm2 : ℓ₀ y < d + 2 * s := by
      by_contra h; push_neg at h; exact h1 (tubeProfile_eq_zero_of_ge hs h)
    have hm3 : ‖P y‖ < r / 4 := by
      by_contra h; push_neg at h; exact h2 (hbz y h)
    exact ⟨⟨hm1.le, hm2.le⟩, hm3.le⟩) hSc
  have hSball : S ⊆ closedBall yc (d + 2 * s + r) := fun y hy ↦ by
    have hy' : (-(r / 2) ≤ ℓ₀ y ∧ ℓ₀ y ≤ d + 2 * s) ∧ ‖P y‖ ≤ r / 4 := hy
    rw [mem_closedBall, dist_eq_norm]
    have h1 := hdec y
    have h2 : |ℓ₀ y| ≤ d + 2 * s + r / 2 := by
      rw [abs_le]; constructor <;> linarith [hy'.1.1, hy'.1.2]
    linarith [hy'.2]
  -- derivative along `e`
  have hℓ₀add : ∀ y (t : ℝ), ℓ₀ (y + t • e) = ℓ₀ y + t := fun y t ↦ by
    simp only [hℓ₀, add_sub_right_comm, inner_add_left, real_inner_smul_left, hee, mul_one]
  have hPadd : ∀ y (t : ℝ), P (y + t • e) = P y := fun y t ↦ by
    simp only [hP, hℓ₀add, add_smul]; abel
  have hdχ : ∀ y, fderiv ℝ χ y e = deriv α (ℓ₀ y) * b (P y) := fun y ↦ by
    rw [← (hχc.differentiable (by simp) y).lineDeriv_eq_fderiv, lineDeriv]
    have hfun : (fun t : ℝ ↦ χ (y + t • e)) = fun t ↦ α (ℓ₀ y + t) * b (P y) := by
      funext t; simp only [hχ, hℓ₀add, hPadd]
    rw [hfun]
    have hαd : HasDerivAt α (deriv α (ℓ₀ y + 0)) (ℓ₀ y + 0) :=
      (contDiff_tubeProfile.differentiable (by simp) _).hasDerivAt
    rw [((hαd.comp_const_add (ℓ₀ y) 0).mul_const (b (P y))).deriv, add_zero]
  -- the bound `Λ`
  have hdχcont : Continuous fun y ↦ fderiv ℝ χ y e :=
    (hχc.continuous_fderiv (by simp)).clm_apply continuous_const
  have hχcs : HasCompactSupport χ :=
    (isCompact_closedBall yc (d + 2 * s + r)).of_isClosed_subset (isClosed_tsupport _)
      (hts.trans hSball)
  obtain ⟨Λ₀, hΛ₀⟩ := hdχcont.bounded_above_of_compact_support (hχcs.fderiv_apply (𝕜 := ℝ) e)
  refine ⟨χ, e, d + 2 * s + ⟪yc, e⟫, d + 2 * s + r / 2, max Λ₀ 0, min s (r / 16),
    by positivity, hχc, hχcs, fun y ↦ ⟨mul_nonneg (tubeProfile_nonneg _) b.nonneg,
      mul_le_one₀ (tubeProfile_le_one _) b.nonneg b.le_one⟩, hen, fun y hy ↦ ?_, by linarith,
    le_max_right _ _, fun y hy ↦ ?_, fun y ↦ ?_, hts.trans hSball, fun y hy ↦ ?_⟩
  · -- the affine function
    have h : -(r / 2) ≤ ℓ₀ y ∧ ℓ₀ y ≤ d + 2 * s := (hts hy).1
    have e1 : ⟪y, e⟫ = ℓ₀ y + ⟪yc, e⟫ := by simp only [hℓ₀, inner_sub_left]; ring
    rw [e1]
    constructor <;> linarith [h.1, h.2]
  · -- `∂_e χ ≤ 0` away from `B̄(yc, r)`
    rw [hdχ]
    by_cases hmid : -(r / 2) ≤ ℓ₀ y ∧ ℓ₀ y ≤ -(r / 4)
    · have hPy : b (P y) = 0 := by
        refine hbz y ?_
        by_contra hlt
        simp only [hb, not_le] at hlt
        apply hy
        rw [mem_closedBall, dist_eq_norm]
        have : |ℓ₀ y| ≤ r / 2 := by rw [abs_le]; constructor <;> linarith [hmid.1, hmid.2]
        linarith [hdec y]
      rw [hPy, mul_zero]
    · have ht : ℓ₀ y < -(r / 2) ∨ -(r / 4) < ℓ₀ y := by
        by_contra h
        push_neg at h
        exact hmid ⟨h.1, h.2⟩
      exact mul_nonpos_of_nonpos_of_nonneg (deriv_tubeProfile_nonpos hr hs ht) b.nonneg
  · have h := hΛ₀ y
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (le_max_left _ _))
  · -- `χ = 1` near `xc`
    rw [mem_ball, dist_eq_norm] at hy
    have ht1 : min s (r / 16) ≤ s := min_le_left _ _
    have ht2 : min s (r / 16) ≤ r / 16 := min_le_right _ _
    have hw : |⟪y - xc, e⟫| ≤ ‖y - xc‖ := by
      simpa [hen] using abs_real_inner_le_norm (y - xc) e
    have hℓ : ℓ₀ y = ⟪y - xc, e⟫ + d := by
      have : y - yc = (y - xc) + d • e := by rw [← hde]; abel
      simp only [hℓ₀, this, inner_add_left, real_inner_smul_left, hee, mul_one]
    have hPy : P y = (y - xc) - ⟪y - xc, e⟫ • e := by
      simp only [hP, hℓ]
      rw [add_smul, ← hde]; abel
    have hPn : ‖P y‖ ≤ r / 8 := by
      rw [hPy]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, hen, mul_one, Real.norm_eq_abs]
      linarith
    have hα1 : α (ℓ₀ y) = 1 := by
      rw [abs_le] at hw
      exact tubeProfile_eq_one hr hs (by rw [hℓ]; linarith [hw.1]) (by rw [hℓ]; linarith [hw.2])
    simp only [hχ, hα1, one_mul]
    exact b.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hPn)

end IntermediateCurvature.PDE
