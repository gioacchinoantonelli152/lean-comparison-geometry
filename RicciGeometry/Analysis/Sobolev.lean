module

public import RicciGeometry.Analysis.SobolevPoincare
public import RicciGeometry.Analysis.SobolevMazya
public import IntermediateCurvature.Analysis.ChengYauCalculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A local Sobolev inequality on balls (supporting lemma for the Moser iteration)

Setting: `M` modelled on `𝔼 n`, `n ≥ 1`, complete and **connected**, extended distance =
Riemannian distance, `μ` the Riemannian volume, `Ric ≥ (n − 1)k` with `k ≤ 0`, a ball
`B = B_R(p)` with `k R² ≥ −1`, and `|B| = μ(B)`.

* `integral_rpow_le_sobolev` (**local Sobolev inequality, `L¹` form**): for `w ≥ 0` of class `C²`
  with compact support in `B`,
  `(|B|⁻¹ ∫ w^q)^{1/q} ≤ C_S |B|⁻¹ (R ∫ |∇w| + ∫ w)`, `q = sobExp n = ν/(ν − 1) > 1`,
  `ν = log₂ (sobDbl n) ≥ 2`, `C_S = sobConst n`.
* `integral_sq_rpow_le_sobolev` (`L²` form): for `h` of class `C²` with compact support in `B`,
  `(|B|⁻¹ ∫ (h²)^q)^{1/q} ≤ C_S |B|⁻¹ (R² ∫ |∇h|² + 2 ∫ h²)`.

This is **not** the notes' Theorem 14.5 (p. 84): that statement is a Sobolev–Poincaré inequality
for arbitrary smooth `u` with the mean subtracted, exponent `n/(n−1)` and the same ball on both
sides. Here the functions have compact support in the ball, the exponent is the doubling exponent
`ν/(ν−1)` and an `L¹` term appears on the right (no mean subtracted). It is the form consumed by
the Moser iteration (cf. the notes' Step 1 of Theorem 15.14, inequality (13), for functions
compactly supported in `B_R(p)`).

Proof: the local Faber–Krahn inequality `RicciGeometry.integral_le_fk` applied to the smooth dyadic
truncations `t_k β(w/t_k − 1)` (`β` = `Real.smoothTransition`, `t_k = t₀ 2^k`, `t₀ = ⨍ w`), and
Maz'ya's iteration `RicciGeometry.sum_rpow_mul_le_mazya`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter Finset
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### The smooth truncations -/

theorem deriv_smoothTransition_eq_zero {x : ℝ} (hx : x < 0 ∨ 1 < x) :
    deriv Real.smoothTransition x = 0 := by
  rcases hx with hx | hx
  · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [hev.deriv_eq, deriv_const]
  · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ 1 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [hev.deriv_eq, deriv_const]

theorem exists_abs_deriv_smoothTransition_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv Real.smoothTransition x| ≤ C := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · have := hC x hx
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rw [deriv_smoothTransition_eq_zero hx, abs_zero]
    exact le_max_right _ _

/-- A bound for `|β'|`, `β = Real.smoothTransition`. -/
def stBound : ℝ := Classical.choose exists_abs_deriv_smoothTransition_le

theorem stBound_nonneg : 0 ≤ stBound := (Classical.choose_spec exists_abs_deriv_smoothTransition_le).1

theorem abs_deriv_smoothTransition_le (x : ℝ) : |deriv Real.smoothTransition x| ≤ stBound :=
  (Classical.choose_spec exists_abs_deriv_smoothTransition_le).2 x

/-- The smooth truncation at level `t`: `0` below `t`, `t` above `2t`. -/
def truncLevel (t y : ℝ) : ℝ := t * Real.smoothTransition (y / t - 1)

theorem contDiff_truncLevel (t : ℝ) : ContDiff ℝ ∞ (truncLevel t) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.div_const t).sub contDiff_const))

theorem hasDerivAt_truncLevel {t : ℝ} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (truncLevel t) (deriv Real.smoothTransition (y / t - 1)) y := by
  have h1 : HasDerivAt (fun y ↦ y / t - 1) (1 / t) y :=
    ((hasDerivAt_id y).div_const t).sub_const 1
  have h2 := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
    (y / t - 1)).hasDerivAt.comp y h1
  have h3 : HasDerivAt (truncLevel t)
      (t * (deriv Real.smoothTransition (y / t - 1) * (1 / t))) y := h2.const_mul t
  rwa [show t * (deriv Real.smoothTransition (y / t - 1) * (1 / t)) =
    deriv Real.smoothTransition (y / t - 1) by field_simp] at h3

theorem truncLevel_nonneg {t : ℝ} (ht : 0 ≤ t) (y : ℝ) : 0 ≤ truncLevel t y :=
  mul_nonneg ht (Real.smoothTransition.nonneg _)

theorem truncLevel_le {t : ℝ} (ht : 0 ≤ t) (y : ℝ) : truncLevel t y ≤ t :=
  mul_le_of_le_one_right ht (Real.smoothTransition.le_one _)

theorem truncLevel_eq_zero {t : ℝ} (ht : 0 < t) {y : ℝ} (hy : y ≤ t) : truncLevel t y = 0 := by
  unfold truncLevel
  rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
  rw [sub_nonpos, div_le_one ht]; exact hy

theorem truncLevel_eq_self {t : ℝ} (ht : 0 < t) {y : ℝ} (hy : 2 * t ≤ y) :
    truncLevel t y = t := by
  unfold truncLevel
  rw [Real.smoothTransition.one_of_one_le, mul_one]
  rw [le_sub_iff_add_le, le_div_iff₀ ht]; linarith

theorem abs_deriv_truncLevel_le {t : ℝ} (ht : 0 < t) (y : ℝ) :
    |deriv (truncLevel t) y| ≤
      stBound * (if t ≤ y ∧ y ≤ 2 * t then 1 else 0) := by
  rw [(hasDerivAt_truncLevel ht y).deriv]
  split_ifs with h
  · rw [mul_one]; exact abs_deriv_smoothTransition_le _
  · rw [mul_zero, deriv_smoothTransition_eq_zero, abs_zero]
    rw [not_and_or, not_le, not_le] at h
    rcases h with h | h
    · left; rw [sub_neg, div_lt_one ht]; exact h
    · right; rw [lt_sub_iff_add_lt, lt_div_iff₀ ht]; linarith

/-! ### Constants -/

/-- The doubling exponent `ν = log₂ (sobDbl n) ≥ 2`. -/
def sobNu (n : ℕ) : ℝ := Real.logb 2 (sobDbl n)

/-- The Sobolev gain exponent `q = ν/(ν − 1) > 1`. -/
def sobExp (n : ℕ) : ℝ := sobNu n / (sobNu n - 1)

theorem two_le_sobNu (n : ℕ) : 2 ≤ sobNu n := two_le_logb_of_four_le (four_le_sobDbl n)

theorem one_lt_sobExp (n : ℕ) : 1 < sobExp n := by
  have h := two_le_sobNu n
  unfold sobExp
  rw [one_lt_div (by linarith)]; linarith

theorem sobExp_pos (n : ℕ) : 0 < sobExp n := by linarith [one_lt_sobExp n]

/-- The constant of the local Sobolev inequality. -/
def sobConst (n : ℕ) : ℝ :=
  (1 + 2 ^ (sobExp n + 1) + 2 ^ sobExp n *
    (2 ^ (sobExp n + 2) * fkConst (sobDbl n) (sobPoinc n) * (stBound + 1)) ^ sobExp n) ^
      (1 / sobExp n)

theorem sobConst_nonneg (n : ℕ) : 0 ≤ sobConst n := by
  unfold sobConst
  have := stBound_nonneg
  have : 0 ≤ fkConst (sobDbl n) (sobPoinc n) :=
    le_trans (Real.rpow_nonneg (by have := four_le_sobDbl n; positivity) _) (le_max_right _ _)
  positivity

/-! ### The local Sobolev inequality -/

section Sobolev

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M]
  [ConnectedSpace M] in
/-- The gradient of a truncation. -/
theorem norm_rgrad_truncLevel_le {w : M → ℝ} (hw : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) 2 w) {t : ℝ}
    (ht : 0 < t) (y : M) :
    ‖rgrad (E := 𝔼 n) (fun x ↦ truncLevel t (w x)) y‖ ≤
      stBound * ((if t ≤ w y ∧ w y ≤ 2 * t then 1 else 0) * ‖rgrad (E := 𝔼 n) w y‖) := by
  rw [rgrad_comp (hasDerivAt_truncLevel ht (w y)).differentiableAt
    ((hw y).mdifferentiableAt (by norm_num)), norm_smul, Real.norm_eq_abs, ← mul_assoc]
  gcongr
  exact abs_deriv_truncLevel_le ht _

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] in
/-- Integrability of `|∇u|` for `u` of class `C²` with compact support. -/
theorem integrable_norm_rgrad_of_two [T2Space M] {μ : Measure M} [IsLocallyFiniteMeasure μ]
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) 2 u) (huc : HasCompactSupport u) :
    Integrable (fun y ↦ ‖rgrad (E := 𝔼 n) u y‖) μ :=
  (continuous_norm_rgrad_of_two hu).integrable_of_hasCompactSupport (huc.mono' fun y hy ↦ by
    by_contra h; exact hy (norm_rgrad_eq_zero_of_notMem_tsupport h))

/-- **Local Sobolev inequality** (`L¹` form; supporting lemma, see the module docstring). -/
theorem integral_rpow_le_sobolev (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {p : M} {R : ℝ} (hR : 0 < R) (hkR : -1 ≤ k * R ^ 2) {w : M → ℝ}
    (hw : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) 2 w) (hw0 : ∀ x, 0 ≤ w x) (hwc : HasCompactSupport w)
    (hwB : tsupport w ⊆ eball p (ENNReal.ofReal R)) :
    ((∫ x, w x ^ sobExp n ∂μ) / μ.real (eball p (ENNReal.ofReal R))) ^ (1 / sobExp n) ≤
      sobConst n * ((R * ∫ x, ‖rgrad (E := 𝔼 n) w x‖ ∂μ + ∫ x, w x ∂μ) /
        μ.real (eball p (ENNReal.ofReal R))) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set q := sobExp n with hq
  set ν := sobNu n with hν
  set K := fkConst (sobDbl n) (sobPoinc n) with hK
  set B := eball p (ENNReal.ofReal R) with hB
  set V := μ.real B with hV
  have hBfin : μ B ≠ ⊤ := measure_eball_lt_top_of_connected hμ p R
  have hV0 : 0 < V := ENNReal.toReal_pos (measure_eball_pos hμ p hR).ne' hBfin
  have hq1 : 1 < q := one_lt_sobExp n
  have hq0 : 0 < q := by linarith
  have hν1 : 1 < ν := by linarith [two_le_sobNu n]
  have hK0 : 0 ≤ K :=
    le_trans (Real.rpow_nonneg (by have := four_le_sobDbl n; positivity) _) (le_max_right _ _)
  have hst := stBound_nonneg
  -- integrability
  have hwi : Integrable w μ := hw.continuous.integrable_of_hasCompactSupport hwc
  have hgc := continuous_norm_rgrad_of_two hw
  have hgi : Integrable (fun y ↦ ‖rgrad (E := 𝔼 n) w y‖) μ := integrable_norm_rgrad_of_two hw hwc
  have hwq : Continuous fun x ↦ w x ^ q := hw.continuous.rpow_const fun x ↦ Or.inr hq0.le
  have hwqs : HasCompactSupport fun x ↦ w x ^ q := hwc.mono' fun x hx ↦ by
    by_contra h; apply hx; show w x ^ q = 0
    rw [image_eq_zero_of_notMem_tsupport h, Real.zero_rpow hq0.ne']
  have hwqi : Integrable (fun x ↦ w x ^ q) μ := hwq.integrable_of_hasCompactSupport hwqs
  set W := ∫ x, w x ∂μ with hWd
  set G := ∫ x, ‖rgrad (E := 𝔼 n) w x‖ ∂μ with hGd
  have hW0 : 0 ≤ W := integral_nonneg hw0
  have hG0 : 0 ≤ G := integral_nonneg fun _ ↦ norm_nonneg _
  have hC0 := sobConst_nonneg n
  -- the case `∫ w = 0`
  rcases hW0.eq_or_lt with hWz | hWpos
  · have hae : w =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg (fun x ↦ hw0 x) hwi).1 hWz.symm
    have h0 : ∫ x, w x ^ q ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with x hx
      rw [hx, Pi.zero_apply, Real.zero_rpow hq0.ne']
    rw [h0, zero_div, Real.zero_rpow (by positivity)]
    exact mul_nonneg hC0 (div_nonneg (by positivity) hV0.le)
  set t₀ := W / V with ht₀
  have ht₀0 : 0 < t₀ := div_pos hWpos hV0
  obtain ⟨Cw, hCw⟩ := hw.continuous.bounded_above_of_compact_support hwc
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (Cw / t₀) (one_lt_two : (1 : ℝ) < 2)
  have hwN : ∀ x, w x ≤ t₀ * 2 ^ N := fun x ↦ by
    have h1 := hCw x
    rw [Real.norm_eq_abs] at h1
    have h2 : Cw < t₀ * 2 ^ N := by rwa [div_lt_iff₀ ht₀0, mul_comm] at hN
    linarith [le_abs_self (w x)]
  -- level sets
  set Ω : ℕ → Set M := fun k ↦ {x | t₀ * 2 ^ k < w x} with hΩd
  have hΩm : ∀ k, MeasurableSet (Ω k) := fun k ↦
    measurableSet_lt measurable_const hw.continuous.measurable
  have hΩB : ∀ k, Ω k ⊆ B := fun k x hx ↦ hwB (subset_tsupport _ (by
    have : 0 < w x := lt_trans (by positivity) hx
    exact this.ne'))
  have hΩfin : ∀ k, μ (Ω k) ≠ ⊤ := fun k ↦ ne_top_of_le_ne_top hBfin (measure_mono (hΩB k))
  set m : ℕ → ℝ := fun k ↦ μ.real (Ω k) / V with hmd
  have hm0 : ∀ k, 0 ≤ m k := fun k ↦ div_nonneg ENNReal.toReal_nonneg hV0.le
  have hm1 : ∀ k, m k ≤ 1 := fun k ↦ by
    rw [hmd, div_le_one hV0]; exact measureReal_mono (hΩB k) hBfin
  have hind : ∀ (s : Set M) (c : ℝ), MeasurableSet s → μ s ≠ ⊤ →
      Integrable (s.indicator fun _ ↦ c) μ := fun s c hs hsf ↦
    (integrableOn_const hsf).integrable_indicator hs
  -- the gradient pieces `I_k`
  set ind : ℕ → M → ℝ := fun k x ↦
    if t₀ * 2 ^ k ≤ w x ∧ w x ≤ t₀ * 2 ^ (k + 1) then 1 else 0 with hindd
  have hindm : ∀ k, Measurable (ind k) := fun k ↦
    Measurable.ite ((measurableSet_le measurable_const hw.continuous.measurable).inter
      (measurableSet_le hw.continuous.measurable measurable_const)) measurable_const
      measurable_const
  have hind01 : ∀ k x, 0 ≤ ind k x ∧ ind k x ≤ 1 := fun k x ↦ by
    simp only [hindd]; split_ifs <;> norm_num
  have hIi : ∀ k, Integrable (fun x ↦ ind k x * ‖rgrad (E := 𝔼 n) w x‖) μ := fun k ↦
    hgi.mono' ((hindm k).mul hgc.measurable).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hind01 k x).1 (norm_nonneg _))]
        exact mul_le_of_le_one_left (norm_nonneg _) (hind01 k x).2)
  set I : ℕ → ℝ := fun k ↦ (∫ x, ind k x * ‖rgrad (E := 𝔼 n) w x‖ ∂μ) / V with hId
  have hI0 : ∀ k, 0 ≤ I k := fun k ↦ div_nonneg (integral_nonneg fun x ↦
    mul_nonneg (hind01 k x).1 (norm_nonneg _)) hV0.le
  -- Faber–Krahn on each truncation
  have hstep : ∀ k, t₀ * 2 ^ k * m (k + 1) ≤
      K * m k ^ (1 / ν) * (R * stBound * I k + t₀ * 2 ^ k * m k) := by
    intro k
    set t := t₀ * 2 ^ k with ht
    have ht0 : 0 < t := by positivity
    have h2t : 2 * t = t₀ * 2 ^ (k + 1) := by rw [ht, pow_succ]; ring
    set φ : M → ℝ := fun x ↦ truncLevel t (w x) with hφ
    have hφs : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) 2 φ :=
      ((contDiff_truncLevel t).of_le (by simp)).comp_contMDiff hw
    have hφ0 : ∀ x, 0 ≤ φ x := fun x ↦ truncLevel_nonneg ht0.le _
    have hφΩ : ∀ x ∉ Ω k, φ x = 0 := fun x hx ↦ truncLevel_eq_zero ht0 (not_lt.1 hx)
    have hφc : HasCompactSupport φ := hwc.mono' fun x hx ↦ by
      by_contra h
      apply hx
      exact truncLevel_eq_zero ht0 (by rw [image_eq_zero_of_notMem_tsupport h]; exact ht0.le)
    have hfk : ∫ x, φ x ∂μ ≤ K * m k ^ (1 / ν) *
        (R * ∫ x, ‖rgrad (E := 𝔼 n) φ x‖ ∂μ + ∫ x, φ x ∂μ) :=
      integral_le_fk hn hk hRic hμ hR hkR hφs hφ0 hφc (hΩm k) (hΩB k) hφΩ
    have hφi : Integrable φ μ := hφs.continuous.integrable_of_hasCompactSupport hφc
    have hlow : t * μ.real (Ω (k + 1)) ≤ ∫ x, φ x ∂μ := by
      rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const _ (hΩm _)]
      refine integral_mono (hind _ _ (hΩm _) (hΩfin _)) hφi fun x ↦ ?_
      by_cases hx : x ∈ Ω (k + 1)
      · rw [indicator_of_mem hx]
        refine le_of_eq (truncLevel_eq_self ht0 ?_).symm
        have : t₀ * 2 ^ (k + 1) < w x := hx
        linarith
      · rw [indicator_of_notMem hx]; exact hφ0 x
    have hup : ∫ x, φ x ∂μ ≤ t * μ.real (Ω k) := by
      rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const _ (hΩm _)]
      refine integral_mono hφi (hind _ _ (hΩm _) (hΩfin _)) fun x ↦ ?_
      by_cases hx : x ∈ Ω k
      · rw [indicator_of_mem hx]; exact truncLevel_le ht0.le _
      · rw [indicator_of_notMem hx, hφΩ x hx]
    have hgrad : ∫ x, ‖rgrad (E := 𝔼 n) φ x‖ ∂μ ≤ stBound * (I k * V) := by
      have e : I k * V = ∫ x, ind k x * ‖rgrad (E := 𝔼 n) w x‖ ∂μ := by
        rw [hId]; field_simp
      rw [e, ← integral_const_mul]
      refine integral_mono (integrable_norm_rgrad_of_two hφs hφc) ((hIi k).const_mul _)
        fun x ↦ ?_
      have h := norm_rgrad_truncLevel_le hw ht0 x
      simp only [hindd, ← h2t]
      exact h
    have h1 : t * μ.real (Ω (k + 1)) ≤
        K * m k ^ (1 / ν) * (R * (stBound * (I k * V)) + t * μ.real (Ω k)) := by
      refine hlow.trans (hfk.trans ?_)
      have hmk : 0 ≤ m k ^ (1 / ν) := Real.rpow_nonneg (hm0 k) _
      gcongr
    have e1 : t * m (k + 1) = (t * μ.real (Ω (k + 1))) / V := by rw [hmd]; ring
    have e2 : K * m k ^ (1 / ν) * (R * stBound * I k + t * m k) =
        (K * m k ^ (1 / ν) * (R * (stBound * (I k * V)) + t * μ.real (Ω k))) / V := by
      rw [hmd]; field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right h1 hV0.le
  -- the sums over the levels
  have hsumI : ∑ k ∈ range N, I k ≤ 2 * (G / V) := by
    have e : ∑ k ∈ range N, I k =
        (∫ x, ∑ k ∈ range N, ind k x * ‖rgrad (E := 𝔼 n) w x‖ ∂μ) / V := by
      simp only [hId]
      rw [← sum_div, ← integral_finsetSum _ fun k _ ↦ hIi k]
    rw [e, mul_div_assoc', hGd, ← integral_const_mul]
    refine div_le_div_of_nonneg_right (integral_mono (integrable_finsetSum _ fun k _ ↦ hIi k)
      (hgi.const_mul 2) fun x ↦ ?_) hV0.le
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_indicator_le_two ht₀0 N (w x)) (norm_nonneg _)
  have hsumT : ∑ k ∈ range N, t₀ * 2 ^ k * m k ≤ 2 * t₀ := by
    have e : ∀ k, t₀ * 2 ^ k * m k =
        (∫ x, (Ω k).indicator (fun _ ↦ t₀ * 2 ^ k) x ∂μ) / V := fun k ↦ by
      rw [integral_indicator_const _ (hΩm k), smul_eq_mul, hmd]; ring
    rw [sum_congr rfl fun k _ ↦ e k, ← sum_div,
      ← integral_finsetSum _ fun k _ ↦ hind _ _ (hΩm k) (hΩfin k), ht₀, mul_div_assoc', hWd,
      ← integral_const_mul]
    refine div_le_div_of_nonneg_right (integral_mono (integrable_finsetSum _ fun k _ ↦
      hind _ _ (hΩm k) (hΩfin k)) (hwi.const_mul 2) fun x ↦ ?_) hV0.le
    have h := sum_mul_indicator_le_two_mul ht₀0 N (hw0 x)
    simpa only [Set.indicator_apply, hΩd, Set.mem_ofPred_eq] using h
  -- Maz'ya's iteration
  have hmaz := sum_rpow_mul_le_mazya (N := N) hν1 ht₀0 hm0 hI0 hK0
    (by positivity : 0 ≤ R * stBound) (fun k _ ↦ hstep k)
  have hqe : ν / (ν - 1) = q := rfl
  rw [hqe] at hmaz
  -- the layer-cake bound
  set Ω₀ : Set M := {x | 0 < w x} with hΩ₀d
  have hΩ₀m : MeasurableSet Ω₀ := measurableSet_lt measurable_const hw.continuous.measurable
  have hΩ₀B : Ω₀ ⊆ B := fun x hx ↦ hwB (subset_tsupport _ (ne_of_gt hx))
  have hΩ₀fin : μ Ω₀ ≠ ⊤ := ne_top_of_le_ne_top hBfin (measure_mono hΩ₀B)
  have hlayer : ∫ x, w x ^ q ∂μ ≤
      t₀ ^ q * V + ∑ k ∈ range N, (t₀ * 2 ^ (k + 1)) ^ q * μ.real (Ω k) := by
    have hpt : ∀ x, w x ^ q ≤ Ω₀.indicator (fun _ ↦ t₀ ^ q) x +
        ∑ k ∈ range N, (Ω k).indicator (fun _ ↦ (t₀ * 2 ^ (k + 1)) ^ q) x := by
      intro x
      have h := rpow_le_layer hq0 ht₀0 (hw0 x) (hwN x)
      simpa only [Set.indicator_apply, hΩd, hΩ₀d, Set.mem_ofPred_eq] using h
    have hint : Integrable (fun x ↦ Ω₀.indicator (fun _ ↦ t₀ ^ q) x +
        ∑ k ∈ range N, (Ω k).indicator (fun _ ↦ (t₀ * 2 ^ (k + 1)) ^ q) x) μ :=
      (hind _ _ hΩ₀m hΩ₀fin).add (integrable_finsetSum _ fun k _ ↦ hind _ _ (hΩm k) (hΩfin k))
    refine (integral_mono hwqi hint hpt).trans (le_of_eq_of_le
      (b := μ.real Ω₀ * t₀ ^ q + ∑ k ∈ range N, μ.real (Ω k) * (t₀ * 2 ^ (k + 1)) ^ q) ?_ ?_)
    · rw [integral_add (hind _ _ hΩ₀m hΩ₀fin)
        (integrable_finsetSum _ fun k _ ↦ hind _ _ (hΩm k) (hΩfin k)),
        integral_indicator_const _ hΩ₀m,
        integral_finsetSum _ fun k _ ↦ hind _ _ (hΩm k) (hΩfin k)]
      simp only [integral_indicator_const _ (hΩm _), smul_eq_mul]
    · have h1 : μ.real Ω₀ ≤ V := measureReal_mono hΩ₀B hBfin
      have h2 : 0 ≤ t₀ ^ q := Real.rpow_nonneg ht₀0.le _
      have h3 : μ.real Ω₀ * t₀ ^ q ≤ t₀ ^ q * V := by nlinarith
      have h4 : ∑ k ∈ range N, μ.real (Ω k) * (t₀ * 2 ^ (k + 1)) ^ q =
          ∑ k ∈ range N, (t₀ * 2 ^ (k + 1)) ^ q * μ.real (Ω k) :=
        sum_congr rfl fun k _ ↦ mul_comm _ _
      linarith
  -- combination
  set X := (R * G + W) / V with hX
  have hRG : 0 ≤ R * G := mul_nonneg hR.le hG0
  have ht₀X : t₀ ≤ X := by
    rw [ht₀, hX]; exact div_le_div_of_nonneg_right (by linarith) hV0.le
  have hX0 : 0 ≤ X := ht₀0.le.trans ht₀X
  have hJ : ∑ k ∈ range N, (R * stBound * I k + t₀ * 2 ^ k * m k) ≤
      2 * (stBound + 1) * X := by
    rw [sum_add_distrib, ← mul_sum]
    have key : R * stBound * (2 * (G / V)) + 2 * t₀ = (2 * R * stBound * G + 2 * W) / V := by
      rw [ht₀]; field_simp
    have key2 : 2 * (stBound + 1) * X = (2 * (stBound + 1) * (R * G + W)) / V := by
      rw [hX]; ring
    calc R * stBound * ∑ k ∈ range N, I k + ∑ k ∈ range N, t₀ * 2 ^ k * m k
        ≤ R * stBound * (2 * (G / V)) + 2 * t₀ := by
          have := mul_le_mul_of_nonneg_left hsumI (by positivity : 0 ≤ R * stBound)
          linarith
      _ = (2 * R * stBound * G + 2 * W) / V := key
      _ ≤ (2 * (stBound + 1) * (R * G + W)) / V := by
          refine div_le_div_of_nonneg_right ?_ hV0.le
          nlinarith [mul_nonneg hst hW0]
      _ = 2 * (stBound + 1) * X := key2.symm
  set A := 2 ^ (q + 2) * K * (stBound + 1) with hA
  have hA0 : 0 ≤ A := by positivity
  have h2q : (2 : ℝ) ^ (q + 2) = 2 ^ q * 4 := by
    rw [Real.rpow_add two_pos]; norm_num
  have hmaz' : ∑ k ∈ range (N + 1), (t₀ * 2 ^ k) ^ q * m k ≤ 2 * X ^ q + A ^ q * X ^ q := by
    refine hmaz.trans (add_le_add ?_ ?_)
    · have h1 : t₀ ^ q * m 0 ≤ t₀ ^ q := mul_le_of_le_one_right (Real.rpow_nonneg ht₀0.le _) (hm1 0)
      have h2 : t₀ ^ q ≤ X ^ q := Real.rpow_le_rpow ht₀0.le ht₀X hq0.le
      linarith
    · rw [← Real.mul_rpow hA0 hX0]
      refine Real.rpow_le_rpow (by positivity) ?_ hq0.le
      have h2q0 : (0 : ℝ) ≤ 2 ^ q := Real.rpow_nonneg (by norm_num) _
      calc 2 * (2 ^ q * K * ∑ k ∈ range N, (R * stBound * I k + t₀ * 2 ^ k * m k))
          ≤ 2 * (2 ^ q * K * (2 * (stBound + 1) * X)) := by gcongr
        _ = A * X := by rw [hA, h2q]; ring
  have hfinal : (∫ x, w x ^ q ∂μ) / V ≤ (1 + 2 ^ (q + 1) + 2 ^ q * A ^ q) * X ^ q := by
    have h1 : (∫ x, w x ^ q ∂μ) / V ≤
        t₀ ^ q + 2 ^ q * ∑ k ∈ range N, (t₀ * 2 ^ k) ^ q * m k := by
      have e : ∑ k ∈ range N, (t₀ * 2 ^ (k + 1)) ^ q * μ.real (Ω k) =
          V * (2 ^ q * ∑ k ∈ range N, (t₀ * 2 ^ k) ^ q * m k) := by
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [show t₀ * 2 ^ (k + 1) = 2 * (t₀ * 2 ^ k) by rw [pow_succ]; ring,
          Real.mul_rpow (by norm_num) (by positivity), hmd]
        field_simp
      rw [div_le_iff₀ hV0]
      calc ∫ x, w x ^ q ∂μ ≤ t₀ ^ q * V + V * (2 ^ q * ∑ k ∈ range N, (t₀ * 2 ^ k) ^ q * m k) := by
            rw [← e]; exact hlayer
        _ = _ := by ring
    have h2 : ∑ k ∈ range N, (t₀ * 2 ^ k) ^ q * m k ≤
        ∑ k ∈ range (N + 1), (t₀ * 2 ^ k) ^ q * m k := by
      rw [sum_range_succ]
      have := mul_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ t₀ * 2 ^ N) q) (hm0 N)
      linarith
    have h3 : t₀ ^ q ≤ X ^ q := Real.rpow_le_rpow ht₀0.le ht₀X hq0.le
    have h2q0 : (0 : ℝ) ≤ 2 ^ q := Real.rpow_nonneg (by norm_num) _
    have h2q1 : (2 : ℝ) ^ (q + 1) = 2 ^ q * 2 := by rw [Real.rpow_add two_pos, Real.rpow_one]
    calc (∫ x, w x ^ q ∂μ) / V ≤ t₀ ^ q + 2 ^ q * ∑ k ∈ range N, (t₀ * 2 ^ k) ^ q * m k := h1
      _ ≤ X ^ q + 2 ^ q * (2 * X ^ q + A ^ q * X ^ q) := by gcongr; exact h2.trans hmaz'
      _ = (1 + 2 ^ (q + 1) + 2 ^ q * A ^ q) * X ^ q := by rw [h2q1]; ring
  have hL0 : 0 ≤ (∫ x, w x ^ q ∂μ) / V :=
    div_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (hw0 x) _) hV0.le
  have hA' : 0 ≤ 1 + 2 ^ (q + 1) + 2 ^ q * A ^ q := by positivity
  calc ((∫ x, w x ^ q ∂μ) / V) ^ (1 / q)
      ≤ ((1 + 2 ^ (q + 1) + 2 ^ q * A ^ q) * X ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow hL0 hfinal (by positivity)
    _ = (1 + 2 ^ (q + 1) + 2 ^ q * A ^ q) ^ (1 / q) * X := by
        rw [Real.mul_rpow hA' (Real.rpow_nonneg hX0 _), ← Real.rpow_mul hX0,
          mul_one_div_cancel hq0.ne', Real.rpow_one]
    _ = sobConst n * X := rfl

/-- **Local Sobolev inequality** (`L²` form; supporting lemma): for `h` of class `C²` with compact
support in `B = B_R(p)`, `(|B|⁻¹ ∫ (h²)^q)^{1/q} ≤ C_S |B|⁻¹ (R² ∫ |∇h|² + 2 ∫ h²)`. -/
theorem integral_sq_rpow_le_sobolev (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {p : M} {R : ℝ} (hR : 0 < R) (hkR : -1 ≤ k * R ^ 2) {h : M → ℝ}
    (hh : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) 2 h) (hhc : HasCompactSupport h)
    (hhB : tsupport h ⊆ eball p (ENNReal.ofReal R)) :
    ((∫ x, (h x ^ 2) ^ sobExp n ∂μ) / μ.real (eball p (ENNReal.ofReal R))) ^ (1 / sobExp n) ≤
      sobConst n * ((R ^ 2 * ∫ x, ‖rgrad (E := 𝔼 n) h x‖ ^ 2 ∂μ + 2 * ∫ x, h x ^ 2 ∂μ) /
        μ.real (eball p (ENNReal.ofReal R))) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set w : M → ℝ := fun x ↦ h x ^ 2 with hwd
  have hw : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) 2 w := hh.pow 2
  have hsupp : Function.support w ⊆ tsupport h := fun x hx ↦
    subset_tsupport _ (fun h0 ↦ hx (by simp only [hwd, h0]; ring))
  have hwc : HasCompactSupport w := hhc.mono' hsupp
  have hwB : tsupport w ⊆ eball p (ENNReal.ofReal R) :=
    (closure_minimal hsupp (isClosed_tsupport _)).trans hhB
  have hS := integral_rpow_le_sobolev hn hk hRic hμ hR hkR hw (fun x ↦ sq_nonneg _) hwc hwB
  refine hS.trans ?_
  set V := μ.real (eball p (ENNReal.ofReal R)) with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hV0) (sobConst_nonneg n)
  -- `R |∇(h²)| ≤ h² + R² |∇h|²`
  have hgrad : ∀ y, R * ‖rgrad (E := 𝔼 n) w y‖ ≤ h y ^ 2 + R ^ 2 * ‖rgrad (E := 𝔼 n) h y‖ ^ 2 := by
    intro y
    have e : rgrad (E := 𝔼 n) w y = (2 * h y) • rgrad (E := 𝔼 n) h y := by
      have := rgrad_comp (E := 𝔼 n) (h := fun s : ℝ ↦ s ^ 2) (g := h) (y := y)
        (differentiableAt_pow 2) ((hh y).mdifferentiableAt (by norm_num))
      rw [show (fun z ↦ (fun s : ℝ ↦ s ^ 2) (h z)) = w from rfl] at this
      rw [this]
      congr 1
      simp
    rw [e, norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
    nlinarith [sq_nonneg (|h y| - R * ‖rgrad (E := 𝔼 n) h y‖), sq_abs (h y),
      norm_nonneg (rgrad (E := 𝔼 n) h y), abs_nonneg (h y)]
  have hgc := continuous_norm_rgrad_of_two hh
  have hgsupp : Function.support (fun y ↦ ‖rgrad (E := 𝔼 n) h y‖ ^ 2) ⊆ tsupport h := fun y hy ↦ by
    by_contra hc
    exact hy (by simp only [norm_rgrad_eq_zero_of_notMem_tsupport hc]; ring)
  have hg2i : Integrable (fun y ↦ ‖rgrad (E := 𝔼 n) h y‖ ^ 2) μ :=
    (hgc.pow 2).integrable_of_hasCompactSupport (hhc.mono' hgsupp)
  have hwi : Integrable w μ := hw.continuous.integrable_of_hasCompactSupport hwc
  have hgwi : Integrable (fun y ↦ ‖rgrad (E := 𝔼 n) w y‖) μ := integrable_norm_rgrad_of_two hw hwc
  have h1 : R * ∫ x, ‖rgrad (E := 𝔼 n) w x‖ ∂μ ≤
      ∫ x, h x ^ 2 ∂μ + R ^ 2 * ∫ x, ‖rgrad (E := 𝔼 n) h x‖ ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hwi (hg2i.const_mul _)]
    exact integral_mono (hgwi.const_mul _) (hwi.add (hg2i.const_mul _)) hgrad
  have : ∫ x, w x ∂μ = ∫ x, h x ^ 2 ∂μ := rfl
  linarith

end Sobolev

end RicciGeometry
