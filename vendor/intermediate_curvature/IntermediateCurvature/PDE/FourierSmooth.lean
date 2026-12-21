module

public import IntermediateCurvature.PDE.WeakDeriv
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Smoothness criterion: `W^{∞,1}_loc ⊆ C^∞` (P3, milestones R1–R2)

**R1** (`exists_contDiff_ae_eq_of_memWLoc_univ`). If `w : V → ℝ` vanishes a.e. off a compact set and
has integrable weak derivatives of every order (`∀ k, MemWLoc univ 1 k w`), then `w` agrees a.e.
with a `C^∞` function.

Proof. Testing the weak derivative identity with `χ(x) e^{-2πi⟪x,ξ⟫}` (`χ = 1` near the support)
gives `𝓕(∂_v w)(ξ) = 2πi⟪v,ξ⟫ 𝓕w(ξ)` (`fourier_eq_of_hasWeakLineDerivOn`), so by
`‖𝓕 g‖_∞ ≤ ‖g‖_1`, `|⟪v,ξ⟫|^k ‖𝓕w(ξ)‖` is bounded for all `k, v`, hence `‖ξ‖^N ‖𝓕w(ξ)‖` is bounded
for all `N` and `‖ξ‖^n ‖𝓕w(ξ)‖` is integrable for all `n`. Then `𝓕⁻(𝓕w)` is `C^∞`
(`Real.contDiff_fourier`), and the duality `∫ 𝓕⁻F · φ = ∫ F · 𝓕⁻φ` together with Fourier inversion
for test functions shows `w = 𝓕⁻(𝓕w)` a.e.

**R2** (`exists_contDiffOn_ae_eq_of_memWLoc`). If `Ω` is open and `u ∈ W^{k,1}_loc(Ω)` for every `k`,
then `u` agrees a.e. on `Ω` with a function that is `C^∞` on `Ω`: apply R1 to `χ u` for bumps `χ`
(Leibniz rule), and glue the local smooth representatives (two continuous functions that agree
a.e. on an open set agree there; countable subcover).
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Function Metric
open scoped Topology ContDiff RealInnerProductSpace ENNReal FourierTransform Real

namespace IntermediateCurvature.PDE

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The weak-derivative identity holds for complex-valued smooth compactly supported test
functions. -/
theorem HasWeakLineDerivOn.integral_complex_eq {u g : V → ℝ} {v : V}
    (h : HasWeakLineDerivOn univ u v g) {ψ : V → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    ∫ x, (u x : ℂ) * fderiv ℝ ψ x v = -∫ x, (g x : ℂ) * ψ x := by
  set a : V → ℝ := fun x ↦ (ψ x).re with ha_def
  set b : V → ℝ := fun x ↦ (ψ x).im with hb_def
  have hψd : ∀ x, DifferentiableAt ℝ ψ x := fun x ↦ hψ.differentiable (by simp) x
  have ha : IsTestFunctionOn univ a :=
    ⟨by simpa [a, Function.comp_def] using Complex.reCLM.contDiff.comp hψ,
      hψc.comp_left Complex.zero_re, subset_univ _⟩
  have hb : IsTestFunctionOn univ b :=
    ⟨by simpa [b, Function.comp_def] using Complex.imCLM.contDiff.comp hψ,
      hψc.comp_left Complex.zero_im, subset_univ _⟩
  have hda : ∀ x, fderiv ℝ a x v = (fderiv ℝ ψ x v).re := fun x ↦ by
    have := (Complex.reCLM.hasFDerivAt.comp x (hψd x).hasFDerivAt).fderiv
    rw [show a = Complex.reCLM ∘ ψ from funext fun y ↦ (Complex.reCLM_apply _).symm, this]
    simp
  have hdb : ∀ x, fderiv ℝ b x v = (fderiv ℝ ψ x v).im := fun x ↦ by
    have := (Complex.imCLM.hasFDerivAt.comp x (hψd x).hasFDerivAt).fderiv
    rw [show b = Complex.imCLM ∘ ψ from funext fun y ↦ (Complex.imCLM_apply _).symm, this]
    simp
  have key1 : ∀ x, (u x : ℂ) * fderiv ℝ ψ x v =
      ((u x * fderiv ℝ a x v : ℝ) : ℂ) + ((u x * fderiv ℝ b x v : ℝ) : ℂ) * Complex.I := by
    intro x
    rw [hda, hdb]
    conv_lhs => rw [← Complex.re_add_im (fderiv ℝ ψ x v)]
    push_cast
    ring
  have key2 : ∀ x, (g x : ℂ) * ψ x =
      ((g x * a x : ℝ) : ℂ) + ((g x * b x : ℝ) : ℂ) * Complex.I := by
    intro x
    conv_lhs => rw [← Complex.re_add_im (ψ x)]
    simp only [a, b]
    push_cast
    ring
  have i1 := (ha.fderiv_apply v).integrable_mul h.1
  have i2 := (hb.fderiv_apply v).integrable_mul h.1
  have j1 := ha.integrable_mul h.2.1
  have j2 := hb.integrable_mul h.2.1
  simp_rw [key1, key2]
  rw [integral_add i1.ofReal (i2.ofReal.mul_const _), integral_add j1.ofReal (j2.ofReal.mul_const _),
    integral_mul_const, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
    integral_complex_ofReal, integral_complex_ofReal, h.2.2 a ha, h.2.2 b hb]
  push_cast
  ring

/-- The weak derivative of a function vanishing a.e. off a compact set vanishes a.e. off it. -/
theorem HasWeakLineDerivOn.ae_eq_zero_off_compact {K : Set V} (hK : IsCompact K) {w g : V → ℝ}
    {v : V} (h : HasWeakLineDerivOn univ w v g) (hwK : ∀ᵐ x, x ∉ K → w x = 0) :
    ∀ᵐ x, x ∉ K → g x = 0 :=
  h.ae_eq_zero_of_ae_eq_zero hK.isClosed.isOpen_compl (subset_univ _) hwK

theorem integrable_of_memLpLoc_of_ae_zero {K : Set V} (hK : IsCompact K) {w : V → ℝ}
    (hw : MemLpLoc univ 1 w) (hwK : ∀ᵐ x, x ∉ K → w x = 0) : Integrable w :=
  IntegrableOn.integrable_of_ae_notMem_eq_zero (memLp_one_iff_integrable.1 (hw K (subset_univ _) hK))
    hwK

/-- **Fourier transform of a weak derivative**: `𝓕(∂_v w)(ξ) = 2πi⟪v,ξ⟫ 𝓕w(ξ)`. -/
theorem fourier_eq_of_hasWeakLineDerivOn {K : Set V} (hK : IsCompact K) {w g : V → ℝ} {v : V}
    (h : HasWeakLineDerivOn univ w v g) (hwK : ∀ᵐ x, x ∉ K → w x = 0)
    (hgK : ∀ᵐ x, x ∉ K → g x = 0) (ξ : V) :
    𝓕 (fun x ↦ (g x : ℂ)) ξ =
      (((2 * π * ⟪v, ξ⟫ : ℝ) : ℂ) * Complex.I) * 𝓕 (fun x ↦ (w x : ℂ)) ξ := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : V)
  let c : ContDiffBump (0 : V) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  have hKU : K ⊆ ball (0 : V) (|R| + 1) := fun x hx ↦ by
    have := hR hx
    rw [mem_closedBall, dist_zero_right] at this
    rw [mem_ball, dist_zero_right]
    linarith [le_abs_self R]
  have hc1 : ∀ y ∈ ball (0 : V) (|R| + 1), c y = 1 := fun y hy ↦
    c.one_of_mem_closedBall (ball_subset_closedBall hy)
  -- the exponent as a continuous linear map
  let N : V →L[ℝ] ℂ := ((ContinuousLinearMap.mul ℝ ℂ).flip Complex.I).comp
    (Complex.ofRealCLM.comp ((-2 * π) • innerSL ℝ ξ))
  have hN : ∀ x, N x = ((-2 * π * ⟪x, ξ⟫ : ℝ) : ℂ) * Complex.I := fun x ↦ by
    simp [N, real_inner_comm]
    ring
  let e : V → ℂ := fun x ↦ Complex.exp (N x)
  have he : ∀ x, HasFDerivAt e (Complex.exp (N x) • N) x := fun x ↦ N.hasFDerivAt.cexp
  let ψ : V → ℂ := fun x ↦ (c x : ℂ) * e x
  have hψ : ContDiff ℝ ∞ ψ :=
    (Complex.ofRealCLM.contDiff.comp c.contDiff).mul (Complex.contDiff_exp.comp N.contDiff)
  have hψc : HasCompactSupport ψ := (c.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  have hψU : ∀ x ∈ ball (0 : V) (|R| + 1), fderiv ℝ ψ x v = Complex.exp (N x) * N v := by
    intro x hx
    have hev : ψ =ᶠ[𝓝 x] e := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      simp [ψ, hc1 y hy]
    rw [hev.fderiv_eq, (he x).fderiv]
    simp
  have hfour : ∀ f : V → ℝ, 𝓕 (fun x ↦ (f x : ℂ)) ξ = ∫ x, e x * (f x : ℂ) := fun f ↦ by
    rw [Real.fourier_eq']
    simp [e, hN]
  have e1 := h.integral_complex_eq hψ hψc
  have hL : ∫ x, (w x : ℂ) * fderiv ℝ ψ x v = N v * 𝓕 (fun x ↦ (w x : ℂ)) ξ := by
    rw [hfour, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hwK] with x hx
    by_cases hxK : x ∈ K
    · rw [hψU x (hKU hxK)]
      ring
    · simp [hx hxK]
  have hR' : ∫ x, (g x : ℂ) * ψ x = 𝓕 (fun x ↦ (g x : ℂ)) ξ := by
    rw [hfour]
    refine integral_congr_ae ?_
    filter_upwards [hgK] with x hx
    by_cases hxK : x ∈ K
    · simp [ψ, hc1 x (hKU hxK), mul_comm]
    · simp [hx hxK]
  rw [hL, hR'] at e1
  have : 𝓕 (fun x ↦ (g x : ℂ)) ξ = -N v * 𝓕 (fun x ↦ (w x : ℂ)) ξ := by
    rw [neg_mul, e1, neg_neg]
  rw [this, hN, real_inner_comm]
  push_cast
  ring

/-- Polynomial decay in each direction of the Fourier transform of a compactly supported
`W^{k,1}` function. -/
theorem exists_bound_inner_pow_mul_fourier {K : Set V} (hK : IsCompact K) :
    ∀ (k : ℕ) {w : V → ℝ}, MemWLoc univ 1 k w → (∀ᵐ x, x ∉ K → w x = 0) → ∀ v : V,
      ∃ C, ∀ ξ, |⟪v, ξ⟫| ^ k * ‖𝓕 (fun x ↦ (w x : ℂ)) ξ‖ ≤ C
  | 0, w, _, _, _ => ⟨∫ x, ‖(w x : ℂ)‖, fun ξ ↦ by
      simpa using Real.norm_fourier_le_integral_norm (fun x ↦ (w x : ℂ)) ξ⟩
  | k + 1, w, hw, hwK, v => by
      obtain ⟨g, hg, hgk⟩ := hw.2 v
      have hgK := hg.ae_eq_zero_off_compact hK hwK
      obtain ⟨C, hC⟩ := exists_bound_inner_pow_mul_fourier hK k hgk hgK v
      refine ⟨C / (2 * π), fun ξ ↦ ?_⟩
      have hF := fourier_eq_of_hasWeakLineDerivOn hK hg hwK hgK ξ
      have hn : ‖𝓕 (fun x ↦ (g x : ℂ)) ξ‖ =
          2 * π * |⟪v, ξ⟫| * ‖𝓕 (fun x ↦ (w x : ℂ)) ξ‖ := by
        rw [hF]
        simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_two, abs_of_pos Real.pi_pos]
      rw [le_div_iff₀ (by positivity)]
      calc |⟪v, ξ⟫| ^ (k + 1) * ‖𝓕 (fun x ↦ (w x : ℂ)) ξ‖ * (2 * π)
          = |⟪v, ξ⟫| ^ k * ‖𝓕 (fun x ↦ (g x : ℂ)) ξ‖ := by rw [hn]; ring
        _ ≤ C := hC ξ

/-- Rapid decay of the Fourier transform of a compactly supported `W^{∞,1}` function. -/
theorem exists_bound_norm_pow_mul_fourier {K : Set V} (hK : IsCompact K) {w : V → ℝ}
    (hw : ∀ k, MemWLoc univ 1 k w) (hwK : ∀ᵐ x, x ∉ K → w x = 0) (N : ℕ) :
    ∃ C, ∀ ξ : V, ‖ξ‖ ^ N * ‖𝓕 (fun x ↦ (w x : ℂ)) ξ‖ ≤ C := by
  set d : ℕ := Module.finrank ℝ V
  obtain ⟨b, -⟩ : ∃ b : OrthonormalBasis (Fin d) ℝ V, True := ⟨stdOrthonormalBasis ℝ V, trivial⟩
  have hb : ∀ i, ∃ C, ∀ ξ, |⟪b i, ξ⟫| ^ N * ‖𝓕 (fun x ↦ (w x : ℂ)) ξ‖ ≤ C :=
    fun i ↦ exists_bound_inner_pow_mul_fourier hK N (hw N) hwK (b i)
  choose C hC using hb
  obtain ⟨C₀, hC₀⟩ := exists_bound_inner_pow_mul_fourier hK 0 (hw 0) hwK 0
  refine ⟨(d : ℝ) ^ N * ∑ i, C i + C₀, fun ξ ↦ ?_⟩
  have hF0 : ∀ ξ, ‖𝓕 (fun x ↦ (w x : ℂ)) ξ‖ ≤ C₀ := fun ξ ↦ by simpa using hC₀ ξ
  have hC₀' : 0 ≤ C₀ := (norm_nonneg _).trans (hF0 0)
  have hCi : ∀ i, 0 ≤ C i := fun i ↦
    (by positivity : (0 : ℝ) ≤ |⟪b i, 0⟫| ^ N * ‖𝓕 (fun x ↦ (w x : ℂ)) 0‖).trans (hC i 0)
  have hsum : 0 ≤ (d : ℝ) ^ N * ∑ i, C i :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hCi i)
  rcases isEmpty_or_nonempty (Fin d) with hι | hι
  · have hξ : ξ = 0 := by rw [← b.sum_repr' ξ]; simp
    subst hξ
    calc ‖(0 : V)‖ ^ N * ‖𝓕 (fun x ↦ (w x : ℂ)) 0‖ ≤ 1 * ‖𝓕 (fun x ↦ (w x : ℂ)) 0‖ := by
          gcongr
          exact pow_le_one₀ (norm_nonneg _) (by simp)
      _ ≤ C₀ := by rw [one_mul]; exact hF0 0
      _ ≤ _ := le_add_of_nonneg_left hsum
  · obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |⟪b i, ξ⟫|)
      Finset.univ_nonempty
    have hnorm : ‖ξ‖ ≤ d * |⟪b j, ξ⟫| := by
      calc ‖ξ‖ = ‖∑ i, ⟪b i, ξ⟫ • b i‖ := by rw [b.sum_repr']
        _ ≤ ∑ i, ‖⟪b i, ξ⟫ • b i‖ := norm_sum_le _ _
        _ = ∑ i, |⟪b i, ξ⟫| := by simp [norm_smul, b.orthonormal.1]
        _ ≤ ∑ _i : Fin d, |⟪b j, ξ⟫| := Finset.sum_le_sum fun i _ ↦ hj i (Finset.mem_univ _)
        _ = d * |⟪b j, ξ⟫| := by simp
    calc ‖ξ‖ ^ N * ‖𝓕 (fun x ↦ (w x : ℂ)) ξ‖
        ≤ (d * |⟪b j, ξ⟫|) ^ N * ‖𝓕 (fun x ↦ (w x : ℂ)) ξ‖ := by gcongr
      _ = (d : ℝ) ^ N * (|⟪b j, ξ⟫| ^ N * ‖𝓕 (fun x ↦ (w x : ℂ)) ξ‖) := by ring
      _ ≤ (d : ℝ) ^ N * C j := by gcongr; exact hC j ξ
      _ ≤ (d : ℝ) ^ N * ∑ i, C i := by
          gcongr; exact Finset.single_le_sum (fun i _ ↦ hCi i) (Finset.mem_univ j)
      _ ≤ _ := le_add_of_nonneg_right hC₀'

theorem one_add_pow_le (t : ℝ) (ht : 0 ≤ t) (m : ℕ) : (1 + t) ^ m ≤ 2 ^ m * (1 + t ^ m) := by
  rcases le_total t 1 with h | h
  · calc (1 + t) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
      _ ≤ 2 ^ m * (1 + t ^ m) := le_mul_of_one_le_right (by positivity)
          (le_add_of_nonneg_right (by positivity))
  · calc (1 + t) ^ m ≤ (2 * t) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
      _ = 2 ^ m * t ^ m := by ring
      _ ≤ 2 ^ m * (1 + t ^ m) := by gcongr; linarith

theorem continuous_fourier_ofReal {w : V → ℝ} (hwi : Integrable w) :
    Continuous (𝓕 (fun x ↦ (w x : ℂ))) :=
  (Real.contDiff_fourier (N := 0) fun n hn ↦ by
    obtain rfl : n = 0 := by exact_mod_cast nonpos_iff_eq_zero.1 hn
    simpa using (hwi.ofReal (𝕜 := ℂ)).norm).continuous

/-- All moments of the Fourier transform of a compactly supported `W^{∞,1}` function are
integrable. -/
theorem integrable_norm_pow_mul_fourier {K : Set V} (hK : IsCompact K) {w : V → ℝ}
    (hw : ∀ k, MemWLoc univ 1 k w) (hwK : ∀ᵐ x, x ∉ K → w x = 0) (n : ℕ) :
    Integrable (fun ξ : V ↦ ‖ξ‖ ^ n * ‖𝓕 (fun x ↦ (w x : ℂ)) ξ‖) := by
  set d : ℕ := Module.finrank ℝ V
  have hwi : Integrable w := integrable_of_memLpLoc_of_ae_zero hK (hw 0).memLpLoc hwK
  have hcont := continuous_fourier_ofReal hwi
  obtain ⟨C₀, hC₀⟩ := exists_bound_norm_pow_mul_fourier hK hw hwK 0
  obtain ⟨C₁, hC₁⟩ := exists_bound_norm_pow_mul_fourier hK hw hwK (n + (d + 1))
  have hint := (integrable_one_add_norm (E := V) (μ := volume) (r := (d : ℝ) + 1)
    (by simp [d])).const_mul (2 ^ (n + (d + 1)) * (C₀ + C₁))
  refine hint.mono' ((continuous_norm.pow n).mul hcont.norm).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ ?_)
  set t := ‖ξ‖
  set F := ‖𝓕 (fun x ↦ (w x : ℂ)) ξ‖
  have ht : 0 ≤ t := norm_nonneg _
  have hF : 0 ≤ F := norm_nonneg _
  have h0 : F ≤ C₀ := by simpa using hC₀ ξ
  have h1 : t ^ (n + (d + 1)) * F ≤ C₁ := hC₁ ξ
  have hpos : 0 < (1 + t) ^ (d + 1) := by positivity
  have hrpow : (1 + t) ^ (-((d : ℝ) + 1)) = ((1 + t) ^ (d + 1))⁻¹ := by
    rw [Real.rpow_neg (by positivity), show ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hrpow, ← div_eq_mul_inv,
    le_div_iff₀ hpos]
  calc t ^ n * F * (1 + t) ^ (d + 1) ≤ (1 + t) ^ n * F * (1 + t) ^ (d + 1) := by
        gcongr; linarith
    _ = (1 + t) ^ (n + (d + 1)) * F := by ring
    _ ≤ 2 ^ (n + (d + 1)) * (1 + t ^ (n + (d + 1))) * F := by
        gcongr; exact one_add_pow_le t ht _
    _ = 2 ^ (n + (d + 1)) * (F + t ^ (n + (d + 1)) * F) := by ring
    _ ≤ 2 ^ (n + (d + 1)) * (C₀ + C₁) := by gcongr

theorem integrable_fourier_of_memWLoc {K : Set V} (hK : IsCompact K) {w : V → ℝ}
    (hw : ∀ k, MemWLoc univ 1 k w) (hwK : ∀ᵐ x, x ∉ K → w x = 0) :
    Integrable (𝓕 (fun x ↦ (w x : ℂ))) := by
  have hwi : Integrable w := integrable_of_memLpLoc_of_ae_zero hK (hw 0).memLpLoc hwK
  refine (integrable_norm_iff (continuous_fourier_ofReal hwi).aestronglyMeasurable).1 ?_
  simpa using integrable_norm_pow_mul_fourier hK hw hwK 0

/-- **R1**: a compactly supported function with integrable weak derivatives of all orders is a.e.
equal to a `C^∞` function. -/
theorem exists_contDiff_ae_eq_of_memWLoc_univ {K : Set V} (hK : IsCompact K) {w : V → ℝ}
    (hw : ∀ k, MemWLoc univ 1 k w) (hwK : ∀ᵐ x, x ∉ K → w x = 0) :
    ∃ f : V → ℝ, ContDiff ℝ ∞ f ∧ w =ᵐ[volume] f := by
  have hwi : Integrable w := integrable_of_memLpLoc_of_ae_zero hK (hw 0).memLpLoc hwK
  set F := 𝓕 (fun x ↦ (w x : ℂ)) with hF_def
  have hFm := integrable_norm_pow_mul_fourier hK hw hwK
  have hF : Integrable F := integrable_fourier_of_memWLoc hK hw hwK
  set h : V → ℂ := 𝓕⁻ F with hh_def
  have hsmooth : ContDiff ℝ ∞ h := by
    rw [hh_def, Real.fourierInv_eq_fourier_comp_neg]
    exact Real.contDiff_fourier fun n _ ↦ by simpa [norm_neg] using (hFm n).comp_neg
  have hflip : (-innerₗ V).flip = -innerₗ V := by
    ext x y; simp [real_inner_comm]
  have hflip' : (innerₗ V).flip = innerₗ V := by
    ext x y; simp
  have hLc : Continuous fun p : V × V ↦ (-innerₗ V) p.1 p.2 :=
    (continuous_fst.inner continuous_snd).neg.congr fun p ↦ by simp
  have hLc' : Continuous fun p : V × V ↦ (innerₗ V) p.1 p.2 :=
    (continuous_fst.inner continuous_snd).congr fun p ↦ by simp
  have hae : (fun x ↦ (w x : ℂ)) =ᵐ[volume] h := by
    refine ae_eq_of_integral_contDiff_smul_eq hwi.ofReal.locallyIntegrable
      hsmooth.continuous.locallyIntegrable fun φ hφ hφc ↦ ?_
    set φ' : V → ℂ := fun x ↦ (φ x : ℂ)
    have hφW : ∀ k, MemWLoc univ 1 k φ := fun k ↦ memWLoc_of_contDiff_hasCompactSupport hφ hφc
    have hφK : ∀ᵐ x, x ∉ tsupport φ → φ x = 0 :=
      Eventually.of_forall fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
    have hFφ : Integrable (𝓕 φ') := integrable_fourier_of_memWLoc hφc hφW hφK
    have hφi : Integrable φ' := (hφ.continuous.integrable_of_hasCompactSupport hφc).ofReal
    have hFφinv : Integrable (𝓕⁻ φ') := by
      have : 𝓕⁻ φ' = fun ξ ↦ 𝓕 φ' (-ξ) := funext fun ξ ↦ Real.fourierInv_eq_fourier_neg φ' ξ
      rw [this]
      exact hFφ.comp_neg
    have s1 := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
      (μ := volume) (ν := volume) (L := -innerₗ V) Real.continuous_fourierChar hLc hF hφi
    rw [hflip] at s1
    have s2 := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
      (μ := volume) (ν := volume) (L := innerₗ V) Real.continuous_fourierChar hLc' hwi.ofReal
      hFφinv
    rw [hflip'] at s2
    have s3 : 𝓕 (𝓕⁻ φ') = φ' :=
      Continuous.fourier_fourierInv_eq (by fun_prop) hφi hFφ
    calc ∫ x, φ x • (w x : ℂ) = ∫ x, (w x : ℂ) • 𝓕 (𝓕⁻ φ') x := by
          rw [s3]; congr 1; ext x; simp [φ', Complex.real_smul, mul_comm]
      _ = ∫ ξ, F ξ • 𝓕⁻ φ' ξ := s2.symm
      _ = ∫ ξ, h ξ • φ' ξ := s1.symm
      _ = ∫ x, φ x • h x := by congr 1; ext x; simp [φ', Complex.real_smul, mul_comm]
  refine ⟨fun x ↦ (h x).re, ?_, ?_⟩
  · simpa [Function.comp_def] using Complex.reCLM.contDiff.comp hsmooth
  · filter_upwards [hae] with x hx
    rw [← hx, Complex.ofReal_re]

/-- **R2**: if `u ∈ W^{k,1}_loc(Ω)` for all `k`, then `u` agrees a.e. on `Ω` with a function that
is `C^∞` on `Ω`. -/
theorem exists_contDiffOn_ae_eq_of_memWLoc {Ω : Set V} (hΩ : IsOpen Ω) {u : V → ℝ}
    (hu : ∀ k, MemWLoc Ω 1 k u) :
    ∃ ũ : V → ℝ, ContDiffOn ℝ ∞ ũ Ω ∧ ∀ᵐ x, x ∈ Ω → ũ x = u x := by
  have loc : ∀ x ∈ Ω, ∃ U : Set V, ∃ f : V → ℝ, IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧
      ContDiff ℝ ∞ f ∧ ∀ᵐ y, y ∈ U → f y = u y := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ x hx
    let c : ContDiffBump x := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
    have hχ : IsTestFunctionOn Ω c := ⟨c.contDiff, c.hasCompactSupport, by
      rw [c.tsupport_eq]
      exact (closedBall_subset_ball (by simp [c]; linarith)).trans hball⟩
    have hw : ∀ k, MemWLoc univ 1 k (fun y ↦ c y * u y) :=
      fun k ↦ (hu k).mul_testFunction hΩ hχ
    have hwK : ∀ᵐ y, y ∉ tsupport c → c y * u y = 0 :=
      Eventually.of_forall fun y hy ↦ by rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    obtain ⟨f, hf, hfae⟩ := exists_contDiff_ae_eq_of_memWLoc_univ c.hasCompactSupport hw hwK
    refine ⟨ball x (ε / 4), f, isOpen_ball, mem_ball_self (by positivity),
      (ball_subset_ball (by linarith)).trans hball, hf, ?_⟩
    filter_upwards [hfae] with y hy hyU
    rw [← hy, c.one_of_mem_closedBall (ball_subset_closedBall hyU), one_mul]
  choose! U f hUo hxU hUΩ hf hfu using loc
  have cons : ∀ x ∈ Ω, ∀ y ∈ Ω, EqOn (f x) (f y) (U x ∩ U y) := by
    intro x hx y hy
    have hUo' := (hUo x hx).inter (hUo y hy)
    have hae : f x =ᵐ[volume.restrict (U x ∩ U y)] f y := by
      rw [EventuallyEq, ae_restrict_iff' hUo'.measurableSet]
      filter_upwards [hfu x hx, hfu y hy] with z h1 h2 hz
      rw [h1 hz.1, h2 hz.2]
    exact Measure.eqOn_open_of_ae_eq hae hUo' (hf x hx).continuous.continuousOn
      (hf y hy).continuous.continuousOn
  refine ⟨fun z ↦ f z z, ?_, ?_⟩
  · intro x hx
    have hev : (fun z ↦ f z z) =ᶠ[𝓝 x] f x := by
      filter_upwards [(hUo x hx).mem_nhds (hxU x hx)] with z hz
      exact cons z (hUΩ x hx hz) x hx ⟨hxU z (hUΩ x hx hz), hz⟩
    exact ((hf x hx).contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  · obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x : Ω ↦ U x)
      (fun x ↦ hUo x x.2)
    have hcover : ∀ z ∈ Ω, ∃ x ∈ T, z ∈ U (x : V) := by
      intro z hz
      have : z ∈ ⋃ x : Ω, U x := mem_iUnion.2 ⟨⟨z, hz⟩, hxU z hz⟩
      rw [← hTU] at this
      simpa using this
    have hT : ∀ x ∈ T, ∀ᵐ z, z ∈ U (x : V) → f z z = u z := by
      intro x _
      filter_upwards [hfu x x.2] with z hz hzU
      rw [← hz hzU]
      exact cons z (hUΩ x x.2 hzU) x x.2 ⟨hxU z (hUΩ x x.2 hzU), hzU⟩
    have hall := (ae_ball_iff hTc).2 hT
    filter_upwards [hall] with z hz hzΩ
    obtain ⟨x, hxT, hzx⟩ := hcover z hzΩ
    exact hz x hxT hzx

/-- **R2** for `H^k_loc`: if `u ∈ H^k_loc(Ω)` for all `k`, then `u` has a `C^∞` representative. -/
theorem exists_contDiffOn_ae_eq_of_memWLoc_two {Ω : Set V} (hΩ : IsOpen Ω) {u : V → ℝ}
    (hu : ∀ k, MemWLoc Ω 2 k u) :
    ∃ ũ : V → ℝ, ContDiffOn ℝ ∞ ũ Ω ∧ ∀ᵐ x, x ∈ Ω → ũ x = u x :=
  exists_contDiffOn_ae_eq_of_memWLoc hΩ fun k ↦ (hu k).mono_exponent one_le_two

end IntermediateCurvature.PDE
