module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Quantitative Sobolev sup bound for Schwartz functions (heat-kernel construction)

For `f : 𝓢(V, ℂ)` on a finite-dimensional inner product space `V` and `4 j > dim V`,
`‖f x‖ ≤ C (‖f‖₂ + ‖Δ^j f‖₂)` with `C` depending only on `dim V` and `j`.
Proof: Fourier inversion, Cauchy-Schwarz with the weight `(1 + ‖ξ‖²)^{-j}` and Plancherel.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform Real
open scoped SchwartzMap Laplacian ContDiff

namespace RicciGeometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Fourier transform of the Schwartz Laplacian. -/
theorem heatSob_fourier_laplacian (h : 𝓢(V, ℂ)) (ξ : V) :
    𝓕 (Δ h) ξ = ((-(2 * π) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * 𝓕 h ξ := by
  rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM (F := ℂ), SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_smul]
  rw [FourierTransform.fourier_fourierInv_eq]
  simp [SchwartzMap.smulLeftCLM_apply_apply (F := ℂ) (g := fun x : V => ‖x‖ ^ 2) (by fun_prop)]
  ring

/-- Iterated Schwartz Laplacian. -/
def heatSobLap (j : ℕ) (f : 𝓢(V, ℂ)) : 𝓢(V, ℂ) := (fun h : 𝓢(V, ℂ) => Δ h)^[j] f

theorem heatSob_fourier_lap_iterate (j : ℕ) (f : 𝓢(V, ℂ)) (ξ : V) :
    𝓕 (heatSobLap j f) ξ = (((-(2 * π) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)) ^ j * 𝓕 f ξ := by
  induction j generalizing f with
  | zero => simp [heatSobLap]
  | succ k ih =>
    have : heatSobLap (k + 1) f = heatSobLap k (Δ f) := by
      simp [heatSobLap, Function.iterate_succ_apply]
    rw [this, ih, heatSob_fourier_laplacian]; ring

theorem heatSob_norm_fourier_lap_iterate (j : ℕ) (f : 𝓢(V, ℂ)) (ξ : V) :
    ‖𝓕 (heatSobLap j f) ξ‖ = ((2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ j * ‖𝓕 f ξ‖ := by
  rw [heatSob_fourier_lap_iterate, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]

theorem heatSob_pow_le {s : ℝ} (hs : 0 ≤ s) (m : ℕ) : (1 + s) ^ m ≤ 2 ^ m * (1 + s ^ m) := by
  rcases le_total s 1 with h | h
  · calc (1 + s) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ ≤ 2 ^ m * (1 + s ^ m) := le_mul_of_one_le_right (by positivity) (by simp [pow_nonneg hs])
  · calc (1 + s) ^ m ≤ (2 * s) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ = 2 ^ m * s ^ m := mul_pow _ _ _
      _ ≤ 2 ^ m * (1 + s ^ m) := by gcongr; linarith

theorem heatSob_norm_le_integral (f : 𝓢(V, ℂ)) (x : V) : ‖f x‖ ≤ ∫ ξ, ‖𝓕 f ξ‖ := by
  have h1 : f x = (𝓕⁻ (⇑(𝓕 f : 𝓢(V, ℂ)))) x := by
    rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
  rw [h1, Real.fourierInv_eq]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp

/-- Pointwise weighted bound. -/
theorem heatSob_pointwise (j : ℕ) (f : 𝓢(V, ℂ)) (ξ : V) :
    ((1 + ‖ξ‖ ^ 2) ^ j * ‖𝓕 f ξ‖) ^ 2 ≤
      4 ^ j * (‖𝓕 f ξ‖ ^ 2 + ‖𝓕 (heatSobLap j f) ξ‖ ^ 2) := by
  have hs : 0 ≤ ‖ξ‖ ^ 2 := by positivity
  have h1 := heatSob_pow_le hs (2 * j)
  have h2 : (‖ξ‖ ^ 2) ^ (2 * j) * ‖𝓕 f ξ‖ ^ 2 ≤ ‖𝓕 (heatSobLap j f) ξ‖ ^ 2 := by
    rw [heatSob_norm_fourier_lap_iterate]
    have e : (((2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ j * ‖𝓕 f ξ‖) ^ 2 =
        ((2 * π) ^ 2) ^ (2 * j) * ((‖ξ‖ ^ 2) ^ (2 * j) * ‖𝓕 f ξ‖ ^ 2) := by ring
    rw [e]
    have : (1 : ℝ) ≤ ((2 * π) ^ 2) ^ (2 * j) := one_le_pow₀ (by nlinarith [Real.two_le_pi])
    nlinarith [mul_nonneg (pow_nonneg hs (2 * j)) (sq_nonneg ‖𝓕 f ξ‖)]
  have h3 : ((1 + ‖ξ‖ ^ 2) ^ j) ^ 2 = (1 + ‖ξ‖ ^ 2) ^ (2 * j) := by
    rw [← pow_mul, mul_comm]
  have h4 : (4 : ℝ) ^ j = 2 ^ (2 * j) := by
    rw [pow_mul]; norm_num
  rw [mul_pow, h3, h4]
  calc (1 + ‖ξ‖ ^ 2) ^ (2 * j) * ‖𝓕 f ξ‖ ^ 2
      ≤ 2 ^ (2 * j) * (1 + (‖ξ‖ ^ 2) ^ (2 * j)) * ‖𝓕 f ξ‖ ^ 2 := by gcongr
    _ = 2 ^ (2 * j) * (‖𝓕 f ξ‖ ^ 2 + (‖ξ‖ ^ 2) ^ (2 * j) * ‖𝓕 f ξ‖ ^ 2) := by ring
    _ ≤ _ := by gcongr

theorem heatSob_sq_integrable (g : 𝓢(V, ℂ)) : Integrable (fun ξ : V => ‖g ξ‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm g.continuous.aestronglyMeasurable).1 (g.memLp 2)

theorem heatSob_weight_integrable {j : ℕ} (hj : Module.finrank ℝ V < 4 * j) :
    Integrable (fun ξ : V => (((1 + ‖ξ‖ ^ 2) ^ j)⁻¹) ^ 2) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := V) (μ := volume)
    (r := ((4 * j : ℕ) : ℝ)) (by exact_mod_cast hj)
  refine h.congr (Filter.Eventually.of_forall fun ξ => ?_)
  have hp : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  have e : (-((4 * j : ℕ) : ℝ) / 2) = -((2 * j : ℕ) : ℝ) := by push_cast; ring
  simp only [e]
  rw [Real.rpow_neg hp.le, Real.rpow_natCast, inv_pow, ← pow_mul, mul_comm j 2]

variable (V) in
/-- The weight constant `∫ (1 + ‖ξ‖²)^{-2j}`. -/
def heatSobWeight (j : ℕ) : ℝ := ∫ ξ : V, (((1 + ‖ξ‖ ^ 2) ^ j)⁻¹) ^ 2

/-- Quantitative Sobolev sup bound for Schwartz functions: `4 j > dim V`. -/
theorem heatSob_sup_schwartz {j : ℕ} (hj : Module.finrank ℝ V < 4 * j) (f : 𝓢(V, ℂ)) (x : V) :
    ‖f x‖ ≤ √(heatSobWeight V j) * 2 ^ j *
      (√(∫ y, ‖f y‖ ^ 2) + √(∫ y, ‖heatSobLap j f y‖ ^ 2)) := by
  have hA := heatSob_sq_integrable (𝓕 f)
  have hB := heatSob_sq_integrable (𝓕 (heatSobLap j f))
  have hw := heatSob_weight_integrable (V := V) hj
  have hpos : ∀ ξ : V, 0 < (1 + ‖ξ‖ ^ 2) ^ j := fun ξ => by positivity
  set w : V → ℝ := fun ξ => ((1 + ‖ξ‖ ^ 2) ^ j)⁻¹ with hwdef
  set h : V → ℝ := fun ξ => (1 + ‖ξ‖ ^ 2) ^ j * ‖𝓕 f ξ‖ with hhdef
  have hmul : ∀ ξ, w ξ * h ξ = ‖𝓕 f ξ‖ := fun ξ => by
    have := (hpos ξ).ne'
    simp only [hwdef, hhdef]; field_simp
  have hwc : Continuous w := by
    refine Continuous.inv₀ (by fun_prop) fun ξ => (hpos ξ).ne'
  have hhc : Continuous h := by
    have := (𝓕 f).continuous
    simp only [hhdef]; fun_prop
  have hh2 : Integrable (fun ξ => h ξ ^ 2) :=
    Integrable.mono' ((hA.add hB).const_mul (4 ^ j)) (hhc.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact heatSob_pointwise j f ξ)
  have hwm : MemLp w (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal 2 = 2 by simp]
    exact (memLp_two_iff_integrable_sq hwc.aestronglyMeasurable).2 hw
  have hhm : MemLp h (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal 2 = 2 by simp]
    exact (memLp_two_iff_integrable_sq hhc.aestronglyMeasurable).2 hh2
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := w) (g := h)
    (Filter.Eventually.of_forall fun ξ => (inv_pos.2 (hpos ξ)).le)
    (Filter.Eventually.of_forall fun ξ => by positivity) hwm hhm
  have e2 : ∀ y : ℝ, y ^ ((2 : ℝ)⁻¹) = √y := fun y => by rw [Real.sqrt_eq_rpow, one_div]
  simp only [Real.rpow_two, one_div, e2] at hH
  have hweight : ∫ ξ, w ξ ^ 2 = heatSobWeight V j := rfl
  have hint : ∫ ξ, w ξ * h ξ = ∫ ξ, ‖𝓕 f ξ‖ := integral_congr_ae (Filter.Eventually.of_forall hmul)
  have hI : ∫ ξ, h ξ ^ 2 ≤ 4 ^ j * ((∫ y, ‖f y‖ ^ 2) + ∫ y, ‖heatSobLap j f y‖ ^ 2) := by
    calc ∫ ξ, h ξ ^ 2 ≤ ∫ ξ, 4 ^ j * (‖𝓕 f ξ‖ ^ 2 + ‖𝓕 (heatSobLap j f) ξ‖ ^ 2) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun ξ => sq_nonneg _)
            ((hA.add hB).const_mul _) (Filter.Eventually.of_forall (heatSob_pointwise j f))
      _ = _ := by
          rw [integral_const_mul, integral_add hA hB, SchwartzMap.integral_norm_sq_fourier,
            SchwartzMap.integral_norm_sq_fourier]
  have hA0 : 0 ≤ ∫ y, ‖f y‖ ^ 2 := integral_nonneg fun _ => by positivity
  have hB0 : 0 ≤ ∫ y, ‖heatSobLap j f y‖ ^ 2 := integral_nonneg fun _ => by positivity
  have hs : √(4 ^ j * ((∫ y, ‖f y‖ ^ 2) + ∫ y, ‖heatSobLap j f y‖ ^ 2)) ≤
      2 ^ j * (√(∫ y, ‖f y‖ ^ 2) + √(∫ y, ‖heatSobLap j f y‖ ^ 2)) := by
    have e : (4 : ℝ) ^ j = (2 ^ j) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    gcongr
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hA0, Real.sq_sqrt hB0,
      mul_nonneg (Real.sqrt_nonneg (∫ y, ‖f y‖ ^ 2)) (Real.sqrt_nonneg (∫ y, ‖heatSobLap j f y‖ ^ 2))]
  calc ‖f x‖ ≤ ∫ ξ, ‖𝓕 f ξ‖ := heatSob_norm_le_integral f x
    _ = ∫ ξ, w ξ * h ξ := hint.symm
    _ ≤ √(heatSobWeight V j) * √(∫ ξ, h ξ ^ 2) := by rw [← hweight]; exact hH
    _ ≤ √(heatSobWeight V j) * (2 ^ j * (√(∫ y, ‖f y‖ ^ 2) + √(∫ y, ‖heatSobLap j f y‖ ^ 2))) := by
        gcongr
        exact (Real.sqrt_le_sqrt hI).trans hs
    _ = _ := by ring

/-- Iterated Euclidean Laplacian of a real function. -/
def heatSobLapFn (j : ℕ) (u : V → ℝ) : V → ℝ := (fun v : V → ℝ => Δ v)^[j] u

/-- The complexification of a smooth compactly supported real function, as a Schwartz map. -/
def heatSobCx {u : V → ℝ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) : 𝓢(V, ℂ) :=
  (hc.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hu)

omit [MeasurableSpace V] [BorelSpace V] in
theorem heatSob_lap_real {u : V → ℝ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (k : ℕ) :
    ∃ v : 𝓢(V, ℝ), ⇑v = heatSobLapFn k u ∧
      ∀ y, heatSobLap k (heatSobCx hu hc) y = ((v y : ℝ) : ℂ) := by
  induction k with
  | zero => exact ⟨hc.toSchwartzMap hu, rfl, fun y => rfl⟩
  | succ k ih =>
    obtain ⟨v, hv, hvc⟩ := ih
    refine ⟨Δ v, ?_, fun y => ?_⟩
    · funext y
      rw [SchwartzMap.laplacian_apply, hv]
      simp only [heatSobLapFn, Function.iterate_succ_apply']
    · have e : heatSobLap (k + 1) (heatSobCx hu hc) = Δ (heatSobLap k (heatSobCx hu hc)) := by
        simp only [heatSobLap, Function.iterate_succ_apply']
      rw [e, SchwartzMap.laplacian_apply]
      have e2 : (⇑(heatSobLap k (heatSobCx hu hc)) : V → ℂ) = Complex.ofRealCLM ∘ ⇑v := by
        funext z; exact hvc z
      rw [e2, (v.smooth 2).contDiffAt.laplacian_CLM_comp_left,
        SchwartzMap.laplacian_apply (f := v)]
      rfl

/-- Quantitative Sobolev sup bound for smooth compactly supported real functions on `V`:
for `4 j > dim V`, `|u x| ≤ C (‖u‖₂ + ‖Δ^j u‖₂)` with `C` depending only on `dim V` and `j`. -/
theorem heatSob_sup_real {j : ℕ} (hj : Module.finrank ℝ V < 4 * j) {u : V → ℝ}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (x : V) :
    |u x| ≤ √(heatSobWeight V j) * 2 ^ j *
      (√(∫ y, u y ^ 2) + √(∫ y, (heatSobLapFn j u y) ^ 2)) := by
  have h := heatSob_sup_schwartz hj (heatSobCx hu hc) x
  obtain ⟨v, hv, hvc⟩ := heatSob_lap_real hu hc j
  have e0 : ∀ y, (heatSobCx hu hc) y = ((u y : ℝ) : ℂ) := fun y => rfl
  simp only [e0, hvc, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  have e1 : ∀ y, v y = heatSobLapFn j u y := fun y => by rw [← hv]
  simp only [e1] at h
  exact h

end RicciGeometry
