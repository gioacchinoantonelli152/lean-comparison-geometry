module

public import RicciGeometry.HeatConstruct.EigenRegFourier

/-!
# `C^m` Sobolev embedding on a Euclidean space (heat-kernel construction)

A compactly supported `W^{d+1+m,1}` function on `V`, `d = dim V`, agrees a.e. with a `C^m` function:
the moments `‖ξ‖^i ‖ŵ ξ‖`, `i ≤ m`, are integrable, hence `𝓕⁻ ŵ` is `C^m`
(`Real.contDiff_fourier`), and Fourier duality identifies it with `w`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Function Metric
open scoped Topology ContDiff RealInnerProductSpace ENNReal FourierTransform Real

namespace RicciGeometry

open IntermediateCurvature.PDE

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Integrability of the Fourier moments of order `≤ m` for a compactly supported
`W^{d+1+m,1}` function. -/
theorem heatEigD_integrable_moment {K : Set V} (hK : IsCompact K) {w : V → ℝ} (m : ℕ)
    (hw : MemWLoc univ 1 (Module.finrank ℝ V + 1 + m) w) (hwK : ∀ᵐ x, x ∉ K → w x = 0)
    (n : ℕ) (hn : n ≤ m) :
    Integrable (fun ξ : V ↦ ‖ξ‖ ^ n * ‖𝓕 (fun x ↦ (w x : ℂ)) ξ‖) := by
  set d : ℕ := Module.finrank ℝ V
  have hwi : Integrable w :=
    integrable_of_memLpLoc_of_ae_zero hK (hw.mono (Nat.zero_le _)).memLpLoc hwK
  have hcont := continuous_fourier_ofReal hwi
  obtain ⟨C₀, hC₀⟩ := heatEig_bound_norm_pow_fourier hK 0 (hw.mono (Nat.zero_le _)) hwK
  obtain ⟨C₁, hC₁⟩ := heatEig_bound_norm_pow_fourier hK (n + (d + 1))
    (hw.mono (by omega)) hwK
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

/-- **`C^m` embedding.** A compactly supported `W^{d+1+m,1}` function on `V` agrees a.e. with a
`C^m` function. -/
theorem heatEigD_exists_contDiff_ae_eq {K : Set V} (hK : IsCompact K) {w : V → ℝ} (m : ℕ)
    (hw : MemWLoc univ 1 (Module.finrank ℝ V + 1 + m) w) (hwK : ∀ᵐ x, x ∉ K → w x = 0) :
    ∃ f : V → ℝ, ContDiff ℝ m f ∧ w =ᵐ[volume] f := by
  have hw0 : MemWLoc univ 1 (Module.finrank ℝ V + 1) w := hw.mono (by omega)
  have hwi : Integrable w := integrable_of_memLpLoc_of_ae_zero hK hw0.memLpLoc hwK
  set F := 𝓕 (fun x ↦ (w x : ℂ)) with hF_def
  have hF : Integrable F := heatEig_integrable_fourier hK hw0 hwK
  set h : V → ℂ := 𝓕⁻ F with hh_def
  have hsmooth : ContDiff ℝ m h := by
    rw [hh_def, Real.fourierInv_eq_fourier_comp_neg]
    exact Real.contDiff_fourier (N := (m : ℕ∞)) fun n hn ↦ by
      have hn' : n ≤ m := by exact_mod_cast hn
      simpa [norm_neg] using (heatEigD_integrable_moment hK m hw hwK n hn').comp_neg
  have hcont : Continuous h := hsmooth.continuous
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
      hcont.locallyIntegrable fun φ hφ hφc ↦ ?_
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

end RicciGeometry
