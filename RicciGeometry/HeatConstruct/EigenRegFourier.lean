module

public import IntermediateCurvature.PDE.FourierSmooth

/-!
# Finite-order Sobolev embedding into `C⁰` (heat-kernel construction)

A compactly supported `W^{N,1}` function on a Euclidean space `V` with `N = dim V + 1` agrees a.e.
with a continuous function.  This is the finite-regularity version of
`IntermediateCurvature.PDE.exists_contDiff_ae_eq_of_memWLoc_univ`: the Fourier transform decays
like `‖ξ‖^{-N}`, hence is integrable, and Fourier inversion gives a continuous representative.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Function Metric
open scoped Topology ContDiff RealInnerProductSpace ENNReal FourierTransform Real

namespace RicciGeometry

open IntermediateCurvature.PDE

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Polynomial decay `‖ξ‖^N ‖ŵ ξ‖ ≤ C` for a compactly supported `W^{N,1}` function. -/
theorem heatEig_bound_norm_pow_fourier {K : Set V} (hK : IsCompact K) {w : V → ℝ} (N : ℕ)
    (hw : MemWLoc univ 1 N w) (hwK : ∀ᵐ x, x ∉ K → w x = 0) :
    ∃ C, ∀ ξ : V, ‖ξ‖ ^ N * ‖𝓕 (fun x ↦ (w x : ℂ)) ξ‖ ≤ C := by
  set d : ℕ := Module.finrank ℝ V
  obtain ⟨b, -⟩ : ∃ b : OrthonormalBasis (Fin d) ℝ V, True := ⟨stdOrthonormalBasis ℝ V, trivial⟩
  have hb : ∀ i, ∃ C, ∀ ξ, |⟪b i, ξ⟫| ^ N * ‖𝓕 (fun x ↦ (w x : ℂ)) ξ‖ ≤ C :=
    fun i ↦ exists_bound_inner_pow_mul_fourier hK N hw hwK (b i)
  choose C hC using hb
  obtain ⟨C₀, hC₀⟩ := exists_bound_inner_pow_mul_fourier hK 0 (hw.mono (Nat.zero_le N)) hwK 0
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

/-- The Fourier transform of a compactly supported `W^{d+1,1}` function is integrable. -/
theorem heatEig_integrable_fourier {K : Set V} (hK : IsCompact K) {w : V → ℝ}
    (hw : MemWLoc univ 1 (Module.finrank ℝ V + 1) w) (hwK : ∀ᵐ x, x ∉ K → w x = 0) :
    Integrable (𝓕 (fun x ↦ (w x : ℂ))) := by
  set d : ℕ := Module.finrank ℝ V
  have hwi : Integrable w := integrable_of_memLpLoc_of_ae_zero hK hw.memLpLoc hwK
  have hcont := continuous_fourier_ofReal hwi
  obtain ⟨C₀, hC₀⟩ := heatEig_bound_norm_pow_fourier hK 0 (hw.mono (Nat.zero_le _)) hwK
  obtain ⟨C₁, hC₁⟩ := heatEig_bound_norm_pow_fourier hK (d + 1) hw hwK
  have hint := (integrable_one_add_norm (E := V) (μ := volume) (r := (d : ℝ) + 1)
    (by simp [d])).const_mul (2 ^ (d + 1) * (C₀ + C₁))
  refine (integrable_norm_iff hcont.aestronglyMeasurable).1 ?_
  refine hint.mono' hcont.norm.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
  set t := ‖ξ‖
  set F := ‖𝓕 (fun x ↦ (w x : ℂ)) ξ‖
  have ht : 0 ≤ t := norm_nonneg _
  have hF : 0 ≤ F := norm_nonneg _
  have h0 : F ≤ C₀ := by simpa using hC₀ ξ
  have h1 : t ^ (d + 1) * F ≤ C₁ := hC₁ ξ
  have hpos : 0 < (1 + t) ^ (d + 1) := by positivity
  have hrpow : (1 + t) ^ (-((d : ℝ) + 1)) = ((1 + t) ^ (d + 1))⁻¹ := by
    rw [Real.rpow_neg (by positivity), show ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [Real.norm_eq_abs, abs_of_nonneg hF, hrpow, ← div_eq_mul_inv, le_div_iff₀ hpos]
  calc F * (1 + t) ^ (d + 1)
      ≤ 2 ^ (d + 1) * (1 + t ^ (d + 1)) * F := by
        rw [mul_comm]; gcongr; exact one_add_pow_le t ht _
    _ = 2 ^ (d + 1) * (F + t ^ (d + 1) * F) := by ring
    _ ≤ 2 ^ (d + 1) * (C₀ + C₁) := by gcongr

/-- **Finite-order embedding.** A compactly supported `W^{d+1,1}` function on `V`, `d = dim V`,
agrees a.e. with a continuous function. -/
theorem heatEig_exists_continuous_ae_eq {K : Set V} (hK : IsCompact K) {w : V → ℝ}
    (hw : MemWLoc univ 1 (Module.finrank ℝ V + 1) w) (hwK : ∀ᵐ x, x ∉ K → w x = 0) :
    ∃ f : V → ℝ, Continuous f ∧ w =ᵐ[volume] f := by
  have hwi : Integrable w := integrable_of_memLpLoc_of_ae_zero hK hw.memLpLoc hwK
  set F := 𝓕 (fun x ↦ (w x : ℂ)) with hF_def
  have hF : Integrable F := heatEig_integrable_fourier hK hw hwK
  set h : V → ℂ := 𝓕⁻ F with hh_def
  have hcont : Continuous h := by
    rw [hh_def, Real.fourierInv_eq_fourier_comp_neg]
    exact (Real.contDiff_fourier (N := 0) fun n hn ↦ by
      obtain rfl : n = 0 := by exact_mod_cast nonpos_iff_eq_zero.1 hn
      simpa [norm_neg] using hF.comp_neg.norm).continuous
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
  refine ⟨fun x ↦ (h x).re, Complex.continuous_re.comp hcont, ?_⟩
  filter_upwards [hae] with x hx
  rw [← hx, Complex.ofReal_re]

end RicciGeometry
