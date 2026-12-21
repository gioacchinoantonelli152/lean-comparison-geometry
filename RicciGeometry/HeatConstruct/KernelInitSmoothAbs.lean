module

public import RicciGeometry.HeatConstruct.KernelInitSmoothCount

/-!
# Initial condition for smooth functions, abstract part

Abstract setting: `HeatKerEigenData μ φ lam`, a sequence of continuous functions `ψs m` (to be
`Δ^m ψ`) with `∫ ψs (m+1) φ_i = -lam_i ∫ ψs m φ_i` (Green's identity with `Δφ_i = -lam_i φ_i`).
Then `c_i = ∫ ψs 0 φ_i` is rapidly decaying, the expansion `ψs 0 = avg + ∑ c_i φ_i` holds at every
point (absolutely and uniformly convergent), and `heatKer_initial` applies.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Finset Filter
open scoped Topology

set_option linter.unusedSectionVars false

namespace RicciGeometry

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Countable ι] {μ : Measure M} [IsFiniteMeasure μ] {φ : ι → M → ℝ} {lam : ι → ℝ}

omit [Countable ι] in
theorem heatKInit_integrable [CompactSpace M] {f : M → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Coefficients of the iterates: `∫ ψs m φ_i = (-lam_i)^m ∫ ψs 0 φ_i`. -/
theorem heatKInit_coeff_iter {ψs : ℕ → M → ℝ} (i : ι)
    (hG : ∀ m, ∫ x, ψs (m + 1) x * φ i x ∂μ = -lam i * ∫ x, ψs m x * φ i x ∂μ) (m : ℕ) :
    ∫ x, ψs m x * φ i x ∂μ = (-lam i) ^ m * ∫ x, ψs 0 x * φ i x ∂μ := by
  induction m with
  | zero => simp
  | succ m ih => rw [hG m, ih, pow_succ]; ring

/-- Bessel for continuous functions. -/
theorem heatKInit_bessel (h : HeatKerEigenData μ φ lam) {f : M → ℝ} (hf : Continuous f) (i : ι) :
    (∫ x, f x * φ i x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  obtain ⟨hs, he⟩ := h.complete f hf
  rw [he]
  have h1 : (∫ x, f x * φ i x ∂μ) ^ 2 ≤ ∑' k, (∫ x, f x * φ k x ∂μ) ^ 2 :=
    hs.le_tsum i (fun k _ => sq_nonneg _)
  have h2 : 0 ≤ (∫ x, f x ∂μ) ^ 2 / μ.real univ := by
    have : 0 ≤ μ.real univ := measureReal_nonneg
    positivity
  linarith

variable [CompactSpace M]

/-- The uniform summable majorant of the terms `c_i φ_i(y)`. -/
theorem heatKInit_majorant (h : HeatKerEigenData μ φ lam) {ψs : ℕ → M → ℝ}
    (hc : ∀ m, Continuous (ψs m))
    (hG : ∀ m i, ∫ x, ψs (m + 1) x * φ i x ∂μ = -lam i * ∫ x, ψs m x * φ i x ∂μ) :
    ∃ u : ι → ℝ, Summable u ∧
      ∀ i y, |(∫ x, ψs 0 x * φ i x ∂μ) * φ i y| ≤ u i := by
  obtain ⟨C, j, hC, hS⟩ := h.sup
  have hmeas : ∀ i, Measurable (φ i) := heatKer_measurable h
  have hnorm := heatKer_norm_one h
  have hlam := h.lam_pos
  obtain ⟨δ, hδ, hδl⟩ := heatKInit_lam_lower hC hS hmeas hnorm hlam
  set m : ℕ := 3 * j + 2 with hm
  set B : ℝ := ∫ x, ψs m x ^ 2 ∂μ with hB
  set K : ℝ := 1 + δ⁻¹ with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨fun i => C * K ^ m * Real.sqrt B * ((1 + lam i) ^ (2 * j + 2))⁻¹,
    ((heatKInit_inv_pow_summable hC hS hmeas hnorm (fun i => (hlam i).le) (2 * j + 2)
      le_rfl).mul_left (C * K ^ m * Real.sqrt B)), fun i y => ?_⟩
  set c : ℝ := ∫ x, ψs 0 x * φ i x ∂μ with hcdef
  have hl := hlam i
  have hP : 0 < 1 + lam i := by linarith
  -- |c| lam^m ≤ √B
  have h1 : |c| * lam i ^ m ≤ Real.sqrt B := by
    have e := heatKInit_coeff_iter (ψs := ψs) (μ := μ) (φ := φ) i (hG · i) m
    have hb := heatKInit_bessel h (hc m) i
    have : |∫ x, ψs m x * φ i x ∂μ| ≤ Real.sqrt B := Real.abs_le_sqrt hb
    rw [e, abs_mul, abs_pow, abs_neg, abs_of_pos hl, mul_comm] at this
    exact this
  -- 1 + lam ≤ K lam
  have h2 : 1 + lam i ≤ K * lam i := by
    have : δ⁻¹ * lam i ≥ 1 := by
      rw [ge_iff_le, ← div_eq_inv_mul, le_div_iff₀ hδ]; simpa using hδl i
    rw [hK]; nlinarith
  have h3 : |c| * (1 + lam i) ^ m ≤ K ^ m * Real.sqrt B := by
    calc |c| * (1 + lam i) ^ m ≤ |c| * (K * lam i) ^ m := by
          gcongr
      _ = K ^ m * (|c| * lam i ^ m) := by rw [mul_pow]; ring
      _ ≤ K ^ m * Real.sqrt B := by gcongr
  -- |φ_i y| ≤ C (1+lam)^j
  have h4 : |φ i y| ≤ C * (1 + lam i) ^ j := by
    have := hS (lam i) hl.le {i} (by simp) (fun _ => 1) y
    simpa using this
  have h5 : |c| * (1 + lam i) ^ j ≤ K ^ m * Real.sqrt B * ((1 + lam i) ^ (2 * j + 2))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc |c| * (1 + lam i) ^ j * (1 + lam i) ^ (2 * j + 2)
        = |c| * (1 + lam i) ^ m := by rw [hm, mul_assoc, ← pow_add]; congr 2; ring
      _ ≤ _ := h3
  calc |c * φ i y| = |c| * |φ i y| := abs_mul _ _
    _ ≤ |c| * (C * (1 + lam i) ^ j) := by gcongr
    _ = C * (|c| * (1 + lam i) ^ j) := by ring
    _ ≤ C * (K ^ m * Real.sqrt B * ((1 + lam i) ^ (2 * j + 2))⁻¹) := by gcongr
    _ = _ := by ring

/-- Integral of the series against a continuous function, termwise. -/
theorem heatKInit_integral_tsum {c : ι → ℝ} {u : ι → ℝ} (hu : Summable u)
    (h : HeatKerEigenData μ φ lam) (hb : ∀ i y, |c i * φ i y| ≤ u i)
    {f : M → ℝ} (hf : Continuous f) :
    ∫ x, (∑' i, c i * φ i x) * f x ∂μ = ∑' i, c i * ∫ x, φ i x * f x ∂μ := by
  obtain ⟨Bf, hBf⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hBf' : ∀ z, |f z| ≤ Bf := fun z => by simpa using hBf z (mem_univ z)
  have hsum : ∀ x, HasSum (fun i => c i * φ i x) (∑' i, c i * φ i x) := fun x =>
    (Summable.of_norm_bounded hu (fun i => by simpa using hb i x)).hasSum
  have := hasSum_integral_of_dominated_convergence (μ := μ)
    (F := fun i x => c i * φ i x * f x) (f := fun x => (∑' i, c i * φ i x) * f x)
    (fun i x => u i * Bf)
    (fun i => ((continuous_const.mul (h.cont i)).mul hf).aestronglyMeasurable)
    (fun i => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hb i x) (hBf' x) (abs_nonneg _) ((abs_nonneg _).trans (hb i x)))
    (ae_of_all _ fun x => hu.mul_right Bf)
    (integrable_const _)
    (ae_of_all _ fun x => (hsum x).mul_right (f x))
  have e : ∀ i, ∫ x, c i * φ i x * f x ∂μ = c i * ∫ x, φ i x * f x ∂μ := fun i => by
    simp_rw [mul_assoc]; exact integral_const_mul _ _
  simp_rw [e] at this
  exact this.tsum_eq.symm

/-- **The expansion at every point**: `ψ = avg ψ + ∑ c_i φ_i`, absolutely convergent. -/
theorem heatKInit_expansion [μ.IsOpenPosMeasure] (h : HeatKerEigenData μ φ lam) {ψs : ℕ → M → ℝ}
    (hc : ∀ m, Continuous (ψs m))
    (hG : ∀ m i, ∫ x, ψs (m + 1) x * φ i x ∂μ = -lam i * ∫ x, ψs m x * φ i x ∂μ) (y : M) :
    ψs 0 y = (μ.real univ)⁻¹ * ∫ x, ψs 0 x ∂μ + ∑' i, (∫ x, ψs 0 x * φ i x ∂μ) * φ i y ∧
    Summable fun i => |∫ x, ψs 0 x * φ i x ∂μ| * |φ i y| := by
  obtain ⟨u, hu, hb⟩ := heatKInit_majorant h hc hG
  set ψ := ψs 0 with hψ
  have hψc : Continuous ψ := hc 0
  set c : ι → ℝ := fun i => ∫ x, ψ x * φ i x ∂μ with hcdef
  have hb' : ∀ i y, |c i * φ i y| ≤ u i := hb
  have hsumabs : ∀ y, Summable fun i => |c i| * |φ i y| := fun y =>
    Summable.of_nonneg_of_le (fun i => by positivity) (fun i => by rw [← abs_mul]; exact hb' i y) hu
  refine ⟨?_, hsumabs y⟩
  set V : ℝ := μ.real univ with hV
  have hVpos : 0 < V := by
    rw [hV]; exact ENNReal.toReal_pos (h.vol_pos.ne') (measure_ne_top _ _)
  set S : M → ℝ := fun x => ∑' i, c i * φ i x with hS
  have hSc : Continuous S :=
    continuous_tsum (fun i => continuous_const.mul (h.cont i)) hu
      (fun i x => by rw [Real.norm_eq_abs]; exact hb' i x)
  set a : ℝ := V⁻¹ * ∫ x, ψ x ∂μ with ha
  set g : M → ℝ := fun x => ψ x - a - S x with hg
  have hgc : Continuous g := (hψc.sub continuous_const).sub hSc
  -- integrals of S
  have hSφ : ∀ k, ∫ x, S x * φ k x ∂μ = c k := by
    intro k
    rw [hS, heatKInit_integral_tsum hu h hb' (h.cont k)]
    simp_rw [h.orthonormal]
    simp
  have hS1 : ∫ x, S x ∂μ = 0 := by
    have := heatKInit_integral_tsum hu h hb' (f := fun _ => (1 : ℝ)) continuous_const
    simp only [mul_one] at this
    rw [hS, this]
    simp [h.mean_zero]
  have hgφ : ∀ k, ∫ x, g x * φ k x ∂μ = 0 := by
    intro k
    have e : (fun x => g x * φ k x) = fun x => (ψ x * φ k x - a * φ k x) - S x * φ k x := by
      funext x; simp only [hg]; ring
    have i1 : Integrable (fun x => ψ x * φ k x) μ := heatKInit_integrable (hψc.mul (h.cont k))
    have i2 : Integrable (fun x => a * φ k x) μ :=
      heatKInit_integrable (continuous_const.mul (h.cont k))
    have i3 : Integrable (fun x => S x * φ k x) μ := heatKInit_integrable (hSc.mul (h.cont k))
    have i4 : Integrable (fun x => ψ x * φ k x - a * φ k x) μ := i1.sub i2
    rw [e, integral_sub i4 i3, integral_sub i1 i2, integral_const_mul, h.mean_zero, hSφ]
    simp [hcdef]
  have hg0 : ∫ x, g x ∂μ = 0 := by
    have i1 : Integrable ψ μ := heatKInit_integrable hψc
    have i3 : Integrable S μ := heatKInit_integrable hSc
    have i4 : Integrable (fun x => ψ x - a) μ := i1.sub (integrable_const a)
    have e : ∫ x, g x ∂μ = ∫ x, ((ψ x - a) - S x) ∂μ := rfl
    rw [e, integral_sub i4 i3, integral_sub i1 (integrable_const a),
      integral_const, hS1, smul_eq_mul, ha]
    field_simp
    ring
  obtain ⟨-, hpars⟩ := h.complete g hgc
  have hz : ∫ x, g x ^ 2 ∂μ = 0 := by
    rw [hpars, hg0]
    simp [hgφ]
  have hg2 : g = fun _ => 0 := by
    have hi : Integrable (fun x => g x ^ 2) μ := heatKInit_integrable (hgc.pow 2)
    have := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (g x)) hi).1 hz
    have h2 : (fun x => g x ^ 2) = fun _ => 0 := (Continuous.ae_eq_iff_eq μ (hgc.pow 2)
      continuous_const).1 this
    funext x
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (congrFun h2 x)
  have := congrFun hg2 y
  simp only [hg] at this
  show ψ y = a + S y
  linarith

/-- **Initial condition, abstract form**: with `ψ = ψs 0` and `ψs (m+1) = Δ ψs m`-type recursion
against the eigenfunctions, `∫ H(x, y, t) ψ(x) → ψ(y)` as `t → 0⁺`. -/
theorem heatKInit_initial_abs [μ.IsOpenPosMeasure] (h : HeatKerEigenData μ φ lam)
    {ψs : ℕ → M → ℝ} (hc : ∀ m, Continuous (ψs m))
    (hG : ∀ m i, ∫ x, ψs (m + 1) x * φ i x ∂μ = -lam i * ∫ x, ψs m x * φ i x ∂μ) (y : M) :
    Tendsto (fun t => ∫ x, heatKer μ φ lam x y t * ψs 0 x ∂μ) (𝓝[>] 0) (𝓝 (ψs 0 y)) := by
  obtain ⟨he, hs⟩ := heatKInit_expansion h hc hG y
  exact heatKer_initial h y (hc 0) he hs

end RicciGeometry
