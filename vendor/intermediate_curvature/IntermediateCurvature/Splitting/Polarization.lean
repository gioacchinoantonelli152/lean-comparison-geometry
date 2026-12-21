module

public import IntermediateCurvature.Splitting.Hessian

/-!
# Step E of Prop 2.2, part 1: Caccioppoli and polarization algebra

* **`setIntegral_norm_rgrad_sq_le_of_harmonic`** (Caccioppoli for harmonic functions): `H` smooth
  and harmonic on `B_{2s}(x)` with `|H| ≤ A` there gives
  `∫_{B_s} ‖∇H‖² ≤ (64/s²) A² μ(B_{2s})`. Proof: Green with `f = η² H̃` (`η` the plain cutoff of
  `exists_smooth_cutoff`, `‖∇η‖ ≤ 4/s`; `H̃` a global smooth function agreeing with `H` near
  `tsupport η`) gives `∫ η²‖∇H̃‖² + 2 η H̃ ⟪∇η, ∇H̃⟫ = 0`; Young pointwise.
  (The plain cutoff has `‖∇η‖ ≤ 4/s`, whence `64`.)
* **`abs_inner_le_polar`** (pure algebra): with `d = c - (a + b)/√2`,
  `|⟪a, b⟫| ≤ |‖c‖² - 1| + |‖a‖² - 1|/2 + |‖b‖² - 1|/2 + 2‖c‖‖d‖ + ‖d‖²`.
* `rlap_const_mul_apply`, `continuousOn_inner_rgrad`: calculus helpers.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### Algebra -/

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Polarization**: off-diagonal Gram entries from the three diagonal defects and the
polarization error `d = c - (a + b)/√2`. -/
theorem abs_inner_le_polar (a b c : V) :
    |⟪a, b⟫| ≤ |‖c‖ ^ 2 - 1| + |‖a‖ ^ 2 - 1| / 2 + |‖b‖ ^ 2 - 1| / 2 +
      2 * ‖c‖ * ‖c - (√2)⁻¹ • (a + b)‖ + ‖c - (√2)⁻¹ • (a + b)‖ ^ 2 := by
  set d := c - (√2)⁻¹ • (a + b) with hd
  have e1 : ‖c - d‖ ^ 2 = ‖c‖ ^ 2 - 2 * ⟪c, d⟫ + ‖d‖ ^ 2 := norm_sub_sq_real c d
  have e2 : c - d = (√2)⁻¹ • (a + b) := by rw [hd]; abel
  have e3 : ‖c - d‖ ^ 2 = (‖a‖ ^ 2 + 2 * ⟪a, b⟫ + ‖b‖ ^ 2) / 2 := by
    rw [e2, norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, abs_of_pos (by positivity), inv_pow,
      Real.sq_sqrt (by norm_num), norm_add_sq_real]
    ring
  have hcd := abs_real_inner_le_norm c d
  have hab : ⟪a, b⟫ = (‖c‖ ^ 2 - 1) - (‖a‖ ^ 2 - 1) / 2 - (‖b‖ ^ 2 - 1) / 2 - 2 * ⟪c, d⟫ +
      ‖d‖ ^ 2 := by linarith
  rw [hab, abs_le]
  have := abs_nonneg (‖c‖ ^ 2 - 1)
  have := le_abs_self (‖c‖ ^ 2 - 1)
  have := neg_abs_le (‖c‖ ^ 2 - 1)
  have := le_abs_self (‖a‖ ^ 2 - 1)
  have := neg_abs_le (‖a‖ ^ 2 - 1)
  have := le_abs_self (‖b‖ ^ 2 - 1)
  have := neg_abs_le (‖b‖ ^ 2 - 1)
  rw [abs_le] at hcd
  have := sq_nonneg ‖d‖
  constructor <;> nlinarith

/-- Pointwise Young step of the Caccioppoli inequality. -/
theorem caccioppoli_pt {e h I a b : ℝ} (he : 0 ≤ e)
    (hI : |I| ≤ b * a) : e ^ 2 * a ^ 2 / 2 - 2 * h ^ 2 * b ^ 2 ≤ e ^ 2 * a ^ 2 + 2 * e * h * I := by
  have h1 : |2 * e * h * I| ≤ 2 * e * |h| * (b * a) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg he, abs_two]
    exact mul_le_mul_of_nonneg_left hI (by positivity)
  have h2 := neg_abs_le (2 * e * h * I)
  have h3 := sq_nonneg (e * a - 2 * |h| * b)
  have h4 := sq_abs h
  nlinarith [abs_nonneg h]

end Algebra

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-! ### Calculus helpers -/

/-- `Δ (c f) = c Δf` at a point where `f` is `C²`. -/
theorem rlap_const_mul_apply (c : ℝ) {f : M → ℝ} {y : M} (hf : CMDiffAt 2 f y) :
    rlap (𝔼 n) (fun z ↦ c * f z) y = c * rlap (𝔼 n) f y := by
  have e : rgrad (E := 𝔼 n) (fun z ↦ c * f z) = (fun _ : M ↦ c) • rgrad (E := 𝔼 n) f :=
    funext fun z ↦ rgrad_const_mul c f z
  rw [rlap_eq, e, rdiv_smul (mdifferentiableAt_rgrad hf) mdifferentiableAt_const, mvfderiv_const]
  simp [rlap_eq]

/-- `⟪∇f, ∇g⟫` is continuous on an open set where `f, g` are smooth. -/
theorem continuousOn_inner_rgrad {U : Set M} (hU : IsOpen U) {f g : M → ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f U) (hg : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ g U) :
    ContinuousOn (fun y ↦ ⟪rgrad (E := 𝔼 n) f y, rgrad (E := 𝔼 n) g y⟫) U := fun y hy ↦
  (contMDiffAt_inner_two (k := 1)
    (contMDiffAt_rgrad (k := 1) le_rfl ((hf.contMDiffAt (hU.mem_nhds hy)).of_le (by simp)))
    (contMDiffAt_rgrad (k := 1) le_rfl ((hg.contMDiffAt (hU.mem_nhds hy)).of_le (by simp))))
    |>.continuousAt.continuousWithinAt

/-- `‖∇f‖²` is continuous on an open set where `f` is smooth. -/
theorem continuousOn_norm_rgrad_sq {U : Set M} (hU : IsOpen U) {f : M → ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f U) :
    ContinuousOn (fun y ↦ ‖rgrad (E := 𝔼 n) f y‖ ^ 2) U :=
  (continuousOn_inner_rgrad hU hf hf).congr fun _ _ ↦ (real_inner_self_eq_norm_sq _).symm

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-! ### Caccioppoli -/

/-- **Caccioppoli inequality for harmonic functions** on `B_{2s}(x)`. -/
theorem setIntegral_norm_rgrad_sq_le_of_harmonic (hμ : IsRiemannianVolume n M μ) {x : M}
    {s A : ℝ} (hs : 0 < s) {H : M → ℝ}
    (hH : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ H (eball x (ENNReal.ofReal (2 * s))))
    (harm : ∀ y ∈ eball x (ENNReal.ofReal (2 * s)), rlap (𝔼 n) H y = 0)
    (hbd : ∀ y ∈ eball x (ENNReal.ofReal (2 * s)), |H y| ≤ A) :
    ∫ y in eball x (ENNReal.ofReal s), ‖rgrad (E := 𝔼 n) H y‖ ^ 2 ∂μ ≤
      64 / s ^ 2 * A ^ 2 * (μ (eball x (ENNReal.ofReal (2 * s)))).toReal := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  set B := eball x (ENNReal.ofReal (2 * s)) with hB
  have hBf : μ B < ⊤ := measure_eball_lt_top hμ x (2 * s)
  obtain ⟨η, hηs, hηI, hη1, hηt, hηc, hηg⟩ := exists_smooth_cutoff (E := 𝔼 n) x hs
  obtain ⟨K, hKs, -, -, hKH⟩ := exists_global_eq_near isOpen_eball hηc.isCompact hηt hH
  set f : M → ℝ := fun y ↦ η y * (η y * K y) with hf
  have hfs : CMDiff ∞ f := hηs.mul (hηs.mul hKs)
  have hfc : HasCompactSupport f := HasCompactSupport.intro hηc.isCompact fun y hy ↦ by
    simp [hf, image_eq_zero_of_notMem_tsupport hy]
  have hη2 : CMDiff 2 η := hηs.of_le (by simp)
  have hK2 : CMDiff 2 K := hKs.of_le (by simp)
  have hf2 : CMDiff 2 f := hfs.of_le (by simp)
  -- Green: `∫ ⟪∇f, ∇K⟫ = 0`
  have hgreen := integral_mul_rlap hμ (hfs.of_le (by simp)) hK2 hfc.isCompact
    fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
  have hzero : ∫ z, f z * rlap (𝔼 n) K z ∂μ = 0 := by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ tsupport η
    · have hyB := hηt hy
      have hH2 : CMDiffAt 2 H y := (hH.contMDiffAt (isOpen_eball.mem_nhds hyB)).of_le (by simp)
      simp only [Pi.zero_apply]
      rw [rlap_congr hH2 (hKH y hy), harm y hyB, mul_zero]
    · simp [hf, image_eq_zero_of_notMem_tsupport hy]
  rw [hzero, zero_eq_neg] at hgreen
  -- the three integrands
  set F1 : M → ℝ := fun y ↦ ⟪rgrad (E := 𝔼 n) f y, rgrad (E := 𝔼 n) K y⟫ with hF1
  set F2 : M → ℝ := fun y ↦ η y ^ 2 * ‖rgrad (E := 𝔼 n) K y‖ ^ 2 with hF2
  set F3 : M → ℝ := fun y ↦ K y ^ 2 * ‖rgrad (E := 𝔼 n) η y‖ ^ 2 with hF3
  have hcont : ∀ {a b : M → ℝ}, CMDiff 2 a → CMDiff 2 b →
      Continuous fun y ↦ ⟪rgrad (E := 𝔼 n) a y, rgrad (E := 𝔼 n) b y⟫ := fun ha hb ↦
    continuous_iff_continuousAt.2 fun y ↦
      (contMDiffAt_inner_two (k := 1) (contMDiff_rgrad ha y) (contMDiff_rgrad hb y)).continuousAt
  have hnorm : ∀ {a : M → ℝ}, CMDiff 2 a → Continuous fun y ↦ ‖rgrad (E := 𝔼 n) a y‖ ^ 2 :=
    fun ha ↦ (hcont ha ha).congr fun y ↦ real_inner_self_eq_norm_sq _
  have hI1 : Integrable F1 μ := (hcont hf2 hK2).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hfc.isCompact fun y hy ↦ by
      simp [rgrad_eq_zero_of_notMem_tsupport hy])
  have hI2 : Integrable F2 μ := ((hηs.continuous.pow 2).mul (hnorm hK2)).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hηc.isCompact fun y hy ↦ by
      simp [image_eq_zero_of_notMem_tsupport hy])
  have hI3 : Integrable F3 μ := ((hKs.continuous.pow 2).mul (hnorm hη2)).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hηc.isCompact fun y hy ↦ by
      simp [rgrad_eq_zero_of_notMem_tsupport hy])
  -- pointwise: `F1 ≥ F2 / 2 - 2 F3`
  have hpt : ∀ y, F2 y / 2 - 2 * F3 y ≤ F1 y := fun y ↦ by
    have hdη : MDiffAt η y := (hηs y).mdifferentiableAt (by simp)
    have hdK : MDiffAt K y := (hKs y).mdifferentiableAt (by simp)
    have hgf : rgrad (E := 𝔼 n) f y = η y • (η y • rgrad (E := 𝔼 n) K y +
        K y • rgrad (E := 𝔼 n) η y) + (η y * K y) • rgrad (E := 𝔼 n) η y := by
      have hdηK : MDiffAt (fun z ↦ η z * K z) y := hdη.mul hdK
      show rgrad (E := 𝔼 n) (fun z ↦ η z * (η z * K z)) y = _
      rw [rgrad_mul (a := η) (b := fun z ↦ η z * K z) hdη hdηK, rgrad_mul hdη hdK]
    have hval : F1 y = η y ^ 2 * ‖rgrad (E := 𝔼 n) K y‖ ^ 2 +
        2 * η y * K y * ⟪rgrad (E := 𝔼 n) η y, rgrad (E := 𝔼 n) K y⟫ := by
      simp only [hF1]
      rw [hgf, inner_add_left, real_inner_smul_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      ring
    rw [hval]
    simp only [hF2, hF3]
    have := caccioppoli_pt (h := K y) (hηI y).1
      (abs_real_inner_le_norm (rgrad (E := 𝔼 n) η y) (rgrad (E := 𝔼 n) K y))
    linarith
  have hint : ∫ y, F2 y ∂μ ≤ 4 * ∫ y, F3 y ∂μ := by
    have := integral_mono (f := fun y ↦ F2 y / 2 - 2 * F3 y)
      ((hI2.div_const 2).sub (hI3.const_mul 2)) hI1 hpt
    rw [integral_sub (hI2.div_const 2) (hI3.const_mul 2), integral_div, integral_const_mul] at this
    change _ ≤ ∫ y, ⟪rgrad (E := 𝔼 n) f y, rgrad (E := 𝔼 n) K y⟫ ∂μ at this
    rw [hgreen] at this
    linarith
  -- the bound on `∫ F3`
  set c : ℝ := A ^ 2 * (4 / s) ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hF3B : ∫ y, F3 y ∂μ ≤ c * μ.real B := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B) fun y hy ↦ by
      simp [hF3, rgrad_eq_zero_of_notMem_tsupport fun h ↦ hy (hηt h)]]
    calc ∫ y in B, F3 y ∂μ ≤ ∫ y in B, c ∂μ :=
          setIntegral_mono_on hI3.integrableOn (integrableOn_const hBf.ne)
            isOpen_eball.measurableSet fun y _ ↦ ?_
      _ = c * μ.real B := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    by_cases hy : y ∈ tsupport η
    · have hKy : |K y| ≤ A := by rw [(hKH y hy).self_of_nhds]; exact hbd y (hηt hy)
      have h1 : K y ^ 2 ≤ A ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hKy 2
      have h2 : ‖rgrad (E := 𝔼 n) η y‖ ^ 2 ≤ (4 / s) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hηg y) 2
      simp only [hF3, hc]
      exact mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
    · simp [hF3, rgrad_eq_zero_of_notMem_tsupport hy, hc0]
  -- the left-hand side
  have hlhs : ∫ y in eball x (ENNReal.ofReal s), ‖rgrad (E := 𝔼 n) H y‖ ^ 2 ∂μ ≤
      ∫ y, F2 y ∂μ := by
    calc ∫ y in eball x (ENNReal.ofReal s), ‖rgrad (E := 𝔼 n) H y‖ ^ 2 ∂μ
        = ∫ y in eball x (ENNReal.ofReal s), F2 y ∂μ := by
          refine setIntegral_congr_fun isOpen_eball.measurableSet fun y hy ↦ ?_
          have h1 := hη1 y (eball_subset_closedEBall hy)
          have hyt : y ∈ tsupport η := subset_tsupport _ (by rw [mem_support, h1]; norm_num)
          simp only [hF2, h1, one_pow, one_mul, rgrad_congr (hKH y hyt)]
      _ ≤ ∫ y, F2 y ∂μ := setIntegral_le_integral hI2
          (Eventually.of_forall fun y ↦ by positivity)
  have e : 4 * (c * μ.real B) = 64 / s ^ 2 * A ^ 2 * μ.real B := by
    rw [hc]; field_simp; ring
  rw [← measureReal_def]
  linarith

end IntermediateCurvature
