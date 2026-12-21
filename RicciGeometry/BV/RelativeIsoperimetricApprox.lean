module

public import RicciGeometry.BV.RelativeIsoperimetricLimit
public import RicciGeometry.BV.CoareaLipschitz
public import RicciGeometry.BV.Lsc

/-!
# The oscillation of `χ_E` on a ball (proof of Theorem 15.1)

`oscillation_indicator_le`: if `P(E; B_R(p)) < T` then
`∫_B |χ_E - θ|^q ≤ |B| (C R T / |B|)^q`, `θ = |E ∩ B| / |B|`, `q = n/(n-1)`, `C = sobPoincConst n (kR²)`.

Proof: Definition 6.8 approximants `u_j` with `∫_B |∇u_j| < T` (`exists_isLipApprox_lt`), truncated by
`ramp` to `v_j ∈ [0,1]`; the local Sobolev–Poincaré inequality for locally Lipschitz functions
for `v_j`; then `j → ∞` through the inequality `y^q ≤ x^q + q|y - x|` on `[0,1]` and the
limit lemma `tendsto_lintegral_eball` (no a.e. convergence needed).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace RicciGeometry

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

theorem oscillation_indicator_le [CompleteSpace M] [ConnectedSpace M] (hn : 2 ≤ n) {k : ℝ}
    (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) {R : ℝ} (hR : 0 < R) {E : Set M}
    (hE : MeasurableSet E) {T : ℝ}
    (hT : perimeterIn n μ E (eball p (ENNReal.ofReal R)) < ENNReal.ofReal T) :
    ∫ x in eball p (ENNReal.ofReal R),
        |E.indicator (1 : M → ℝ) x - μ.real (E ∩ eball p (ENNReal.ofReal R)) /
          μ.real (eball p (ENNReal.ofReal R))| ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ ≤
      μ.real (eball p (ENNReal.ofReal R)) *
        (sobPoincConst n (k * R ^ 2) * R * T / μ.real (eball p (ENNReal.ofReal R))) ^
          ((n : ℝ) / ((n : ℝ) - 1)) := by
  classical
  have hlf : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set B := eball p (ENNReal.ofReal R) with hB
  set q : ℝ := (n : ℝ) / ((n : ℝ) - 1) with hq_def
  have hq : 1 ≤ q := one_le_hedbergExp hn
  have hq0 : 0 < q := by linarith
  set χ : M → ℝ := E.indicator (1 : M → ℝ) with hχ
  have hBm : MeasurableSet B := isOpen_eball.measurableSet
  have hBfin : μ B ≠ ⊤ := measure_eball_lt_top_of_connected hμ p R
  have hV0 : 0 < μ.real B := ENNReal.toReal_pos (measure_eball_pos hμ p hR).ne' hBfin
  set V := μ.real B with hV
  have hT0 : 0 < T := by
    have : 0 < ENNReal.ofReal T := lt_of_le_of_lt zero_le hT
    exact ENNReal.ofReal_pos.1 this
  have : IsFiniteMeasure (μ.restrict B) := ⟨by simpa [Measure.restrict_apply_univ] using hBfin.lt_top⟩
  obtain ⟨u, hu, hlt⟩ := exists_isLipApprox_lt hT
  set v : ℕ → M → ℝ := fun j x ↦ ramp 1 0 (u j x) with hv
  have hv_loc : ∀ j, LocallyLipschitzOn B (v j) := fun j ↦
    locallyLipschitzOn_ramp_comp one_pos 0 (hu.1 j)
  have hv0 : ∀ j x, 0 ≤ v j x := fun j x ↦ ramp_nonneg _ _ _
  have hv1 : ∀ j x, v j x ≤ 1 := fun j x ↦ ramp_le_one _ _ _
  have hχ0 : ∀ x, 0 ≤ χ x := fun x ↦ by by_cases h : x ∈ E <;> simp [hχ, h]
  have hχ1 : ∀ x, χ x ≤ 1 := fun x ↦ by by_cases h : x ∈ E <;> simp [hχ, h]
  have hχm : Measurable χ := measurable_one.indicator hE
  have hvm : ∀ j, AEStronglyMeasurable (v j) (μ.restrict B) := fun j ↦
    (hv_loc j).continuousOn.aestronglyMeasurable hBm
  have hbd : ∀ {f : M → ℝ}, AEStronglyMeasurable f (μ.restrict B) → (∀ x, ‖f x‖ ≤ 1) →
      IntegrableOn f B μ := fun hf hb ↦
    Integrable.of_bound (μ := μ.restrict B) hf 1 (ae_of_all _ hb)
  have hvi : ∀ j, IntegrableOn (v j) B μ := fun j ↦ hbd (hvm j) fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hv0 j x)]; exact hv1 j x
  have hχi : IntegrableOn χ B μ := hbd hχm.aestronglyMeasurable fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hχ0 x)]; exact hχ1 x
  -- gradients
  have hgrad_le : ∀ j, ∀ᵐ x ∂μ.restrict B,
      ‖rgrad (E := 𝔼 n) (v j) x‖ ≤ ‖rgrad (E := 𝔼 n) (u j) x‖ := fun j ↦ by
    filter_upwards [ae_mdifferentiableAt_of_locallyLipschitzOn hμ isOpen_eball (hu.1 j),
      ae_restrict_mem hBm] with x hx hxB
    have hc : ContinuousAt (u j) x :=
      (hu.1 j).continuousOn.continuousAt (isOpen_eball.mem_nhds hxB)
    refine (norm_rgrad_ramp_le one_pos 0 hc hx).trans ?_
    split_ifs
    · simp
    · exact norm_nonneg _
  have hgl : ∀ j, ∫⁻ x in B, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (v j) x‖ ∂μ < ENNReal.ofReal T :=
    fun j ↦ lt_of_le_of_lt (lintegral_mono_ae ((hgrad_le j).mono fun x hx ↦
      ENNReal.ofReal_le_ofReal hx)) (hlt j)
  have hgi : ∀ j, IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) (v j) x‖) B μ := fun j ↦
    ⟨aestronglyMeasurable_norm_rgrad _, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun x ↦ norm_nonneg _)).2 ((hgl j).trans ENNReal.ofReal_lt_top)⟩
  have hgint : ∀ j, ∫ x in B, ‖rgrad (E := 𝔼 n) (v j) x‖ ∂μ ≤ T := fun j ↦ by
    have h1 := ofReal_integral_eq_lintegral_ofReal (hgi j)
      (Eventually.of_forall fun x ↦ norm_nonneg _)
    have := (hgl j).le
    rw [← h1, ENNReal.ofReal_le_ofReal_iff hT0.le] at this
    exact this
  set C := sobPoincConst n (k * R ^ 2) with hC
  have hC0 : 0 < C := sobPoincConst_pos n _
  set W := (C * R * T / V) ^ q with hW
  -- averages of the truncations
  set c : ℕ → ℝ := fun j ↦ ⨍ y in B, v j y ∂μ with hc
  have hc01 : ∀ j, 0 ≤ c j ∧ c j ≤ 1 := fun j ↦ by
    simp only [hc, setAverage_eq, smul_eq_mul]
    have h0 : 0 ≤ ∫ y in B, v j y ∂μ := setIntegral_nonneg hBm fun y _ ↦ hv0 j y
    have h1 : ∫ y in B, v j y ∂μ ≤ V := by
      calc ∫ y in B, v j y ∂μ ≤ ∫ y in B, (1 : ℝ) ∂μ :=
            integral_mono (hvi j) (integrable_const 1) fun y ↦ hv1 j y
        _ = V := by rw [setIntegral_const, smul_eq_mul, mul_one]
    exact ⟨by positivity, by rw [inv_mul_le_iff₀ hV0]; linarith⟩
  -- Poincaré for each truncation
  have hP : ∀ j, ∫ x in B, |v j x - c j| ^ q ∂μ ≤ V * W := fun j ↦ by
    obtain ⟨hint, hineq⟩ := sobolev_poincare_of_locallyLipschitzOn hn hk hRic hμ p hR (hv_loc j)
      (hvi j) (hgi j)
    have hineq' : (V⁻¹ * ∫ x in B, |v j x - c j| ^ q ∂μ) ^ (((n : ℝ) - 1) / n) ≤
        C * R * (V⁻¹ * ∫ x in B, ‖rgrad (E := 𝔼 n) (v j) x‖ ∂μ) := by
      have := hineq
      simp only [setAverage_eq, smul_eq_mul] at this
      have hcj : c j = V⁻¹ * ∫ y in B, v j y ∂μ := by
        simp only [hc, setAverage_eq, smul_eq_mul]
        rfl
      simp only [hcj]
      exact this
    set I := ∫ x in B, |v j x - c j| ^ q ∂μ with hI
    have hI0 : 0 ≤ I := setIntegral_nonneg hBm fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hx0 : 0 ≤ V⁻¹ * I := by positivity
    have hY : C * R * (V⁻¹ * ∫ x in B, ‖rgrad (E := 𝔼 n) (v j) x‖ ∂μ) ≤ C * R * T / V := by
      rw [mul_div_assoc, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hgint j) (by positivity))
        (by positivity)
    have h1 := hineq'.trans hY
    have h2 : V⁻¹ * I ≤ W := by
      have := Real.rpow_le_rpow (Real.rpow_nonneg hx0 _) h1 hq0.le
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hn1 : (n : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hrq : ((n : ℝ) - 1) / n * q = 1 := by rw [hq_def]; field_simp
      rwa [← Real.rpow_mul hx0, hrq, Real.rpow_one] at this
    rwa [inv_mul_le_iff₀ hV0] at h2
  -- the perimeter set
  set θ := μ.real (E ∩ B) / V with hθ
  have hEB : μ.real (E ∩ B) ≤ V := measureReal_mono inter_subset_right hBfin
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := (div_le_one hV0).2 hEB
  have hint_chi : ∫ x in B, χ x ∂μ = μ.real (E ∩ B) := by
    rw [hχ, integral_indicator_one (μ := μ.restrict B) hE, measureReal_restrict_apply hE]
  -- L¹ convergence of the truncations
  have hrampχ : ∀ x, ramp 1 0 (χ x) = χ x := fun x ↦ by
    by_cases h : x ∈ E <;> simp [hχ, h, ramp]
  have hpt : ∀ j x, ‖v j x - χ x‖ₑ ≤ ‖u j x - χ x‖ₑ := fun j x ↦ by
    have h := (lipschitzWith_ramp one_pos 0).dist_le_mul (u j x) (χ x)
    rw [hrampχ] at h
    simp only [inv_one, Real.toNNReal_one, NNReal.coe_one, one_mul, Real.dist_eq] at h
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs, hv] using h)
  have hδ : Tendsto (fun j ↦ ∫ x in B, ‖v j x - χ x‖ ∂μ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j ↦ ∫⁻ x in B, ‖v j x - χ x‖ₑ ∂μ) atTop (𝓝 0) := by
      refine tendsto_lintegral_eball hμ p hR (F := v) (g := χ) (fun j x ↦ ?_) (fun K hKB hK ↦ ?_)
      · rw [Real.norm_eq_abs, abs_le]
        have := hv0 j x; have := hv1 j x; have := hχ0 x; have := hχ1 x
        constructor <;> linarith
      · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hu.2 K hKB hK)
          (fun _ ↦ zero_le) (fun j ↦ lintegral_mono fun x ↦ hpt j x)
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    rw [ENNReal.toReal_zero] at h2
    exact h2.congr fun j ↦
      (integral_norm_eq_lintegral_enorm ((hvm j).sub hχm.aestronglyMeasurable)).symm
  -- the inequality for each `j`
  have hmain : ∀ j, ∫ x in B, |χ x - θ| ^ q ∂μ ≤
      V * W + 2 * q * ∫ x in B, ‖v j x - χ x‖ ∂μ := fun j ↦ by
    obtain ⟨hint, -⟩ := sobolev_poincare_of_locallyLipschitzOn hn hk hRic hμ p hR (hv_loc j)
      (hvi j) (hgi j)
    have hpt' : ∀ x, |χ x - θ| ^ q ≤
        |v j x - c j| ^ q + q * (‖v j x - χ x‖ + |θ - c j|) := fun x ↦ by
      obtain ⟨hc0, hc1⟩ := hc01 j
      have h1 : |χ x - θ| ≤ 1 := by
        have := hχ0 x; have := hχ1 x
        rw [abs_le]; constructor <;> linarith
      have h2 := rpow_le_rpow_add_mul_abs_sub (abs_nonneg (v j x - c j)) (abs_nonneg (χ x - θ))
        h1 hq
      refine h2.trans ?_
      gcongr
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
      rw [Real.norm_eq_abs]
      rw [abs_le]
      have := hv0 j x; have := hv1 j x; have := hχ0 x; have := hχ1 x
      rcases abs_cases (v j x - χ x) with h | h <;> rcases abs_cases (θ - c j) with h' | h' <;>
        constructor <;> linarith
    have hint1 : IntegrableOn (fun x ↦ ‖v j x - χ x‖) B μ := ((hvi j).sub hχi).norm
    have hint2 : Integrable (fun x ↦ ‖v j x - χ x‖ + |θ - c j|) (μ.restrict B) :=
      hint1.add (integrable_const _)
    have hint_rhs : Integrable (fun x ↦ |v j x - c j| ^ q + q * (‖v j x - χ x‖ + |θ - c j|))
        (μ.restrict B) := hint.add (hint2.const_mul q)
    have e : V * (θ - c j) = ∫ x in B, (χ x - v j x) ∂μ := by
      rw [integral_sub hχi (hvi j), hint_chi]
      simp only [hθ, hc, setAverage_eq, smul_eq_mul]
      rw [← hV]
      field_simp
    have hVθc : V * |θ - c j| ≤ ∫ x in B, ‖v j x - χ x‖ ∂μ := by
      calc V * |θ - c j| = |V * (θ - c j)| := by rw [abs_mul, abs_of_pos hV0]
        _ = ‖∫ x in B, (χ x - v j x) ∂μ‖ := by rw [e, Real.norm_eq_abs]
        _ ≤ ∫ x in B, ‖χ x - v j x‖ ∂μ := norm_integral_le_integral_norm _
        _ = ∫ x in B, ‖v j x - χ x‖ ∂μ := by simp only [norm_sub_rev]
    calc ∫ x in B, |χ x - θ| ^ q ∂μ
        ≤ ∫ x in B, (|v j x - c j| ^ q + q * (‖v j x - χ x‖ + |θ - c j|)) ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
            hint_rhs (ae_of_all _ hpt')
      _ = ∫ x in B, |v j x - c j| ^ q ∂μ + q * (∫ x in B, ‖v j x - χ x‖ ∂μ + V * |θ - c j|) := by
          rw [integral_add hint (hint2.const_mul q), integral_const_mul, integral_add hint1
            (integrable_const _), setIntegral_const, smul_eq_mul]
      _ ≤ V * W + 2 * q * ∫ x in B, ‖v j x - χ x‖ ∂μ := by
          have := hP j
          nlinarith
  have hlim : Tendsto (fun j ↦ V * W + 2 * q * ∫ x in B, ‖v j x - χ x‖ ∂μ) atTop
      (𝓝 (V * W + 2 * q * 0)) := tendsto_const_nhds.add (hδ.const_mul _)
  have := ge_of_tendsto hlim (Eventually.of_forall hmain)
  simpa using this

end RicciGeometry
