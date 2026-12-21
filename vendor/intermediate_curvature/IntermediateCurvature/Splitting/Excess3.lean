module

public import IntermediateCurvature.Splitting.Polarization3

/-!
# Step B' of Prop 2.2: from the replacement energy to `∫ |‖∇u‖² - 1|`

* **`ae_norm_rgrad_halfDiffFn_sq`**: for `b = halfDiffFn q₁ q₂ x` and
  `e = excessFn q₁ q₂`, `‖∇b‖² + ‖∇e‖²/4 = 1` almost everywhere (parallelogram law and
  `‖∇d_q‖ = 1` a.e.).
* **`abs_norm_sq_sub_one_le`** (pure algebra): if `‖b‖² + e = 1`, `e ≥ 0`, `θ > 0`, then
  `|‖a‖² - 1| ≤ (1 + 1/θ)‖a - b‖² + θ + e`.
* **`IsHarmonicRepl.integrableOn_norm_rgrad_sq`**: `‖∇u‖²` is integrable on `U` for a harmonic
  replacement (`u - β ∈ H¹₀(U)`, `β` smooth with compact support).
* **`setIntegral_abs_norm_rgrad_sq_sub_one_le`**: for `u` with `‖∇u‖²` integrable on `B_{16r}(x)`,
  `∫_{B_{8r}} |‖∇u‖² - 1| ≤ (1 + 1/θ) ∫_{B_{16r}} ‖∇u - ∇b‖² + θ μ(B_{8r}) + ¼ ∫_{B_{16r}} ‖∇e‖²`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Pure algebra: `|‖a‖² - 1| ≤ (1 + 1/θ)‖a - b‖² + θ + e` when `‖b‖² + e = 1`, `e ≥ 0`. -/
theorem abs_norm_sq_sub_one_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a b : V) {e θ : ℝ} (hθ : 0 < θ) (hb : ‖b‖ ^ 2 + e = 1) (he : 0 ≤ e) :
    |‖a‖ ^ 2 - 1| ≤ (1 + 1 / θ) * ‖a - b‖ ^ 2 + θ + e := by
  set d := a - b with hd
  have h1 : ‖a‖ ^ 2 = ‖d‖ ^ 2 + 2 * ⟪d, b⟫ + ‖b‖ ^ 2 := by
    rw [← norm_add_sq_real, hd, sub_add_cancel]
  have hb1 : ‖b‖ ≤ 1 := by nlinarith [norm_nonneg b]
  have h2 : |⟪d, b⟫| ≤ ‖d‖ :=
    (abs_real_inner_le_norm d b).trans (mul_le_of_le_one_right (norm_nonneg _) hb1)
  have h3 : 2 * ‖d‖ ≤ θ + ‖d‖ ^ 2 / θ := by
    have h0 : 0 ≤ (‖d‖ - θ) ^ 2 / θ := by positivity
    have e : (‖d‖ - θ) ^ 2 / θ = ‖d‖ ^ 2 / θ - 2 * ‖d‖ + θ := by field_simp; ring
    linarith
  have h4 : (1 + 1 / θ) * ‖d‖ ^ 2 = ‖d‖ ^ 2 + ‖d‖ ^ 2 / θ := by ring
  rw [abs_le] at h2
  rw [abs_le, h4]
  constructor <;> nlinarith [sq_nonneg ‖d‖]

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **`‖∇b‖² + ‖∇e‖²/4 = 1` a.e.** for the half difference `b` and the excess `e` of a pair. -/
theorem ae_norm_rgrad_halfDiffFn_sq (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) (x q₁ q₂ : M) :
    ∀ᵐ y ∂μ, ‖rgrad (E := 𝔼 n) (halfDiffFn q₁ q₂ x) y‖ ^ 2 +
      ‖rgrad (E := 𝔼 n) (excessFn q₁ q₂) y‖ ^ 2 / 4 = 1 := by
  filter_upwards [ae_norm_rgrad_distFn hn hμ q₁, ae_norm_rgrad_distFn hn hμ q₂,
    ae_mdifferentiableAt_of_lipschitzWith hμ (lipschitzWith_distFn q₁),
    ae_mdifferentiableAt_of_lipschitzWith hμ (lipschitzWith_distFn q₂)] with y h₁ h₂ d₁ d₂
  rw [rgrad_halfDiffFn d₁ d₂, rgrad_excessFn d₁ d₂]
  set g₁ := rgrad (E := 𝔼 n) (distFn q₁) y
  set g₂ := rgrad (E := 𝔼 n) (distFn q₂) y
  have hs : ‖(1 / 2 : ℝ) • (g₂ - g₁)‖ ^ 2 = ‖g₂ - g₁‖ ^ 2 / 4 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  rw [hs, norm_sub_sq_real, norm_add_sq_real, h₁, h₂, real_inner_comm g₂ g₁]
  ring

/-- `‖∇u‖²` is integrable on `U` for a harmonic replacement `u` of compactly supported data. -/
theorem IsHarmonicRepl.integrableOn_norm_rgrad_sq (hμ : IsRiemannianVolume n M μ) {U : Set M}
    (hU : IsOpen U) {β u : M → ℝ} (h : IsHarmonicRepl (n := n) μ U β u) :
    IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) u y‖ ^ 2) U μ := by
  obtain ⟨Kβ, hKβ⟩ := exists_lipschitzWith_of_contMDiff h.smooth_data h.supp_data
  have hβ2 : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) β y‖ ^ 2) U μ :=
    (integrable_norm_rgrad_sq_of_lipschitzWith hμ hKβ h.supp_data).integrableOn
  have hw2 := h.h10.integrableOn_norm_rgrad_sq hμ
  refine Integrable.mono' ((hw2.const_mul 2).add (hβ2.const_mul 2))
    (aestronglyMeasurable_norm_rgrad_sq u)
    ((ae_restrict_iff' hU.measurableSet).2 (Eventually.of_forall fun y hy ↦ ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hgw : rgrad (E := 𝔼 n) (u - β) y = rgrad (E := 𝔼 n) u y - rgrad (E := 𝔼 n) β y :=
    PDE.rgrad_sub (E := 𝔼 n) ((h.smooth.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
      ((h.smooth_data y).mdifferentiableAt (by simp))
  have e : rgrad (E := 𝔼 n) u y = rgrad (E := 𝔼 n) (u - β) y + rgrad (E := 𝔼 n) β y := by
    rw [hgw, sub_add_cancel]
  have := norm_add_le (rgrad (E := 𝔼 n) (u - β) y) (rgrad (E := 𝔼 n) β y)
  rw [← e] at this
  simp only [Pi.add_apply]
  nlinarith [norm_nonneg (rgrad (E := 𝔼 n) u y),
    sq_nonneg (‖rgrad (E := 𝔼 n) (u - β) y‖ - ‖rgrad (E := 𝔼 n) β y‖)]

/-- `‖∇e‖²` of the excess is integrable on every set of finite measure. -/
theorem integrableOn_norm_rgrad_excessFn_sq (q₁ q₂ : M) {S : Set M} (hS : μ S < ⊤) :
    IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) (excessFn q₁ q₂) y‖ ^ 2) S μ :=
  Measure.integrableOn_of_bounded (M := 4) hS.ne (aestronglyMeasurable_norm_rgrad_sq _)
    (Eventually.of_forall fun y ↦ by
      have h2 : ‖rgrad (E := 𝔼 n) (excessFn q₁ q₂) y‖ ≤ 2 := by
        have := norm_rgrad_le_of_lipschitzWith (E := 𝔼 n) (lipschitzWith_excessFn q₁ q₂) y
        simpa using this
      have h0 := norm_nonneg (rgrad (E := 𝔼 n) (excessFn q₁ q₂) y)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith)

/-- **From the replacement energy to the `L¹` gradient defect.** For `u` with `‖∇u‖²` integrable
on `B_{16r}(x)`, `b = halfDiffFn q₁ q₂ x`, `e = excessFn q₁ q₂` and `θ > 0`:
`∫_{B_{8r}} |‖∇u‖² - 1| ≤ (1 + 1/θ) ∫_{B_{16r}} ‖∇u - ∇b‖² + θ μ(B_{8r}) + ¼ ∫_{B_{16r}} ‖∇e‖²`. -/
theorem setIntegral_abs_norm_rgrad_sq_sub_one_le (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    {x q₁ q₂ : M} {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) {u : M → ℝ}
    (hu2 : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) u y‖ ^ 2)
      (eball x (ENNReal.ofReal (16 * r))) μ) :
    ∫ y in eball x (ENNReal.ofReal (8 * r)), |‖rgrad (E := 𝔼 n) u y‖ ^ 2 - 1| ∂μ ≤
      (1 + 1 / θ) * ∫ y in eball x (ENNReal.ofReal (16 * r)),
          ‖rgrad (E := 𝔼 n) u y - rgrad (E := 𝔼 n) (halfDiffFn q₁ q₂ x) y‖ ^ 2 ∂μ +
        θ * (μ (eball x (ENNReal.ofReal (8 * r)))).toReal +
        (∫ y in eball x (ENNReal.ofReal (16 * r)),
          ‖rgrad (E := 𝔼 n) (excessFn q₁ q₂) y‖ ^ 2 ∂μ) / 4 := by
  set U := eball x (ENNReal.ofReal (16 * r)) with hU
  set B8 := eball x (ENNReal.ofReal (8 * r)) with hB8
  have hB8U : B8 ⊆ U := eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith))
  have hUf : μ U < ⊤ := measure_eball_lt_top hμ x (16 * r)
  have hB8f : μ B8 < ⊤ := measure_eball_lt_top hμ x (8 * r)
  set b := halfDiffFn q₁ q₂ x with hb
  set e := excessFn q₁ q₂ with he
  obtain ⟨Kb, hKb⟩ := lipschitzWith_halfDiffFn q₁ q₂ x
  have hb2 : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) b y‖ ^ 2) U μ :=
    Measure.integrableOn_of_bounded (M := (Kb : ℝ) ^ 2) hUf.ne
      (aestronglyMeasurable_norm_rgrad_sq b) (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_rgrad_le_of_lipschitzWith hKb y) 2)
  have hd2 := integrableOn_norm_rgrad_sub_sq (μ := μ) hu2 hb2
  have he2 : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) e y‖ ^ 2) U μ :=
    integrableOn_norm_rgrad_excessFn_sq q₁ q₂ hUf
  set D : M → ℝ := fun y ↦ ‖rgrad (E := 𝔼 n) u y - rgrad (E := 𝔼 n) b y‖ ^ 2 with hD
  set G : M → ℝ := fun y ↦ ‖rgrad (E := 𝔼 n) e y‖ ^ 2 with hG
  have iD : IntegrableOn D B8 μ := hd2.mono_set hB8U
  have iG : IntegrableOn G B8 μ := he2.mono_set hB8U
  have iC : IntegrableOn (fun _ : M ↦ θ) B8 μ := integrableOn_const hB8f.ne
  have hint : IntegrableOn (fun y ↦ (1 + 1 / θ) * D y + θ + G y / 4) B8 μ :=
    ((iD.const_mul _).add iC).add (iG.div_const 4)
  have hmono : ∫ y in B8, |‖rgrad (E := 𝔼 n) u y‖ ^ 2 - 1| ∂μ ≤
      ∫ y in B8, ((1 + 1 / θ) * D y + θ + G y / 4) ∂μ := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun y ↦ abs_nonneg _) hint ?_
    filter_upwards [ae_restrict_of_ae (ae_norm_rgrad_halfDiffFn_sq hn hμ x q₁ q₂)] with y hy
    exact abs_norm_sq_sub_one_le _ _ hθ hy (by positivity)
  have eI : ∫ y in B8, ((1 + 1 / θ) * D y + θ + G y / 4) ∂μ =
      (1 + 1 / θ) * ∫ y in B8, D y ∂μ + θ * (μ B8).toReal + (∫ y in B8, G y ∂μ) / 4 := by
    rw [integral_add (f := fun y ↦ (1 + 1 / θ) * D y + θ) (g := fun y ↦ G y / 4)
        ((iD.const_mul _).add iC) (iG.div_const 4),
      integral_add (f := fun y ↦ (1 + 1 / θ) * D y) (g := fun _ ↦ θ) (iD.const_mul _) iC, integral_const_mul, setIntegral_const, smul_eq_mul,
      integral_div, measureReal_def]
    ring
  have hDle : ∫ y in B8, D y ∂μ ≤ ∫ y in U, D y ∂μ :=
    setIntegral_mono_set hd2 (Eventually.of_forall fun y ↦ sq_nonneg _)
      (Eventually.of_forall hB8U)
  have hGle : ∫ y in B8, G y ∂μ ≤ ∫ y in U, G y ∂μ :=
    setIntegral_mono_set he2 (Eventually.of_forall fun y ↦ sq_nonneg _)
      (Eventually.of_forall hB8U)
  have h1θ : 0 ≤ 1 + 1 / θ := by positivity
  rw [eI] at hmono
  nlinarith [mul_le_mul_of_nonneg_left hDle h1θ]

end IntermediateCurvature
