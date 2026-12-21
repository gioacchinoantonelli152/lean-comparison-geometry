module

public import RicciGeometry.HeatMinimal.MarkovChainAux

/-!
# `H¹₀` chain rule

For `IsH10Limit μ U v` with `v` smooth on the open set `U` (so that `∇v = rgrad v` is the classical
gradient on `U`):

* `hmIsH10Limit_comp_smooth`: `Φ ∘ v` is again an `H¹₀` limit when `Φ` is smooth, `Φ 0 = 0` and
  `Φ'` is bounded.  Approximants `Φ ∘ φ_k` (a shifted tail of the sequence), `L²` convergence by the
  Lipschitz bound, gradient convergence by dominated convergence along a.e.-convergent subsequences
  (`hm_comp_smooth_tendsto`).  Uses `∇v ∈ L²(U)`, which follows from the definition and the Riemannian
  volume hypothesis.
* `hmIsH10Limit_mul_smooth`: `h * v` is an `H¹₀` limit when `h` is smooth and `h`, `∇h` are bounded on
  `U`.  Approximants `h φ_k`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Manifold Bundle Filter Metric Function
open scoped ENNReal NNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {U : Set M}

/-- **`H¹₀` chain rule.** If `v ∈ H¹₀(U)` is smooth on the open set `U`, and `Φ` is smooth with
`Φ 0 = 0` and `|Φ'| ≤ L`, then `Φ ∘ v ∈ H¹₀(U)`. -/
theorem hmIsH10Limit_comp_smooth (hμ : IsRiemannianVolume n M μ) (hU : IsOpen U) {v : M → ℝ}
    (hv : IsH10Limit (n := n) μ U v) (hvs : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ v U)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΦ0 : Φ 0 = 0) {L : ℝ} (hL : ∀ t, |deriv Φ t| ≤ L) :
    IsH10Limit (n := n) μ U (Φ ∘ v) := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hUm := hU.measurableSet
  have hvm := hm_aesm_of_isH10Limit hv
  obtain ⟨φ, hφ, hi0, hi1, h0, h1⟩ := hv
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have hL' : ∀ t, ‖deriv Φ t‖ ≤ ((L.toNNReal : ℝ≥0) : ℝ) := fun t ↦ by
    rw [Real.coe_toNNReal _ hL0, Real.norm_eq_abs]; exact hL t
  have hΦc : Continuous Φ := hΦ.continuous
  -- `∇v ∈ L²(U)`
  have hφ2 : ∀ k, IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) (φ k) x‖ ^ 2) U μ := fun k ↦
    (integrable_norm_rgrad_sq_of_isTestFnOn hμ (hφ k).1 (hφ k).2.1).integrableOn
  have hv2 : IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) v x‖ ^ 2) U μ := by
    refine Integrable.mono' (((hφ2 0).const_mul 2).add ((hi1 0).const_mul 2))
      (aestronglyMeasurable_norm_rgrad_sq v) (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := norm_sq_le_of_sub (rgrad (E := 𝔼 n) v y) (rgrad (E := 𝔼 n) (φ 0) y) one_pos
    rw [norm_sub_rev] at this
    simp only [Pi.add_apply]
    linarith
  -- the hypotheses in `lintegral` form
  have hI0 : ∀ k, Integrable (fun x ↦ ‖φ k x - v x‖ ^ 2) (μ.restrict U) := fun k ↦
    (hi0 k).congr (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hI1 : ∀ k, Integrable (fun x ↦ ‖rgrad (E := 𝔼 n) (φ k) x - rgrad (E := 𝔼 n) v x‖ ^ 2)
      (μ.restrict U) := hi1
  have hL1 : Tendsto (fun k ↦ ∫⁻ x in U, ‖φ k x - v x‖ₑ ^ 2 ∂μ) atTop (𝓝 0) := by
    simp_rw [hm_lintegral_sq_eq_ofReal (hI0 _)]
    have := (ENNReal.continuous_ofReal.tendsto 0).comp h0
    rw [ENNReal.ofReal_zero] at this
    refine this.congr fun k ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hL2 : Tendsto (fun k ↦ ∫⁻ x in U,
      ‖rgrad (E := 𝔼 n) (φ k) x - rgrad (E := 𝔼 n) v x‖ₑ ^ 2 ∂μ) atTop (𝓝 0) := by
    simp_rw [hm_lintegral_sq_eq_ofReal (hI1 _)]
    have := (ENNReal.continuous_ofReal.tendsto 0).comp h1
    rw [ENNReal.ofReal_zero] at this
    exact this
  have hV2 : ∫⁻ x in U, ‖rgrad (E := 𝔼 n) v x‖ₑ ^ 2 ∂μ < ⊤ := by
    rw [hm_lintegral_sq_eq_ofReal hv2]; exact ENNReal.ofReal_lt_top
  have hV' : AEMeasurable (fun x ↦ ‖rgrad (E := 𝔼 n) v x‖ₑ) (μ.restrict U) :=
    by simpa only [enorm_norm] using
      (aestronglyMeasurable_norm_rgrad (n := n) v (ν := μ.restrict U)).aemeasurable.enorm
  obtain ⟨hA, hB⟩ := hm_comp_smooth_tendsto (n := n) hUm (u := v)
    (V := fun x ↦ rgrad (E := 𝔼 n) v x) (w := φ) (fun k ↦ (hφ k).1) hL1 hL2 hV2
    hvm.aemeasurable hV' hΦ hL'
  have hB' : Tendsto (fun k ↦ ∫⁻ x in U, ‖rgrad (E := 𝔼 n) (fun x ↦ Φ (φ k x)) x -
      rgrad (E := 𝔼 n) (Φ ∘ v) x‖ₑ ^ 2 ∂μ) atTop (𝓝 0) := by
    refine hB.congr fun k ↦ setLIntegral_congr_fun hUm fun x hx ↦ ?_
    have hd : MDiffAt v x :=
      ((hvs.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
    have := rgrad_comp (E := 𝔼 n) (hΦ.differentiable (by simp) (v x)) hd
    simp only [Function.comp_def]
    rw [this]
  -- finiteness from some index on
  obtain ⟨N1, hN1⟩ := hm_exists_finite_of_tendsto hA
  obtain ⟨N2, hN2⟩ := hm_exists_finite_of_tendsto hB'
  set N := max N1 N2
  have mA : ∀ k, AEStronglyMeasurable (fun x ↦ ‖Φ (φ k x) - Φ (v x)‖ ^ 2) (μ.restrict U) :=
    fun k ↦ (continuous_pow 2).comp_aestronglyMeasurable
      (((hΦc.comp (hφ k).1.continuous).aestronglyMeasurable.sub
        (hΦc.comp_aestronglyMeasurable hvm)).norm)
  obtain ⟨iA, tA⟩ := hm_tail_sq_tendsto (N := N) (g := fun k x ↦ Φ (φ k x) - Φ (v x)) mA
    (fun k hk ↦ hN1 k ((le_max_left _ _).trans hk)) hA
  obtain ⟨iB, tB⟩ := hm_tail_sq_tendsto (N := N)
    (g := fun k x ↦ rgrad (E := 𝔼 n) (fun x ↦ Φ (φ k x)) x - rgrad (E := 𝔼 n) (Φ ∘ v) x)
    (fun k ↦ hm_aesm_norm_rgrad_sub_sq _ _)
    (fun k hk ↦ hN2 k ((le_max_right _ _).trans hk)) hB'
  refine ⟨fun k x ↦ Φ (φ (k + N) x), fun k ↦ ⟨hΦ.comp_contMDiff (hφ _).1,
    (hφ _).2.1.comp_left hΦ0, (tsupport_comp_subset hΦ0 _).trans (hφ _).2.2⟩, fun k ↦ ?_,
    fun k ↦ ?_, ?_, ?_⟩
  · refine (iA k).congr (Eventually.of_forall fun x ↦ ?_)
    simp [Real.norm_eq_abs, sq_abs]
  · exact iB k
  · refine tA.congr fun k ↦ integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [Real.norm_eq_abs, sq_abs]
  · exact tB

/-- **`H¹₀` product rule with a smooth factor.** If `v ∈ H¹₀(U)` is smooth on the open set `U`,
`h` is smooth on `M`, and `h`, `‖∇h‖` are bounded on `U`, then `h * v ∈ H¹₀(U)`. -/
theorem hmIsH10Limit_mul_smooth (hU : IsOpen U) {v : M → ℝ}
    (hv : IsH10Limit (n := n) μ U v) (hvs : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ v U) {h : M → ℝ}
    (hh : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h)
    (hb : ∃ B : ℝ, ∀ x ∈ U, |h x| ≤ B ∧ ‖rgrad (E := 𝔼 n) h x‖ ≤ B) :
    IsH10Limit (n := n) μ U (h * v) := by
  have hUm := hU.measurableSet
  have hvm := hm_aesm_of_isH10Limit hv
  obtain ⟨φ, hφ, hi0, hi1, h0, h1⟩ := hv
  obtain ⟨B0, hB0⟩ := hb
  set B := max B0 0 with hBdef
  have hB0' : 0 ≤ B := le_max_right _ _
  have hbh : ∀ x ∈ U, |h x| ≤ B := fun x hx ↦ (hB0 x hx).1.trans (le_max_left _ _)
  have hbg : ∀ x ∈ U, ‖rgrad (E := 𝔼 n) h x‖ ≤ B := fun x hx ↦ (hB0 x hx).2.trans (le_max_left _ _)
  have hhc : Continuous h := hh.continuous
  have hmd : ∀ x ∈ U, MDiffAt v x := fun x hx ↦
    (hvs.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  -- pointwise identity and bound on `U`
  have hgrad : ∀ k, ∀ x ∈ U,
      rgrad (E := 𝔼 n) (h * φ k) x - rgrad (E := 𝔼 n) (h * v) x =
        h x • (rgrad (E := 𝔼 n) (φ k) x - rgrad (E := 𝔼 n) v x) +
          (φ k x - v x) • rgrad (E := 𝔼 n) h x := fun k x hx ↦ by
    have hh1 : MDiffAt h x := (hh x).mdifferentiableAt (by simp)
    have hφ1 : MDiffAt (φ k) x := ((hφ k).1 x).mdifferentiableAt (by simp)
    have e1 := rgrad_mul (E := 𝔼 n) hh1 hφ1
    have e2 := rgrad_mul (E := 𝔼 n) hh1 (hmd x hx)
    change rgrad (E := 𝔼 n) (fun z ↦ h z * φ k z) x - rgrad (E := 𝔼 n) (fun z ↦ h z * v z) x = _
    rw [e1, e2, smul_sub, sub_smul]
    abel
  have hbnd : ∀ k, ∀ x ∈ U,
      ‖rgrad (E := 𝔼 n) (h * φ k) x - rgrad (E := 𝔼 n) (h * v) x‖ ^ 2 ≤
        2 * B ^ 2 * ‖rgrad (E := 𝔼 n) (φ k) x - rgrad (E := 𝔼 n) v x‖ ^ 2 +
          2 * B ^ 2 * (φ k x - v x) ^ 2 := fun k x hx ↦ by
    rw [hgrad k x hx]
    have h1 : ‖h x • (rgrad (E := 𝔼 n) (φ k) x - rgrad (E := 𝔼 n) v x) +
        (φ k x - v x) • rgrad (E := 𝔼 n) h x‖ ≤
        B * ‖rgrad (E := 𝔼 n) (φ k) x - rgrad (E := 𝔼 n) v x‖ + B * |φ k x - v x| := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hbh x hx) (norm_nonneg _)
      · rw [norm_smul, Real.norm_eq_abs, mul_comm B]
        exact mul_le_mul_of_nonneg_left (hbg x hx) (abs_nonneg _)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 := sq_abs (φ k x - v x)
    nlinarith [sq_nonneg (B * ‖rgrad (E := 𝔼 n) (φ k) x - rgrad (E := 𝔼 n) v x‖ -
      B * |φ k x - v x|)]
  have hfn : ∀ k, ∀ x ∈ U, (h x * φ k x - (h * v) x) ^ 2 ≤ B ^ 2 * (φ k x - v x) ^ 2 :=
    fun k x hx ↦ by
    have : h x * φ k x - (h * v) x = h x * (φ k x - v x) := by simp [Pi.mul_apply]; ring
    rw [this, mul_pow]
    have hb2 := pow_le_pow_left₀ (abs_nonneg _) (hbh x hx) 2
    rw [sq_abs] at hb2
    exact mul_le_mul_of_nonneg_right hb2 (sq_nonneg _)
  have hmv : AEStronglyMeasurable (h * v) (μ.restrict U) := hhc.aestronglyMeasurable.mul hvm
  refine ⟨fun k x ↦ h x * φ k x, fun k ↦ ⟨hh.mul (hφ k).1, (hφ k).2.1.mul_left,
    (tsupport_mul_subset_right).trans (hφ k).2.2⟩, fun k ↦ ?_, fun k ↦ ?_, ?_, ?_⟩
  · refine Integrable.mono' ((hi0 k).const_mul (B ^ 2)) ?_ ?_
    · exact (continuous_pow 2).comp_aestronglyMeasurable
        ((hhc.mul (hφ k).1.continuous).aestronglyMeasurable.sub hmv)
    · refine (ae_restrict_iff' hUm).2 (Eventually.of_forall fun x hx ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hfn k x hx
  · refine Integrable.mono' (((hi1 k).const_mul (2 * B ^ 2)).add ((hi0 k).const_mul (2 * B ^ 2)))
      (hm_aesm_norm_rgrad_sub_sq (h * φ k) (h * v)) ?_
    refine (ae_restrict_iff' hUm).2 (Eventually.of_forall fun x hx ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hbnd k x hx
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h0.const_mul (B ^ 2)) (fun k ↦ integral_nonneg fun x ↦ sq_nonneg _) fun k ↦ ?_
    rw [← integral_const_mul]
    exact setIntegral_mono_on (by
      refine Integrable.mono' ((hi0 k).const_mul (B ^ 2)) ?_ ?_
      · exact (continuous_pow 2).comp_aestronglyMeasurable
          ((hhc.mul (hφ k).1.continuous).aestronglyMeasurable.sub hmv)
      · refine (ae_restrict_iff' hUm).2 (Eventually.of_forall fun x hx ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hfn k x hx) ((hi0 k).const_mul (B ^ 2)) hUm (hfn k)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (h1.const_mul (2 * B ^ 2)).add (h0.const_mul (2 * B ^ 2)))
      (fun k ↦ integral_nonneg fun x ↦ sq_nonneg _) fun k ↦ ?_
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      ((hi1 k).const_mul _) ((hi0 k).const_mul _)]
    refine setIntegral_mono_on ?_ (((hi1 k).const_mul _).add ((hi0 k).const_mul _)) hUm (hbnd k)
    refine Integrable.mono' (((hi1 k).const_mul (2 * B ^ 2)).add ((hi0 k).const_mul (2 * B ^ 2)))
      (hm_aesm_norm_rgrad_sub_sq (h * φ k) (h * v)) ?_
    refine (ae_restrict_iff' hUm).2 (Eventually.of_forall fun x hx ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hbnd k x hx

end RicciGeometry
