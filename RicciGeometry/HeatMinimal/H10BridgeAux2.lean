module

public import RicciGeometry.HeatMinimal.H10BridgeAux
public import IntermediateCurvature.PDE.H10Calculus2

/-!
# `H¹₀` bridge, auxiliary lemmas II

* `hm_tendsto_zero_of_young`, `hm_integrableOn_mul_of_sq`, `hm_abs_setIntegral_sub_mul_le`: real and
  `L²` helpers (Young-type bound for pairings on a set);
* `hm_aesm_of_isH10Limit`: an `IsH10Limit` function is a.e.-strongly measurable on `U`;
* `hm_continuousOn_rlap`: the Laplacian of a function smooth on an open set is continuous there;
* `hm_green_test`: Green's identity `∫_U ⟪∇φ, ∇p⟫ = -∫_U φ Δp` for a test function `φ` on `U` and `p`
  smooth on `U` (`[ConnectedSpace M]`, as in the IC lemmas it uses).
-/


@[expose] public section

noncomputable section

open Set MeasureTheory Manifold Bundle Filter Metric Function
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  {hμ : IsRiemannianVolume n M μ} {U : Set M}


/-! ### The pairing -/

/-- Real lemma: a sequence whose Young-type bound holds for all `s > 0` tends to `0`. -/
theorem hm_tendsto_zero_of_young {D e : ℕ → ℝ} {P : ℝ} (hP : 0 ≤ P)
    (he : Tendsto e atTop (𝓝 0))
    (h : ∀ k, ∀ s : ℝ, 0 < s → |D k| ≤ e k / (2 * s) + s / 2 * P) :
    Tendsto D atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hP1 : 0 < P + 1 := by linarith
  set s := ε / (P + 1) with hs
  have hs0 : 0 < s := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 he (s * ε) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  have h1 := h k s hs0
  have h2 := hN k hk
  rw [Real.dist_eq, sub_zero] at h2
  have h3 : e k < s * ε := (le_abs_self _).trans_lt h2
  have h4 : e k / (2 * s) < ε / 2 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  have h5 : s * P < ε := by
    rw [hs, div_mul_eq_mul_div, div_lt_iff₀ hP1]; nlinarith
  rw [Real.dist_eq, sub_zero]
  linarith

/-- Product of two `L²` functions is integrable. -/
theorem hm_integrableOn_mul_of_sq {f g : M → ℝ} {S : Set M}
    (hf : AEStronglyMeasurable f (μ.restrict S)) (hg : AEStronglyMeasurable g (μ.restrict S))
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) S μ) (hg2 : IntegrableOn (fun x ↦ g x ^ 2) S μ) :
    IntegrableOn (fun x ↦ f x * g x) S μ := by
  refine Integrable.mono' ((hf2.add hg2).div_const 2) (hf.mul hg)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]

/-- Young-type bound for `L²` pairings on a set. -/
theorem hm_abs_setIntegral_sub_mul_le {f g h : M → ℝ} {S : Set M}
    (hf : AEStronglyMeasurable f (μ.restrict S)) (hg : AEStronglyMeasurable g (μ.restrict S))
    (hh : AEStronglyMeasurable h (μ.restrict S))
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) S μ) (hg2 : IntegrableOn (fun x ↦ g x ^ 2) S μ)
    (hh2 : IntegrableOn (fun x ↦ h x ^ 2) S μ) {s : ℝ} (hs : 0 < s) :
    |∫ x in S, f x * h x ∂μ - ∫ x in S, g x * h x ∂μ| ≤
      (∫ x in S, (f x - g x) ^ 2 ∂μ) / (2 * s) + s / 2 * ∫ x in S, h x ^ 2 ∂μ := by
  have hfg2 : IntegrableOn (fun x ↦ (f x - g x) ^ 2) S μ := by
    refine Integrable.mono' ((hf2.const_mul 2).add (hg2.const_mul 2)) ((hf.sub hg).pow 2)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (f x + g x)]
  have h1 := hm_integrableOn_mul_of_sq hf hh hf2 hh2
  have h2 := hm_integrableOn_mul_of_sq hg hh hg2 hh2
  rw [← integral_sub h1 h2, ← integral_div, ← integral_const_mul,
    ← integral_add (hfg2.div_const _) (hh2.const_mul _)]
  refine (abs_integral_le_integral_abs).trans (integral_mono (h1.sub h2).abs
    ((hfg2.div_const _).add (hh2.const_mul _)) fun x ↦ ?_)
  simp only
  rw [← sub_mul, abs_mul]
  have := mul_le_young_half |f x - g x| |h x| hs
  rw [sq_abs, sq_abs] at this
  linarith

/-- An `H¹₀` limit is a.e.-strongly measurable on `U`. -/
theorem hm_aesm_of_isH10Limit {v : M → ℝ} (hv : IsH10Limit (n := n) μ U v) :
    AEStronglyMeasurable v (μ.restrict U) := by
  obtain ⟨φ, hφ, hi0, -, h0, -⟩ := hv
  have h1 : Tendsto (fun k ↦ eLpNorm (fun x ↦ (φ k x - v x) ^ 2) 1 (μ.restrict U)) atTop (𝓝 0) := by
    have e : ∀ k, eLpNorm (fun x ↦ (φ k x - v x) ^ 2) 1 (μ.restrict U) =
        ENNReal.ofReal (∫ x in U, (φ k x - v x) ^ 2 ∂μ) := fun k ↦ by
      rw [eLpNorm_one_eq_lintegral_enorm (hi0 k).1, ← ofReal_integral_norm_eq_lintegral_enorm (hi0 k)]
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        simp [Real.norm_eq_abs, sq_abs])
    simp_rw [e]
    have := (ENNReal.continuous_ofReal.tendsto 0).comp h0
    rw [ENNReal.ofReal_zero] at this
    exact this
  have hm : TendstoInMeasure (μ.restrict U) (fun k x ↦ (φ k x - v x) ^ 2) atTop 0 :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (by simpa using h1)
  obtain ⟨ns, -, hae⟩ := hm.exists_seq_tendsto_ae
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun i ↦ (hφ (ns i)).1.continuous.aestronglyMeasurable) ?_
  filter_upwards [hae] with x hx
  have h2 : Tendsto (fun i ↦ |φ (ns i) x - v x|) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hx
    rw [Real.sqrt_zero] at this
    exact this.congr fun i ↦ by simp [Real.sqrt_sq_eq_abs]
  rw [tendsto_iff_dist_tendsto_zero]
  exact h2.congr fun i ↦ (Real.dist_eq _ _).symm

/-- The Laplacian of a function smooth on an open set is continuous there. -/
theorem hm_continuousOn_rlap [ConnectedSpace M] (hU : IsOpen U) {p : M → ℝ}
    (hp : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ p U) : ContinuousOn (rlap (𝔼 n) p) U := by
  intro x hx
  obtain ⟨p', hp's, -, -, hp'eq⟩ := exists_global_eq_near hU (isCompact_singleton : IsCompact ({x} : Set M))
    (singleton_subset_iff.2 hx) hp
  have hev : ∀ᶠ y in 𝓝 x, p' =ᶠ[𝓝 y] p := (hp'eq x rfl).eventually_nhds
  refine ((continuous_rlap (hp's.of_le (by simp))).continuousAt.congr ?_).continuousWithinAt
  filter_upwards [hev] with y hy
  exact (rlap_congr ((hp's y).of_le (by simp)) hy.symm).symm

/-- **Green's identity for a test function against a function smooth on `U`.** -/
theorem hm_green_test [ConnectedSpace M] (hμ : IsRiemannianVolume n M μ) (hU : IsOpen U)
    {φ p : M → ℝ} (hφ : IsTestFnOn (𝔼 n) U φ) (hp : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ p U) :
    ∫ x in U, ⟪rgrad (E := 𝔼 n) φ x, rgrad (E := 𝔼 n) p x⟫ ∂μ =
      -∫ x in U, φ x * rlap (𝔼 n) p x ∂μ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  obtain ⟨p', hp's, hp'c, -, hp'eq⟩ := exists_global_eq_near hU hφ.2.1 hφ.2.2 hp
  have hX : ∫ x in U, ⟪rgrad (E := 𝔼 n) φ x, rgrad (E := 𝔼 n) p x⟫ ∂μ =
      ∫ x, ⟪rgrad (E := 𝔼 n) φ x, rgrad (E := 𝔼 n) p' x⟫ ∂μ := by
    rw [← integral_eq_setIntegral_of_tsupport hφ.2.2 fun y hy ↦ by
      rw [IntermediateCurvature.PDE.rgrad_eq_zero_of_notMem_tsupport hy, inner_zero_left]]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ tsupport φ
    · simp only [rgrad_congr_of_eventuallyEq (hp'eq y hy)]
    · simp only [IntermediateCurvature.PDE.rgrad_eq_zero_of_notMem_tsupport hy, inner_zero_left]
  have hY : ∫ x in U, φ x * rlap (𝔼 n) p x ∂μ = ∫ x, φ x * rlap (𝔼 n) p' x ∂μ := by
    rw [← integral_eq_setIntegral_of_tsupport hφ.2.2 fun y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ tsupport φ
    · simp only [rlap_congr ((hp's y).of_le (by simp)) (hp'eq y hy).symm]
    · simp only [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hg := integral_mul_rlap hμ (hφ.1.of_le (by simp)) (hp's.of_le (by simp)) hφ.2.1
    (fun z hz ↦ image_eq_zero_of_notMem_tsupport hz)
  rw [hX, hY, hg, neg_neg]

end RicciGeometry
