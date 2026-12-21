module

public import IntermediateCurvature.PDE.Dirichlet3

/-!
# Weak harmonicity of the limit and identification of its gradient

For a Dirichlet sequence `φ_k` for `h` on `U` (`IsDirichletSeq`):

* `IsDirichletSeq.l2`: `φ_k → limFn φ` `μ`-a.e. and in `L²(μ)`.
* `IsDirichletSeq.integral_mul_rlap_eq_zero`: `∫ (h + lim φ_k) Δf dμ = 0` for test functions `f`
  on `U` (weak harmonicity).
* `IsDirichletSeq.ae_chartGradLim_eq`: in each chart, the limit of the Euclidean gradients
  `∇(φ_k ∘ φ⁻¹)` is the gradient of `(u - h) ∘ φ⁻¹`, `u` the glued smooth representative.
* `IsDirichletSeq.ae_tendsto_norm_rgrad`: `‖∇φ_k - ∇φ_l‖² → ‖∇φ_k - ∇(u - h)‖²` `μ`-a.e. on `U`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace IntermediateCurvature.PDE

/-- Classical derivatives of functions `C¹` on an open set are weak derivatives there. -/
theorem hasWeakLineDerivOn_of_contDiffOn {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {Ω : Set V} (hΩ : IsOpen Ω) {f : V → ℝ} (hf : ContDiffOn ℝ 1 f Ω) (v : V) :
    HasWeakLineDerivOn Ω f v (fun x ↦ fderiv ℝ f x v) :=
  ⟨hf.continuousOn.locallyIntegrableOn hΩ.measurableSet,
    ((hf.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const).locallyIntegrableOn
      hΩ.measurableSet,
    fun ψ hψ ↦ integral_mul_fderiv_of_contDiffOn hΩ hf hψ v⟩

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  {U : Set M} {h : M → ℝ} {C : ℝ} {φ : ℕ → M → ℝ}

theorem integrable_sq_sub_of_isTestFnOn (hμ : IsRiemannianVolume n M μ) {f g : M → ℝ}
    (hf : IsTestFnOn (𝔼 n) U f) (hg : IsTestFnOn (𝔼 n) U g) :
    Integrable (fun x ↦ (f x - g x) ^ 2) μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hc : HasCompactSupport (fun x ↦ (f x - g x) ^ 2) :=
    (hf.2.1.sub hg.2.1).comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
  exact ((hf.1.continuous.sub hg.1.continuous).pow 2).integrable_of_hasCompactSupport hc

theorem integrable_norm_rgrad_sq_of_isTestFnOn (hμ : IsRiemannianVolume n M μ) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f) :
    Integrable (fun x ↦ ‖rgrad (E := 𝔼 n) f x‖ ^ 2) μ :=
  (integrable_inner_rgrad hμ hf hf hfc).congr
    (Eventually.of_forall fun z ↦ real_inner_self_eq_norm_sq _)

/-- `φ_k → lim φ_k` a.e. and in `L²(μ)`. -/
theorem IsDirichletSeq.l2 (hμ : IsRiemannianVolume n M μ)
    (hD : IsDirichletSeq (n := n) μ U h C φ) (hC : 0 ≤ C) :
    (∀ᵐ x ∂μ, Tendsto (fun k ↦ φ k x) atTop (𝓝 (limFn φ x))) ∧
      Tendsto (fun k ↦ eLpNorm (φ k - limFn φ) 2 μ) atTop (𝓝 0) :=
  limUnder_ae_and_tendsto_eLpNorm (μ := μ) (f := φ)
    (fun k ↦ (hD.1 k).1.continuous.aestronglyMeasurable) hC
    (fun k l ↦ by
      simp_rw [Real.norm_eq_abs, sq_abs]
      exact integrable_sq_sub_of_isTestFnOn hμ (hD.1 k) (hD.1 l))
    (fun N k l hk hl ↦ by
      simp_rw [Real.norm_eq_abs, sq_abs]
      exact hD.2.1 N k l hk hl)

/-- **Weak harmonicity** of `h + lim φ_k`. -/
theorem IsDirichletSeq.integral_mul_rlap_eq_zero [SigmaCompactSpace M]
    (hμ : IsRiemannianVolume n M μ) (hD : IsDirichletSeq (n := n) μ U h C φ) (hC : 0 ≤ C)
    (hh : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h) {f : M → ℝ} (hf : IsTestFnOn (𝔼 n) U f) :
    ∫ z, (h + limFn φ) z * rlap (𝔼 n) f z ∂μ = 0 := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set K := tsupport f with hKdef
  have hK : IsCompact K := hf.2.1
  have hθc : Continuous (rlap (𝔼 n) f) := continuous_rlap (hf.1.of_le (by simp))
  have hθ0 : ∀ x ∉ K, rlap (𝔼 n) f x = 0 := fun x hx ↦ rlap_eq_zero_of_notMem_tsupport hx
  have hθcs : HasCompactSupport (rlap (𝔼 n) f) := HasCompactSupport.intro hK hθ0
  obtain ⟨Λ, hΛ⟩ := hθc.bounded_above_of_compact_support hθcs
  -- the `φ_k` part
  have hk : ∀ k, ∫ z, φ k z * rlap (𝔼 n) f z ∂μ = -dirE (n := n) μ (φ k) f := fun k ↦
    integral_mul_rlap hμ ((hD.1 k).1.of_le (by simp)) (hf.1.of_le (by simp)) (hD.1 k).2.1
      fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  -- the `h` part, through a cut-off
  obtain ⟨η, hη, hηc, -, -, W, hWo, hKW, hη1⟩ :=
    exists_cutoff_manifold (E := 𝔼 n) hK isOpen_univ (subset_univ _)
  have hηh : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (fun x ↦ η x * h x) := hη.mul hh
  have hhpart : ∫ z, h z * rlap (𝔼 n) f z ∂μ = -dirE (n := n) μ h f := by
    have e1 := integral_mul_rlap hμ (hηh.of_le (by simp)) (hf.1.of_le (by simp)) hηc
      fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
    have e2 : ∫ z, h z * rlap (𝔼 n) f z ∂μ = ∫ z, (η z * h z) * rlap (𝔼 n) f z ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ K
        · simp [hη1 x (hKW hx)]
        · simp [hθ0 x hx])
    have e3 : ∫ z, ⟪rgrad (E := 𝔼 n) (fun x ↦ η x * h x) z, rgrad (E := 𝔼 n) f z⟫ ∂μ =
        dirE (n := n) μ h f := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ K
      · have hev : (fun x ↦ η x * h x) =ᶠ[𝓝 x] h := by
          filter_upwards [hWo.mem_nhds (hKW hx)] with y hy
          simp [hη1 y hy]
        simp only
        rw [rgrad_congr hev]
      · simp only
        rw [rgrad_eq_zero_of_notMem_tsupport (E := 𝔼 n) hx, inner_zero_right, inner_zero_right]
    rw [e2, e1, e3]
  -- convergence of `∫ φ_k Δf`
  obtain ⟨hae, hL2⟩ := hD.l2 hμ hC
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hL2K : Tendsto (fun k ↦ eLpNorm (φ k - limFn φ) 2 (μ.restrict K)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL2 (fun _ ↦ bot_le)
      fun k ↦ eLpNorm_mono_measure _ Measure.restrict_le_self
  have hmk : ∀ k, MemLp (φ k) 2 (μ.restrict K) := fun k ↦ by
    obtain ⟨B, hB⟩ := (hD.1 k).1.continuous.bounded_above_of_compact_support (hD.1 k).2.1
    exact MemLp.of_bound (hD.1 k).1.continuous.aestronglyMeasurable B (Eventually.of_forall hB)
  have hml : MemLp (limFn φ) 2 (μ.restrict K) :=
    memLp_of_tendsto_eLpNorm hmk (aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ (hmk k).aestronglyMeasurable) (ae_restrict_of_ae hae)) hL2K
  have hlim := tendsto_integral_inner_of_tendsto_eLpNorm hmk hml hθc.aestronglyMeasurable hΛ hL2K
  simp_rw [real_inner_eq_mul] at hlim
  have hsK : ∀ g : M → ℝ, ∫ z in K, g z * rlap (𝔼 n) f z ∂μ = ∫ z, g z * rlap (𝔼 n) f z ∂μ :=
    fun g ↦ setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hθ0 x hx]
  simp_rw [hsK, hk] at hlim
  have h2 : Tendsto (fun k ↦ -dirE (n := n) μ (φ k) f) atTop (𝓝 (dirE (n := n) μ h f)) := by
    have := (tendsto_const_nhds (x := dirE (n := n) μ h f)).sub (hD.2.2.2 f hf)
    simp only [sub_zero, sub_add_cancel_left] at this
    exact this
  have hlimval := tendsto_nhds_unique hlim h2
  -- integrability and conclusion
  have hi1 : Integrable (fun z ↦ h z * rlap (𝔼 n) f z) μ :=
    (hh.continuous.mul hθc).integrable_of_hasCompactSupport hθcs.mul_left
  have hi2 : Integrable (fun z ↦ limFn φ z * rlap (𝔼 n) f z) μ := by
    have hon : IntegrableOn (fun z ↦ limFn φ z * rlap (𝔼 n) f z) K μ := by
      refine Integrable.mono' ((hml.integrable one_le_two).norm.mul_const Λ)
        (hml.aestronglyMeasurable.mul hθc.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hΛ x) (norm_nonneg _)
    exact hon.integrable_of_forall_notMem_eq_zero fun x hx ↦ by simp [hθ0 x hx]
  simp_rw [Pi.add_apply, add_mul]
  rw [integral_add hi1 hi2, hhpart, hlimval]
  ring

end IntermediateCurvature.PDE
