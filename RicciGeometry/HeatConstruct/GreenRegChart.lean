module

public import RicciGeometry.Poisson.ChartRegularity

/-!
# Chart weak equation for a measurable right-hand side (heat-kernel construction)

* `heatGReg_ae_chart`: a `μ`-a.e. property holds Lebesgue-a.e. in a chart (the converse of IC
  `ae_source_of_ae_chart`).
* `heatGReg_integral_mul_pullFn`, `IsClosedPoissonSeq.heatGReg_chart_weak`: the statements of
  `integral_mul_pullFn` and `IsClosedPoissonSeq.chart_weak` for a *measurable*
  right-hand side (the proofs use only measurability, never smoothness, of `f`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- A `μ`-a.e. property holds Lebesgue-almost everywhere on the chart target. -/
theorem heatGReg_ae_chart (hμ : IsRiemannianVolume n M μ) (x₀ : M) {P : M → Prop}
    (h : ∀ᵐ z ∂μ, P z) :
    ∀ᵐ y, y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target → P ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) := by
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) x₀ with hφ
  have htm : MeasurableSet φ.target := (isOpen_extChartAt_target x₀).measurableSet
  rw [ae_iff] at h ⊢
  set N := toMeasurable μ {z | ¬ P z} with hNdef
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : μ N = 0 := by rw [hNdef, measure_toMeasurable]; exact h
  set A := φ.source ∩ N with hAdef
  have hA : MeasurableSet A := (isOpen_extChartAt_source x₀).measurableSet.inter hN
  have hA0 : μ A = 0 := measure_mono_null inter_subset_right hN0
  classical
  set g : (𝔼 n) → M := φ.target.piecewise φ.symm (fun _ ↦ x₀) with hg
  have hgm : Measurable g :=
    (continuousOn_extChartAt_symm x₀).measurable_piecewise continuousOn_const htm
  set S' : Set (𝔼 n) := φ.target ∩ g ⁻¹' N with hS'
  have hS'm : MeasurableSet S' := htm.inter (hgm hN)
  have himg : φ '' A = S' := by
    rw [φ.image_eq_target_inter_inv_preimage inter_subset_left]
    ext y
    simp only [mem_inter_iff, mem_preimage, hS', hg]
    constructor
    · rintro ⟨hy, -, h2⟩
      exact ⟨hy, by simpa [Set.piecewise, hy] using h2⟩
    · rintro ⟨hy, h2⟩
      exact ⟨hy, φ.map_target hy, by simpa [Set.piecewise, hy] using h2⟩
  have h1 : ∫⁻ y in S', ENNReal.ofReal √(chartGram x₀ y).det = 0 := by
    rw [← himg, ← hμ x₀ A hA inter_subset_left]
    exact hA0
  have hρm : AEMeasurable (fun y ↦ ENNReal.ofReal √(chartGram (n := n) x₀ y).det)
      (volume.restrict S') :=
    ((ENNReal.continuous_ofReal.comp_continuousOn
      (contDiffOn_sqrt_det_chartGram (M := M) x₀).continuousOn).aemeasurable htm).mono_measure
      (Measure.restrict_mono inter_subset_left le_rfl)
  rw [lintegral_eq_zero_iff' hρm, EventuallyEq, ae_restrict_iff' hS'm] at h1
  have hvol : volume S' = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h1] with y hy hyS
    have h2 := hy hyS
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at h2
    exact (Real.sqrt_pos.mpr (det_chartGram_pos hyS.1)).not_ge h2
  refine measure_mono_null (fun y hy ↦ ?_) hvol
  simp only [mem_ofPred_eq, not_imp] at hy
  refine ⟨hy.1, ?_⟩
  have : g y = φ.symm y := by simp [hg, hy.1]
  rw [mem_preimage, this]
  exact subset_toMeasurable _ _ hy.2

/-- `∫_M f · (ψ∘φ) dμ = ∫ √det g · (f∘Ψ) ψ dy` for a smooth `f` and a test function `ψ` on the
chart image of `U`. -/
theorem heatGReg_integral_mul_pullFn (hμ : IsRiemannianVolume n M μ) (x₀ : M) {U : Set M} {f : M → ℝ}
    (hf : Measurable f) {ψ : (𝔼 n) → ℝ}
    (hψ : IsTestFunctionOn (chartΩ (n := n) x₀ U) ψ) :
    ∫ z, f z * pullFn x₀ ψ z ∂μ =
      ∫ y, √(chartGram x₀ y).det * (f ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) * ψ y) := by
  have hP := isTestFnOn_pullFn x₀ hψ
  have hψT : tsupport ψ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := hψ.2.2.trans inter_subset_left
  have h0 : ∀ z ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source, f z * pullFn x₀ ψ z = 0 := fun z hz ↦ by
    rw [show pullFn x₀ ψ z = 0 from indicator_of_notMem hz _, mul_zero]
  have hR : ∫ y, √(chartGram x₀ y).det * (f ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) * ψ y) =
      ∫ y in (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target,
        √(chartGram x₀ y).det * (f ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) * ψ y) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hψT h)), mul_zero, mul_zero]).symm
  rw [integral_eq_chart hμ x₀ (h := fun z ↦ f z * pullFn x₀ ψ z)
    (hf.mul hP.1.continuous.measurable) h0, hR]
  refine setIntegral_congr_fun (isOpen_extChartAt_target x₀).measurableSet fun y hy ↦ ?_
  rw [pullFn_comp_symm x₀ ψ hy]

/-- **Chart transfer**: `lim φ_k ∘ φ⁻¹` is a weak solution of `div (A ∇w̃) = c √det g`. -/
theorem IsClosedPoissonSeq.heatGReg_chart_weak [CompactSpace M] (hμ : IsRiemannianVolume n M μ)
    {f : M → ℝ} (hf : Measurable f) {C : ℝ} {φ : ℕ → M → ℝ}
    (hD : IsClosedPoissonSeq (n := n) μ f C φ) (hC : 0 ≤ C) (x₀ : M) :
    HasWeakGradOn (chartΩ (n := n) x₀ (univ : Set M)) (limFn φ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm)
        (chartGradLim x₀ φ) ∧
      MemLpLoc (chartΩ (n := n) x₀ (univ : Set M)) 2 (limFn φ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) ∧
      MemLpLoc (chartΩ (n := n) x₀ (univ : Set M)) 2 (chartGradLim x₀ φ) ∧
      ∀ ψ, IsTestFunctionOn (chartΩ (n := n) x₀ (univ : Set M)) ψ →
        ∫ y, ⟪chartA x₀ y (chartGradLim x₀ φ y), gradient ψ y⟫ =
          -∫ y, f ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) * √(chartGram x₀ y).det * ψ y := by
  have hΩo : IsOpen (chartΩ (n := n) x₀ (univ : Set M)) := isOpen_chartΩ x₀ isOpen_univ
  have hΩT : chartΩ (n := n) x₀ (univ : Set M) ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := inter_subset_left
  have hTo := isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x₀
  have hconv : ∀ K, IsCompact K → K ⊆ chartΩ (n := n) x₀ (univ : Set M) → _ := fun K hK hKΩ ↦
    hD.chart_conv hμ hC x₀ hK (hKΩ.trans hΩT)
  have hu2 : MemLpLoc (chartΩ (n := n) x₀ (univ : Set M)) 2 (limFn φ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) :=
    fun K hKΩ hK ↦ (hconv K hK hKΩ).2.1
  have hG2 : MemLpLoc (chartΩ (n := n) x₀ (univ : Set M)) 2 (chartGradLim x₀ φ) := fun K hKΩ hK ↦
    (hconv K hK hKΩ).2.2.2.2.1
  refine ⟨fun v ↦ ⟨(hu2.mono_exponent (by norm_num)).locallyIntegrableOn hΩo,
    ((hG2.inner_const v).mono_exponent (by norm_num)).locallyIntegrableOn hΩo,
    fun ψ hψ ↦ ?_⟩, hu2, hG2, fun ψ hψ ↦ ?_⟩
  · -- the weak derivative identity
    set K := tsupport ψ with hKdef
    have hK : IsCompact K := hψ.2.1
    have hKΩ : K ⊆ chartΩ (n := n) x₀ (univ : Set M) := hψ.2.2
    obtain ⟨hmv, hmw, htv, hmg, hmG, htg, -⟩ := hconv K hK hKΩ
    set θ₁ : (𝔼 n) → ℝ := fun y ↦ fderiv ℝ ψ y v with hθ₁
    set θ₂ : (𝔼 n) → (𝔼 n) := fun y ↦ ψ y • v with hθ₂
    have hθ₁c : Continuous θ₁ :=
      (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hθ₂c : Continuous θ₂ := hψ.1.continuous.smul continuous_const
    have hθ₁K : tsupport θ₁ ⊆ K := tsupport_subset_of_eq_zero (isClosed_tsupport _) fun y hy ↦ by
      simp [hθ₁, (notMem_tsupport_iff_eventuallyEq.mp hy).fderiv_eq]
    have hθ₂K : tsupport θ₂ ⊆ K := tsupport_subset_of_eq_zero (isClosed_tsupport _) fun y hy ↦ by
      simp [hθ₂, image_eq_zero_of_notMem_tsupport hy]
    have hL : ∀ u : (𝔼 n) → ℝ, ∫ y, u y * fderiv ℝ ψ y v = ∫ y, ⟪u y, θ₁ y⟫ := fun u ↦ by
      simp_rw [real_inner_eq_mul]
      rfl
    have hR : ∀ G : (𝔼 n) → (𝔼 n), ∫ y, ⟪G y, v⟫ * ψ y = ∫ y, ⟪G y, θ₂ y⟫ := fun G ↦ by
      simp_rw [hθ₂, inner_smul_right, mul_comm]
    have hk : ∀ k, ∫ y, ⟪(φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y, θ₁ y⟫ =
        -∫ y, ⟪gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y, θ₂ y⟫ := fun k ↦ by
      rw [← hL, ← hR, integral_mul_fderiv_of_contDiffOn hTo
        ((contDiffOn_comp_extChartAt_symm (hD.1 k) x₀).of_le (by simp)) (hψ.mono hΩT) v]
      simp_rw [inner_gradient_apply']
    have hlim1 := tendsto_integral_inner_of_tsupport hK hmv hmw hθ₁c hθ₁K htv
    have hlim2 := (tendsto_integral_inner_of_tsupport hK hmg hmG hθ₂c hθ₂K htg).neg
    simp_rw [← hk] at hlim2
    rw [hL, hR]
    exact tendsto_nhds_unique hlim1 hlim2
  · -- the equation
    set K := tsupport ψ with hKdef
    have hK : IsCompact K := hψ.2.1
    have hKΩ : K ⊆ chartΩ (n := n) x₀ (univ : Set M) := hψ.2.2
    have hKT : K ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := hKΩ.trans hΩT
    obtain ⟨-, -, -, hmg, hmG, htg, -⟩ := hconv K hK hKΩ
    set θ₃ : (𝔼 n) → (𝔼 n) := fun y ↦ chartA x₀ y (gradient ψ y) with hθ₃
    have hgψ0 : ∀ y ∉ K, gradient ψ y = 0 := fun y hy ↦ by
      rw [(notMem_tsupport_iff_eventuallyEq.mp hy).gradient_eq]; simp [gradient]
    have hθ₃c : Continuous θ₃ := by
      refine continuous_iff_continuousAt.mpr fun y ↦ ?_
      by_cases hy : y ∈ K
      · exact (((contDiffOn_chartA x₀).continuousOn.continuousAt
          (hTo.mem_nhds (hKT hy))).clm_apply
          ((continuousOn_gradient isOpen_univ (hψ.1.contDiffOn.of_le (by simp))).continuousAt
            univ_mem))
      · have hev : θ₃ =ᶠ[𝓝 y] fun _ ↦ 0 := by
          filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hy] with y' hy'
          simp [hθ₃, hgψ0 y' hy']
        exact continuousAt_const.congr hev.symm
    have hθ₃K : tsupport θ₃ ⊆ K := tsupport_subset_of_eq_zero (isClosed_tsupport _) fun y hy ↦ by
      simp [hθ₃, hgψ0 y hy]
    have hsymm : ∀ (y : 𝔼 n) (a : 𝔼 n), ⟪chartA x₀ y a, gradient ψ y⟫ = ⟪a, θ₃ y⟫ := by
      intro y a
      by_cases hy : y ∈ K
      · exact inner_chartA_comm (hKT hy) a _
      · simp [hθ₃, hgψ0 y hy]
    have hP := isTestFnOn_pullFn x₀ hψ
    have hseq : ∀ k, dirE (n := n) μ (φ k) (pullFn x₀ ψ) =
        ∫ y, ⟪gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y, θ₃ y⟫ := fun k ↦ by
      rw [dirE_pullFn hμ x₀ (hD.1 k) hψ]
      simp_rw [hsymm]
    have hlim := (tendsto_integral_inner_of_tsupport hK hmg hmG hθ₃c hθ₃K htg).const_add
      (∫ z, f z * pullFn x₀ ψ z ∂μ)
    simp_rw [← hseq] at hlim
    have h0 := tendsto_nhds_unique (hD.2.2.2.2 _ hP.1) hlim
    have e1 : ∫ y, f ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) * √(chartGram x₀ y).det * ψ y =
        ∫ z, f z * pullFn x₀ ψ z ∂μ := by
      rw [heatGReg_integral_mul_pullFn hμ x₀ hf hψ]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp only
      ring
    simp_rw [hsymm]
    rw [e1]
    linarith


end RicciGeometry
