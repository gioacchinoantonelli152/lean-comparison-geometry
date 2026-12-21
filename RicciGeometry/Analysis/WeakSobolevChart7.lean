module

public import RicciGeometry.Analysis.WeakSobolevChart6

/-!
# Chart transfer: measurability of the chart components and the main theorem

The measurability of the coordinates `⟪W, ∂_i⟫` of the weak gradient `W` (a section, about which
`HasWeakGradOn` only records that its pairings with test fields are integrable) is recovered by
testing against the smooth coordinate fields `(ζ/√det g ∘ φ) · Dφ⁻¹ e_i` (`ζ = 1` on `φ(K)`).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

section Meas

variable {μ : Measure M} {x₀ : M} {Ω : Set M} {K : Set M} {f : M → ℝ}
  {W : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x}

/-- **Measurability of the chart components of a weak gradient.** -/
theorem aestronglyMeasurable_chartCoGrad (hμ : IsRiemannianVolume n M μ) (hΩ : IsOpen Ω)
    (hW : RicciGeometry.HasWeakGradOn μ Ω f W) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hKs : K ⊆ (chartAt (𝔼 n) x₀).source) (hWK : ∀ z ∉ K, W z = 0) :
    AEStronglyMeasurable (chartCoGrad (n := n) x₀ W) (volume : Measure (𝔼 n)) := by
  have hT : MeasurableSet (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
    (isOpen_extChartAt_target x₀).measurableSet
  have hKs' : K ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source := by rwa [extChartAt_source]
  have hKi : IsCompact ((extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt x₀).mono hKs')
  have hsub : (extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' K ⊆ chartΩ (n := n) x₀ Ω := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨(extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_source (hKs' hz), ?_⟩
    show (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm ((extChartAt 𝓘(ℝ, 𝔼 n) x₀) z) ∈ Ω
    rw [(extChartAt 𝓘(ℝ, 𝔼 n) x₀).left_inv (hKs' hz)]; exact hKΩ hz
  obtain ⟨ζ, hζ, O, hO, hCO, hζ1⟩ := exists_cutoff_near (isOpen_chartΩ x₀ hΩ) hKi hsub
  have hθ := isTestFunctionOn_div_sqrt hζ
  have hci : ∀ i : Fin n, AEStronglyMeasurable (fun y ↦
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) _
        (W ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
        (chartVec x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) (stdVec i)))
      (volume.restrict (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) := by
    intro i
    have hX := isTestFieldOn_chartTestField hθ (stdVec i)
    have h1 := (hW _ hX).1
    have hm := aestronglyMeasurable_comp_extChartAt_symm hμ x₀ h1.aestronglyMeasurable
    have hsq : ContinuousOn (fun y ↦ √(chartGram (n := n) x₀ y).det)
        (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
      (contDiffOn_sqrt_det_chartGram (n := n) (M := M) x₀).continuousOn
    refine ((hsq.aestronglyMeasurable hT).mul hm).congr
      (ae_restrict_of_forall_mem hT fun y hy ↦ ?_)
    simp only [Pi.mul_apply]
    rw [chartTestField_apply hy, real_inner_smul_right]
    have hg := (Real.sqrt_pos.2 (det_chartGram_pos (n := n) (M := M) hy)).ne'
    by_cases hyK : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' K
    · rw [hζ1 y (hCO hyK)]
      field_simp
    · have : W ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) = 0 :=
        hWK _ fun hz ↦ hyK ⟨_, hz, (extChartAt 𝓘(ℝ, 𝔼 n) x₀).right_inv hy⟩
      have h0 : ⟪W ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y),
          chartVec x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) (stdVec i)⟫ = 0 := by
        rw [this]; exact inner_zero_left _
      rw [h0]; ring
  change AEStronglyMeasurable ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).target.indicator fun y ↦ _) volume
  refine (aestronglyMeasurable_indicator_iff hT).2 ?_
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hci i).smul aestronglyMeasurable_const

end Meas

section Main

variable {μ : Measure M} {x₀ : M} {Ω : Set M} {K : Set M} {f : M → ℝ}
  {W : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x}

/-- **Chart transfer of a `W^{1,2}` function supported in a chart (local Meyers-Serrin, step 2).**

Let `f ∈ L²(Ω)` have the weak gradient `W` on the open set `Ω ⊆ M` with `‖W‖² ∈ L¹(Ω)`, and let
`f` and `W` vanish outside a compact `K ⊆ Ω ∩ dom φ`, `φ = extChartAt x₀`. Then
`ũ = chartPush x₀ f` (`f ∘ φ⁻¹` on the chart target, `0` elsewhere) and
`G = chartCoGrad x₀ W` (`G_i = ⟪W, ∂_i⟫ = g_{ij} W^j`) are in `L²(ℝⁿ)`, and `G` is the Euclidean
weak gradient of `ũ`. -/
theorem chart_transfer (hμ : IsRiemannianVolume n M μ) (hΩ : IsOpen Ω)
    (hf : MemLp f 2 (μ.restrict Ω)) (hW : RicciGeometry.HasWeakGradOn μ Ω f W)
    (hW2 : Integrable (fun x ↦ ‖W x‖ ^ 2) (μ.restrict Ω)) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hKs : K ⊆ (chartAt (𝔼 n) x₀).source) (hfK : ∀ z ∉ K, f z = 0) (hWK : ∀ z ∉ K, W z = 0) :
    PDE.HasWeakGradOn (univ : Set (𝔼 n)) (chartPush x₀ f) (chartCoGrad x₀ W) ∧
      MemLp (chartPush (n := n) x₀ f) 2 (volume : Measure (𝔼 n)) ∧ MemLp (chartCoGrad (n := n) x₀ W) 2 (volume : Measure (𝔼 n)) := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hT : MeasurableSet (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
    (isOpen_extChartAt_target x₀).measurableSet
  have hKs' : K ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source := by rwa [extChartAt_source]
  have hKi : IsCompact ((extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt x₀).mono hKs')
  have hKT : (extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' K ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := by
    rintro _ ⟨z, hz, rfl⟩; exact (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_source (hKs' hz)
  obtain ⟨d, hd0, hd⟩ := exists_sqrt_det_lower x₀ hKi hKT
  obtain ⟨c, hc0, hc⟩ := exists_elliptic_chartQ x₀ hKi hKT
  have hloc : LocallyIntegrableOn f Ω μ := locallyIntegrableOn_of_memLp hΩ hf
  have hfm : AEStronglyMeasurable f μ := aestronglyMeasurable_of_vanishing_open hΩ hf.aestronglyMeasurable hKΩ hfK
  have hũm : AEStronglyMeasurable (chartPush (n := n) x₀ f) (volume : Measure (𝔼 n)) :=
    (aestronglyMeasurable_indicator_iff hT).2 (aestronglyMeasurable_comp_extChartAt_symm hμ x₀ hfm)
  have hGm := aestronglyMeasurable_chartCoGrad hμ hΩ hW hK hKΩ hKs hWK
  -- L² of ũ
  have hfsq : Integrable (fun x ↦ ‖f x‖ ^ 2) (μ.restrict Ω) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hHf : ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂μ < ⊤ := by
    rw [← setLIntegral_eq_of_support_subset (s := Ω)]
    · exact hfsq.lintegral_lt_top
    · intro z hz
      by_contra hzΩ
      exact hz (by simp [hfK z fun h ↦ hzΩ (hKΩ h)])
  have hũ : MemLp (chartPush (n := n) x₀ f) 2 (volume : Measure (𝔼 n)) := by
    refine memLp_two_of_lintegral hũm ?_
    refine lt_of_le_of_lt (lintegral_le_of_chart hμ hK hKs hd0 hd (C := 1)
      (H := fun z ↦ ENNReal.ofReal (‖f z‖ ^ 2)) (hfm.norm.pow 2).aemeasurable.ennreal_ofReal
      (fun z hz ↦ by simp [hfK z hz]) ENNReal.one_ne_top
      (fun y hy ↦ by simp [chartPush_eq_zero hfK hy]) (fun y hy ↦ ?_)) ?_
    · rw [chartPush_of_mem f (hKT hy), one_mul]
    · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.one_lt_top)
        hHf
  -- L² of G
  have hWm : AEStronglyMeasurable (fun x ↦ ‖W x‖ ^ 2) μ :=
    aestronglyMeasurable_of_vanishing_open hΩ hW2.1 hKΩ (fun z hz ↦ by simp [hWK z hz])
  have hHW : ∫⁻ z, ENNReal.ofReal (‖W z‖ ^ 2) ∂μ < ⊤ := by
    rw [← setLIntegral_eq_of_support_subset (s := Ω)]
    · exact hW2.lintegral_lt_top
    · intro z hz
      by_contra hzΩ
      exact hz (by simp [hWK z fun h ↦ hzΩ (hKΩ h)])
  have hG : MemLp (chartCoGrad (n := n) x₀ W) 2 (volume : Measure (𝔼 n)) := by
    refine memLp_two_of_lintegral hGm ?_
    refine lt_of_le_of_lt (lintegral_le_of_chart hμ hK hKs hd0 hd (C := ENNReal.ofReal c⁻¹)
      (H := fun z ↦ ENNReal.ofReal (‖W z‖ ^ 2)) hWm.aemeasurable.ennreal_ofReal
      (fun z hz ↦ by simp [hWK z hz]) ENNReal.ofReal_ne_top
      (fun y hy ↦ by simp [chartCoGrad_eq_zero hWK hy]) (fun y hy ↦ ?_)) ?_
    · have hyT := hKT hy
      have h1 := inner_eq_chartQ W W hyT
      rw [real_inner_self_eq_norm_sq] at h1
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := hc y hy (chartCoGrad x₀ W y)
      rw [← h1] at this
      rw [inv_mul_eq_div, le_div_iff₀ hc0, mul_comm]
      exact this
    · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
        hHW
  refine ⟨fun v ↦ ⟨(hũ.locallyIntegrable one_le_two).locallyIntegrableOn _, ?_, fun ϑ' hϑ' ↦
    chart_weak_identity_univ hμ hΩ hloc hW hK hKΩ hKs hfK hWK hϑ' v⟩, hũ, hG⟩
  have : MemLp (fun y ↦ ⟪chartCoGrad (n := n) x₀ W y, v⟫) 2 (volume : Measure (𝔼 n)) :=
    hG.of_le_mul (c := ‖v‖) (hGm.inner aestronglyMeasurable_const)
      (Eventually.of_forall fun y ↦ (norm_inner_le_norm _ _).trans_eq (mul_comm _ _))
  exact (this.locallyIntegrable one_le_two).locallyIntegrableOn _

end Main

end RicciGeometry
