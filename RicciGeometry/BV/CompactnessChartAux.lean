module

public import RicciGeometry.Analysis.WeakSobolevChart6
public import RicciGeometry.Analysis.SobolevDensity
public import RicciGeometry.BV.Cutoff
public import RicciGeometry.BV.GradientBound
public import IntermediateCurvature.Analysis.LipSmoothing2
public import IntermediateCurvature.PDE.ChartTransfer2

/-!
# Chart transfer of Lipschitz approximants: auxiliary lemmas

* `exists_lipschitzWith_mul_of_locallyLipschitzOn`: `ψ u` is globally Lipschitz when `ψ` is a bounded
  Lipschitz function with compact support in `A` and `u` is locally Lipschitz on `A`;
* `chartPush_eq_of_chartRep`: the chart push-forward is the chart representative of `exists_chartRep`;
* `sqrt_mul_norm_fderiv_chartPush_le`: ellipticity bound `√c ‖D(chartPush h)(y)‖ ≤ ‖∇h(φ⁻¹ y)‖`;
* `lintegral_rgrad_mul_le`: `∫⁻ |∇(ψ u)| ≤ ∫⁻_A |∇u| + L ∫⁻_{tsupport ψ} |u|`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {μ : Measure M}

include n in
/-- The product of a bounded Lipschitz cutoff with compact support in `A` and a function that is
locally Lipschitz on `A` is globally Lipschitz. -/
theorem exists_lipschitzWith_mul_of_locallyLipschitzOn {A : Set M} (hA : IsOpen A) {u : M → ℝ}
    (hu : LocallyLipschitzOn A u) {ψ : M → ℝ} {L : ℝ≥0} (hψ : LipschitzWith L ψ)
    (hψ1 : ∀ x, |ψ x| ≤ 1) (hψc : IsCompact (tsupport ψ)) (hψA : tsupport ψ ⊆ A) :
    ∃ K : ℝ≥0, LipschitzWith K (fun z ↦ ψ z * u z) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  obtain ⟨C, hC⟩ := hψc.exists_bound_of_continuousOn (hu.continuousOn.mono hψA)
  set b : ℝ := |C| with hbdef
  have hb0 : 0 ≤ b := abs_nonneg _
  set u' : M → ℝ := fun x ↦ max (min (u x) b) (-b) with hu'
  have hu'L : LocallyLipschitzOn A u' := by
    intro x hx
    obtain ⟨K, t, ht, hK⟩ := hu hx
    refine ⟨1 * K, t, ht, ?_⟩
    have hg : LipschitzWith 1 (fun s : ℝ ↦ max (min s b) (-b)) :=
      (LipschitzWith.id.min_const b).max_const (-b)
    exact hg.comp_lipschitzOnWith hK
  have hu'b : ∀ x, |u' x| ≤ b := fun x ↦
    abs_le.2 ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩
  have heq : (fun z ↦ ψ z * u z) = fun z ↦ ψ z * u' z := by
    funext z
    by_cases hz : z ∈ tsupport ψ
    · have h1 : |u z| ≤ b := by
        have := hC z hz
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_abs_self _)
      obtain ⟨h2, h3⟩ := abs_le.1 h1
      simp only [hu', min_eq_left h3, max_eq_left h2]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hmul := locallyLipschitzOn_mul_of_bounded hψ hψ1 hu'L hu'b
  have hLoc : LocallyLipschitzOn univ (fun z ↦ ψ z * u z) := by
    intro x _
    by_cases hx : x ∈ tsupport ψ
    · rw [heq]
      obtain ⟨K, t, ht, hK⟩ := hmul (hψA hx)
      refine ⟨K, t, ?_, hK⟩
      rw [nhdsWithin_univ]
      rwa [nhdsWithin_eq_nhds.2 (hA.mem_nhds (hψA hx))] at ht
    · refine ⟨0, (tsupport ψ)ᶜ, ?_, ?_⟩
      · rw [nhdsWithin_univ]; exact (isClosed_tsupport ψ).isOpen_compl.mem_nhds hx
      · intro y hy z hz
        simp [image_eq_zero_of_notMem_tsupport hy, image_eq_zero_of_notMem_tsupport hz]
  have hc : HasCompactSupport (fun z ↦ ψ z * u z) :=
    HasCompactSupport.intro hψc fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz]
  exact exists_lipschitzWith_of_locallyLipschitzOn_of_hasCompactSupport hLoc hc

/-- The chart push-forward of `h` is its chart representative `H` of `exists_chartRep`. -/
theorem chartPush_eq_of_chartRep {p : M} {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : ball (extChartAt 𝓘(ℝ, 𝔼 n) p p) ρ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) p).target)
    {h : M → ℝ} {H : (𝔼 n) → ℝ}
    (hH : ∀ y ∈ (chartAt (𝔼 n) p).source, h y = H (extChartAt 𝓘(ℝ, 𝔼 n) p y))
    (hHz : ∀ a, ρ / 2 < dist a (extChartAt 𝓘(ℝ, 𝔼 n) p p) → H a = 0) :
    chartPush p h = H := by
  funext y
  by_cases hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) p).target
  · rw [chartPush_of_mem h hy, hH _ (symm_mem_chart_source (E := 𝔼 n) hy),
      (extChartAt 𝓘(ℝ, 𝔼 n) p).right_inv hy]
  · rw [chartPush_of_notMem h hy]
    refine (hHz y ?_).symm
    by_contra hle
    push_neg at hle
    exact hy (hsub (by rw [mem_ball]; linarith))

/-- **Ellipticity in the chart**: `√c ‖D(chartPush h)(y)‖ ≤ ‖∇h(φ⁻¹ y)‖` when `c ‖ξ‖² ≤ ⟪Q(y) ξ, ξ⟫`. -/
theorem sqrt_mul_norm_fderiv_chartPush_le {p : M} {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) p).target) {h : M → ℝ} {cq : ℝ} (hcq0 : 0 ≤ cq)
    (hcq : ∀ ξ : 𝔼 n, cq * ‖ξ‖ ^ 2 ≤ ⟪chartQ p y ξ, ξ⟫) :
    √cq * ‖fderiv ℝ (chartPush p h) y‖ ≤
      ‖rgrad (E := 𝔼 n) h ((extChartAt 𝓘(ℝ, 𝔼 n) p).symm y)‖ := by
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) p with hφ
  set z := φ.symm y with hz
  have hzs : z ∈ (chartAt (𝔼 n) p).source := symm_mem_chart_source (E := 𝔼 n) hy
  by_cases hd : DifferentiableAt ℝ (chartPush p h) y
  · have hev : h =ᶠ[𝓝 z] (chartPush p h) ∘ φ := by
      filter_upwards [(chartAt (𝔼 n) p).open_source.mem_nhds hzs] with z' hz'
      have hz'' : z' ∈ φ.source := by rw [hφ, extChartAt_source]; exact hz'
      simp only [Function.comp]
      rw [chartPush_of_mem h (φ.map_source hz''), φ.left_inv hz'']
    have hφm : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) φ z := mdifferentiableAt_extChartAt hzs
    have hd' : DifferentiableAt ℝ (chartPush p h) (φ z) := by
      rwa [hz, φ.right_inv hy]
    have hf : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) h z :=
      (hd'.comp_mdifferentiableAt hφm).congr_of_eventuallyEq hev
    have h1 := IntermediateCurvature.PDE.inner_rgrad_eq_chart hy hf hf
    have hevy : h ∘ φ.symm =ᶠ[𝓝 y] chartPush p h := by
      filter_upwards [(isOpen_extChartAt_target p).mem_nhds hy] with y' hy'
      exact (chartPush_of_mem h hy').symm
    have hg : gradient (h ∘ φ.symm) y = gradient (chartPush p h) y := by
      rw [gradient, gradient, hevy.fderiv_eq]
    rw [hg] at h1
    set ξ := gradient (chartPush p h) y with hξdef
    have hξ : ‖ξ‖ = ‖fderiv ℝ (chartPush p h) y‖ := by simp [hξdef, gradient]
    have hr : ‖rgrad (E := 𝔼 n) h z‖ ^ 2 = ⟪chartQ p y ξ, ξ⟫ := by
      rw [← real_inner_self_eq_norm_sq, h1]
    rw [← hξ]
    refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp ?_
    calc (√cq * ‖ξ‖) ^ 2 = cq * ‖ξ‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hcq0]
      _ ≤ _ := hcq ξ
      _ = _ := hr.symm
  · rw [fderiv_zero_of_not_differentiableAt hd, norm_zero, mul_zero]
    exact norm_nonneg _

/-- **Energy of a product with a Lipschitz cutoff**:
`∫⁻ |∇(ψ u)| ≤ ∫⁻_A |∇u| + L ∫⁻_{tsupport ψ} |u|`. -/
theorem lintegral_rgrad_mul_le (hμ : IsRiemannianVolume n M μ) {A : Set M} (hA : IsOpen A)
    {u : M → ℝ} (hu : LocallyLipschitzOn A u) {ψ : M → ℝ} {L : ℝ≥0} (hψ : LipschitzWith L ψ)
    (hψ1 : ∀ x, |ψ x| ≤ 1) (hψc : IsCompact (tsupport ψ)) (hψA : tsupport ψ ⊆ A) :
    ∫⁻ z, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (fun z ↦ ψ z * u z) z‖ ∂μ ≤
      ∫⁻ z in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) u z‖ ∂μ +
        (L : ℝ≥0∞) * ∫⁻ z in tsupport ψ, ‖u z‖ₑ ∂μ := by
  set T := tsupport ψ with hT
  have hTm : MeasurableSet T := hψc.measurableSet
  have hzero : ∀ z, z ∉ T → rgrad (E := 𝔼 n) (fun z ↦ ψ z * u z) z = 0 := fun z hz ↦
    IntermediateCurvature.rgrad_eq_zero_of_notMem_tsupport fun hz' ↦ hz
      (tsupport_mul_subset_left (f := ψ) (g := u) hz')
  have h1 : ∫⁻ z, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (fun z ↦ ψ z * u z) z‖ ∂μ =
      ∫⁻ z in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (fun z ↦ ψ z * u z) z‖ ∂μ := by
    symm
    refine setLIntegral_eq_of_support_subset fun z hz ↦ ?_
    by_contra hzA
    exact hz (by simp [hzero z fun h ↦ hzA (hψA h)])
  have hfm : AEMeasurable (fun z ↦ ‖u z‖ₑ) (μ.restrict A) :=
    (hu.continuousOn.enorm).aemeasurable hA.measurableSet
  have hgm : AEMeasurable (fun z ↦ (L : ℝ≥0∞) * T.indicator (fun z ↦ ‖u z‖ₑ) z) (μ.restrict A) :=
    (hfm.indicator hTm).const_mul _
  calc ∫⁻ z, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (fun z ↦ ψ z * u z) z‖ ∂μ
      = ∫⁻ z in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (fun z ↦ ψ z * u z) z‖ ∂μ := h1
    _ ≤ ∫⁻ z in A, (ENNReal.ofReal ‖rgrad (E := 𝔼 n) u z‖ +
          (L : ℝ≥0∞) * T.indicator (fun z ↦ ‖u z‖ₑ) z) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_norm_rgrad_mul_le hμ hA hψ hu] with z hz
        by_cases hzT : z ∈ T
        · rw [indicator_of_mem hzT]
          have hL := norm_rgrad_le_of_lipschitzWith' (n := n) hψ z
          have h2 : ‖rgrad (E := 𝔼 n) (fun z ↦ ψ z * u z) z‖ ≤
              ‖rgrad (E := 𝔼 n) u z‖ + |u z| * L := by
            refine hz.trans ?_
            have := hψ1 z
            have h3 : |ψ z| * ‖rgrad (E := 𝔼 n) u z‖ ≤ ‖rgrad (E := 𝔼 n) u z‖ :=
              mul_le_of_le_one_left (norm_nonneg _) this
            have h4 : |u z| * ‖rgrad (E := 𝔼 n) ψ z‖ ≤ |u z| * L :=
              mul_le_mul_of_nonneg_left hL (abs_nonneg _)
            linarith
          calc ENNReal.ofReal ‖rgrad (E := 𝔼 n) (fun z ↦ ψ z * u z) z‖
              ≤ ENNReal.ofReal (‖rgrad (E := 𝔼 n) u z‖ + |u z| * L) :=
                ENNReal.ofReal_le_ofReal h2
            _ = ENNReal.ofReal ‖rgrad (E := 𝔼 n) u z‖ + (L : ℝ≥0∞) * ‖u z‖ₑ := by
                rw [ENNReal.ofReal_add (norm_nonneg _) (by positivity),
                  ENNReal.ofReal_mul (abs_nonneg _), mul_comm, ofReal_norm_eq_enorm]
                simp [Real.enorm_eq_ofReal_abs]
        · rw [hzero z hzT]; simp
    _ = ∫⁻ z in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) u z‖ ∂μ +
          ∫⁻ z in A, (L : ℝ≥0∞) * T.indicator (fun z ↦ ‖u z‖ₑ) z ∂μ :=
        lintegral_add_right' _ hgm
    _ = _ := by
        congr 1
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_indicator hTm,
          Measure.restrict_restrict hTm, inter_eq_left.2 hψA]

end RicciGeometry
