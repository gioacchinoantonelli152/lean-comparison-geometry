module

public import RicciGeometry.BV.DualityChartAux

/-!
# The chart integral identity for the mollified field

Let `P ⊆ M` be compact inside the domain of the
preferred chart `φ = extChartAt x₀`, `ζ` a Euclidean cutoff with `ζ = 1` on `cthickening r (φ P)`,
`h ∈ L¹(M)` vanishing off `P`, `h̃ = chartPush x₀ h`, and `h_j = chartLift x₀ (ρ_j ⋆ h̃)`.

* `exists_chartCutoff`: existence of `ζ` and `r`.
* `integral_chartLift_mollify_mul_rdiv`: **the identity**
  `∫_M h_j div X dμ = ∫_M h div X^{(j)} dμ` for every smooth `X` and `1/(j+1) < r`
  (`X^{(j)} = chartMollField x₀ ζ j X`).
* `chartLift_mollify_spec`: `h_j` is smooth for large `j`, supported in `φ⁻¹ (cthickening (1/(j+1)) (φ P))`.
* `tendsto_lintegral_chartLift_mollify_sub`: `∫_M |h_j - h| dμ → 0`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter Function
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

section Patch

variable {x₀ : M} {P : Set M}

theorem isCompact_chartImage (hP : IsCompact P) (hPs : P ⊆ (chartAt (𝔼 n) x₀).source) :
    IsCompact ((extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' P) :=
  hP.image_of_continuousOn ((continuousOn_extChartAt x₀).mono (by rwa [extChartAt_source]))

theorem chartImage_subset_target (hPs : P ⊆ (chartAt (𝔼 n) x₀).source) :
    (extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' P ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := by
  rintro _ ⟨z, hz, rfl⟩
  exact (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_source (by rw [extChartAt_source]; exact hPs hz)

theorem chartLift_symm (G : (𝔼 n) → ℝ) {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    chartLift x₀ G ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) = G y := by
  have hz : (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y ∈ (chartAt (𝔼 n) x₀).source := by
    rw [← extChartAt_source (I := 𝓘(ℝ, 𝔼 n))]; exact (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target hy
  rw [chartLift, if_pos hz, (extChartAt 𝓘(ℝ, 𝔼 n) x₀).right_inv hy]

theorem chartLift_of_notMem_source (G : (𝔼 n) → ℝ) {z : M}
    (hz : z ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source) : chartLift x₀ G z = 0 := by
  rw [extChartAt_source] at hz
  simp [chartLift, hz]

/-- `h̃ = chartPush x₀ h` is integrable on `𝔼 n` for `h ∈ L¹(M)` vanishing off a compact `P`
inside the chart domain. -/
theorem integrable_chartPush (hμ : IsRiemannianVolume n M μ) (hP : IsCompact P)
    (hPs : P ⊆ (chartAt (𝔼 n) x₀).source) {h : M → ℝ} (hh : Integrable h μ)
    (hhP : ∀ z ∉ P, h z = 0) : Integrable (chartPush x₀ h) (volume : Measure (𝔼 n)) := by
  have hT : MeasurableSet (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
    (isOpen_extChartAt_target x₀).measurableSet
  have hCc := isCompact_chartImage hP hPs
  have hCT := chartImage_subset_target hPs
  obtain ⟨d, hd0, hd⟩ := exists_sqrt_det_lower x₀ hCc hCT
  have hm : AEStronglyMeasurable (chartPush x₀ h) (volume : Measure (𝔼 n)) :=
    (aestronglyMeasurable_indicator_iff hT).2
      (aestronglyMeasurable_comp_extChartAt_symm hμ x₀ hh.aestronglyMeasurable)
  have key := lintegral_le_of_chart hμ hP hPs hd0 hd (C := 1) (H := fun z ↦ ‖h z‖ₑ)
    (F := fun y ↦ ‖chartPush x₀ h y‖ₑ) hh.aestronglyMeasurable.enorm
    (fun z hz ↦ by simp [hhP z hz]) ENNReal.one_ne_top
    (fun y hy ↦ by simp [chartPush_eq_zero hhP hy])
    (fun y hy ↦ by rw [chartPush_of_mem h (hCT hy), one_mul])
  exact ⟨hm, lt_of_le_of_lt key (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ENNReal.one_lt_top) hh.hasFiniteIntegral)⟩

end Patch

section Cutoff

variable {x₀ : M} {P Ω : Set M}

/-- **Cutoff adapted to a patch**: for `P` compact in the chart domain and in the open set `Ω`
there are a Euclidean test function `ζ` in the chart image of `Ω`, with values in `[0, 1]`, and
`r > 0` with `ζ = 1` on `cthickening r (φ P)`. -/
theorem exists_chartCutoff (hΩ : IsOpen Ω) (hP : IsCompact P)
    (hPs : P ⊆ (chartAt (𝔼 n) x₀).source) (hPΩ : P ⊆ Ω) :
    ∃ (ζ : (𝔼 n) → ℝ) (r : ℝ), IsTestFunctionOn (chartΩ (n := n) x₀ Ω) ζ ∧
      (∀ y, 0 ≤ ζ y ∧ ζ y ≤ 1) ∧ 0 < r ∧
      ∀ y ∈ cthickening r ((extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' P), ζ y = 1 := by
  have hKi := isCompact_chartImage hP hPs
  have hsub : (extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' P ⊆ chartΩ (n := n) x₀ Ω := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source := by rw [extChartAt_source]; exact hPs hz
    refine ⟨(extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_source hz', ?_⟩
    show (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm ((extChartAt 𝓘(ℝ, 𝔼 n) x₀) z) ∈ Ω
    rw [(extChartAt 𝓘(ℝ, 𝔼 n) x₀).left_inv hz']; exact hPΩ hz
  obtain ⟨δ, hδ, hsub'⟩ := exists_pos_cthickening_subset (isOpen_chartΩ x₀ hΩ) hKi hsub
  obtain ⟨η, hη, hcs, hts, h01, h1⟩ := exists_cutoff hKi.cthickening hδ
  exact ⟨η, δ, ⟨hη, hcs, hts.trans ((cthickening_cthickening_subset hδ.le hδ.le _).trans
    ((cthickening_mono (by linarith) _).trans hsub'))⟩, h01, hδ, h1⟩

end Cutoff

section Identity

variable {x₀ : M} {P Ω : Set M} {ζ : (𝔼 n) → ℝ} {r : ℝ}
  {X : Π z : M, TangentSpace 𝓘(ℝ, 𝔼 n) z}

theorem cthickening_subset_target_of_eq_one (hζ : IsTestFunctionOn (chartΩ (n := n) x₀ Ω) ζ)
    {C : Set (𝔼 n)} (hζ1 : ∀ y ∈ cthickening r C, ζ y = 1) :
    cthickening r C ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := fun y hy ↦
  (hζ.2.2 (subset_tsupport ζ (by rw [mem_support, hζ1 y hy]; exact one_ne_zero))).1

theorem eventually_eq_one_of_mem_cthickening {C : Set (𝔼 n)} (hr : 0 < r)
    (hζ1 : ∀ y ∈ cthickening r C, ζ y = 1) {δ : ℝ} (hδ : δ < r) {y : 𝔼 n}
    (hy : y ∈ cthickening δ C) : ∀ᶠ y' in 𝓝 y, ζ y' = 1 := by
  filter_upwards [isOpen_thickening.mem_nhds (cthickening_subset_thickening' hr hδ C hy)]
    with y' hy'
  exact hζ1 y' (thickening_subset_cthickening r C hy')

/-- Left side in the chart: `∫_M G(φ ·) div X dμ = ∫ G ∑_i ∂_i V_i dy`. -/
theorem integral_chartLift_mul_rdiv (hμ : IsRiemannianVolume n M μ) (hP : IsCompact P)
    (hPs : P ⊆ (chartAt (𝔼 n) x₀).source) (hζ : IsTestFunctionOn (chartΩ (n := n) x₀ Ω) ζ)
    (hr : 0 < r) (hζ1 : ∀ y ∈ cthickening r ((extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' P), ζ y = 1)
    (hX : CMDiff ∞ (T% X)) {G : (𝔼 n) → ℝ} (hG : ContDiff ℝ ∞ G) {δ : ℝ} (hδ : δ < r)
    (hGz : ∀ y ∉ cthickening δ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' P), G y = 0) :
    ∫ z, chartLift x₀ G z * rdiv X z ∂μ =
      ∫ y, G y * ∑ i, fderiv ℝ (chartVecComp x₀ ζ X i) y (stdVec i) := by
  have hT : MeasurableSet (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
    (isOpen_extChartAt_target x₀).measurableSet
  have hC := isCompact_chartImage hP hPs
  have hCjT : cthickening δ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' P) ⊆
      (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
    (cthickening_mono hδ.le _).trans (cthickening_subset_target_of_eq_one hζ hζ1)
  obtain ⟨hlc, -⟩ := chartLift_contMDiff_of_compact x₀ hG hC.cthickening hCjT hGz
  have hm : AEStronglyMeasurable (fun z ↦ chartLift x₀ G z * rdiv X z) μ :=
    (hlc.continuous.mul (continuous_rdiv (hX.of_le (by simp)))).aestronglyMeasurable
  rw [integral_eq_chart_ae hμ x₀ hm
    (fun z hz ↦ by rw [chartLift_of_notMem_source G hz, zero_mul])]
  have h0 : ∀ y, y ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target →
      G y * ∑ i, fderiv ℝ (chartVecComp x₀ ζ X i) y (stdVec i) = 0 := fun y hy ↦ by
    rw [hGz y (fun h ↦ hy (hCjT h)), zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (f := fun y ↦ G y * ∑ i, fderiv ℝ (chartVecComp x₀ ζ X i) y (stdVec i)) h0]
  refine setIntegral_congr_fun hT fun y hy ↦ ?_
  rw [chartLift_symm G hy]
  by_cases hyC : y ∈ cthickening δ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' P)
  · rw [← sqrt_det_mul_rdiv_eq_sum hX hy (eventually_eq_one_of_mem_cthickening hr hζ1 hδ hyC)]
    ring
  · rw [hGz y hyC]; simp

/-- Right side in the chart: `∫_M h div X^{(j)} dμ = ∫ h̃ ∑_i ∂_i (ρ_j ⋆ V_i) dy`. -/
theorem integral_mul_rdiv_chartMollField (hμ : IsRiemannianVolume n M μ)
    (hPs : P ⊆ (chartAt (𝔼 n) x₀).source) (hζ : IsTestFunctionOn (chartΩ (n := n) x₀ Ω) ζ)
    (hr : 0 < r) (hζ1 : ∀ y ∈ cthickening r ((extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' P), ζ y = 1)
    (hX : CMDiff ∞ (T% X)) {h : M → ℝ} (hh : Integrable h μ) (hhP : ∀ z ∉ P, h z = 0) (j : ℕ) :
    ∫ z, h z * rdiv (chartMollField x₀ ζ j X) z ∂μ =
      ∫ y, chartPush x₀ h y *
        ∑ i, fderiv ℝ (mollify j (chartVecComp x₀ ζ X i)) y (stdVec i) := by
  have hT : MeasurableSet (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
    (isOpen_extChartAt_target x₀).measurableSet
  have hXj := isTestFieldOn_chartMollField hζ hX j
  have hm : AEStronglyMeasurable (fun z ↦ h z * rdiv (chartMollField x₀ ζ j X) z) μ :=
    hh.aestronglyMeasurable.mul hXj.continuous_rdiv.aestronglyMeasurable
  have hz0 : ∀ z ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source, h z = 0 := fun z hz ↦
    hhP z fun hzP ↦ hz (by rw [extChartAt_source]; exact hPs hzP)
  rw [integral_eq_chart_ae hμ x₀ hm (fun z hz ↦ by rw [hz0 z hz, zero_mul])]
  have h0 : ∀ y, y ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target →
      chartPush x₀ h y * ∑ i, fderiv ℝ (mollify j (chartVecComp x₀ ζ X i)) y (stdVec i) = 0 :=
    fun y hy ↦ by rw [chartPush_of_notMem h hy, zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (f := fun y ↦ chartPush x₀ h y *
      ∑ i, fderiv ℝ (mollify j (chartVecComp x₀ ζ X i)) y (stdVec i)) h0]
  refine setIntegral_congr_fun hT fun y hy ↦ ?_
  rw [← chartPush_of_mem h hy]
  by_cases hyC : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' P
  · have hev : ∀ i, chartMollVT x₀ ζ X j i =ᶠ[𝓝 y] mollify j (chartVecComp x₀ ζ X i) := fun i ↦ by
      filter_upwards [eventually_eq_one_of_mem_cthickening hr hζ1 hr
        (self_subset_cthickening _ hyC)] with y' hy'
      simp [chartMollVT, hy']
    rw [mul_left_comm, sqrt_det_mul_rdiv_chartMollField hζ hX j hy]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [(hev i).fderiv_eq]
  · rw [chartPush_eq_zero hhP hyC]; simp

/-- **The chart integral identity.** For `P` compact in the chart domain, `h ∈ L¹(M)` vanishing off `P`,
a cutoff `ζ = 1` on `cthickening r (φ P)`, every smooth field `X` and every `j` with `1/(j+1) < r`:
`∫ h_j div X dμ = ∫ h div X^{(j)} dμ`, where `h_j = chartLift x₀ (ρ_j ⋆ chartPush x₀ h)` and
`X^{(j)} = chartMollField x₀ ζ j X`. -/
theorem integral_chartLift_mollify_mul_rdiv (hμ : IsRiemannianVolume n M μ) (hP : IsCompact P)
    (hPs : P ⊆ (chartAt (𝔼 n) x₀).source) (hζ : IsTestFunctionOn (chartΩ (n := n) x₀ Ω) ζ)
    (hr : 0 < r) (hζ1 : ∀ y ∈ cthickening r ((extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' P), ζ y = 1)
    {h : M → ℝ} (hh : Integrable h μ) (hhP : ∀ z ∉ P, h z = 0) {j : ℕ}
    (hj : 1 / ((j : ℝ) + 1) < r) (hX : CMDiff ∞ (T% X)) :
    ∫ z, chartLift x₀ (mollify j (chartPush (n := n) x₀ h)) z * rdiv X z ∂μ =
      ∫ z, h z * rdiv (chartMollField x₀ ζ j X) z ∂μ := by
  have hh' := integrable_chartPush hμ hP hPs hh hhP
  have hh0 : ∀ y ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' P, chartPush x₀ h y = 0 := fun y hy ↦
    chartPush_eq_zero hhP hy
  have hGc : ContDiff ℝ ∞ (mollify j (chartPush x₀ h)) := contDiff_mollify hh'.locallyIntegrable j
  rw [integral_chartLift_mul_rdiv hμ hP hPs hζ hr hζ1 hX hGc hj
    (fun y hy ↦ mollify_eq_zero hh0 j hy), integral_mul_rdiv_chartMollField hμ hPs hζ hr hζ1 hX hh
    hhP j]
  have hV1 : ∀ i, ContDiff ℝ 1 (chartVecComp x₀ ζ X i) := fun i ↦
    (contDiff_chartVecComp hζ hX i).of_le (by exact_mod_cast le_top)
  have hVc : ∀ i, HasCompactSupport (chartVecComp x₀ ζ X i) := fun i ↦
    hasCompactSupport_chartVecComp hζ i
  have hMc : ∀ i, HasCompactSupport (mollify j (chartVecComp x₀ ζ X i)) := fun i ↦
    hasCompactSupport_mollify hζ.2.1 (fun y hy ↦ chartVecComp_of_notMem_tsupport hy i) j
  have hM1 : ∀ i, ContDiff ℝ 1 (mollify j (chartVecComp x₀ ζ X i)) := fun i ↦
    (contDiff_mollify (hV1 i).continuous.locallyIntegrable j).of_le (by exact_mod_cast le_top)
  have int1 : ∀ i ∈ (Finset.univ : Finset (Fin n)), Integrable (fun y ↦
      mollify j (chartPush x₀ h) y * fderiv ℝ (chartVecComp x₀ ζ X i) y (stdVec i)) := fun i _ ↦
    (hGc.continuous.mul (MollifyL1.continuous_fderiv_apply (hV1 i) _)).integrable_of_hasCompactSupport
      (MollifyL1.hasCompactSupport_fderiv_apply (hVc i) _).mul_left
  have int2 : ∀ i ∈ (Finset.univ : Finset (Fin n)), Integrable (fun y ↦
      chartPush x₀ h y * fderiv ℝ (mollify j (chartVecComp x₀ ζ X i)) y (stdVec i)) := fun i _ ↦ by
    have hc := MollifyL1.continuous_fderiv_apply (hM1 i) (stdVec i)
    obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support
      (MollifyL1.hasCompactSupport_fderiv_apply (hMc i) (stdVec i))
    exact hh'.mul_bdd hc.aestronglyMeasurable (Eventually.of_forall hC)
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ int1, integral_finsetSum _ int2]
  exact Finset.sum_congr rfl fun i _ ↦
    MollifyL1.integral_mollify_mul_fderiv hh' (hV1 i) (hVc i) j (stdVec i)

end Identity

end RicciGeometry
