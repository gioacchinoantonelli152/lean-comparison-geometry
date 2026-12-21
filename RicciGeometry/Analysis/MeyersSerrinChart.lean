module

public import RicciGeometry.Analysis.MeyersSerrinEuclid

/-!
# Local Meyers-Serrin: comparison of lower integrals in a chart, smooth lift

* `exists_lintegral_chart_le`: a Riemannian lower integral of a function supported in `φ⁻¹(C)`, `C`
  compact in the chart target, is bounded by a constant times the Euclidean integral of any
  majorant read in the chart.
* `chartLift_contMDiff_of_compact`: smooth lift of a function vanishing off a compact subset of the
  chart target (variant of IC `chartLift_spec` with a compact set instead of a ball).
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
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **Upper comparison of lower integrals in a chart.** If `H ≥ 0` vanishes off `φ⁻¹(C)`, `C` a
compact subset of the chart target, and `H ∘ φ⁻¹ ≤ F` on `C`, then
`∫⁻ H dμ ≤ D ∫⁻ F dy` with `D` depending only on `C` (a bound of `√det g` on `C`). -/
theorem exists_lintegral_chart_le (hμ : IsRiemannianVolume n M μ) (x₀ : M) {C : Set (𝔼 n)}
    (hC : IsCompact C) (hCT : C ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {H : M → ℝ≥0∞} {F : (𝔼 n) → ℝ≥0∞}, AEMeasurable H μ →
      (∀ z ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm '' C, H z = 0) →
      (∀ y ∈ C, H ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) ≤ F y) →
      ∫⁻ z, H z ∂μ ≤ ENNReal.ofReal D * ∫⁻ y, F y := by
  obtain ⟨D, hD⟩ := hC.exists_bound_of_continuousOn
    ((contDiffOn_sqrt_det_chartGram (n := n) (M := M) x₀).continuousOn.mono hCT)
  have hT : MeasurableSet (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
    (isOpen_extChartAt_target x₀).measurableSet
  refine ⟨max D 0, le_max_right _ _, fun {H F} hH hH0 hHF ↦ ?_⟩
  have hSs : (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm '' C ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source := by
    rintro _ ⟨y, hy, rfl⟩; exact (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target (hCT hy)
  rw [lintegral_eq_chart hμ x₀ hH (fun z hz ↦ hH0 z fun h ↦ hz (hSs h))]
  calc ∫⁻ y in (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target, ENNReal.ofReal √(chartGram x₀ y).det *
        H ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)
      ≤ ∫⁻ y in (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target, ENNReal.ofReal (max D 0) * F y := by
        refine setLIntegral_mono' hT fun y hy ↦ ?_
        by_cases hyC : y ∈ C
        · gcongr
          · exact
              (((le_abs_self _).trans (by simpa using hD y hyC : |√(chartGram x₀ y).det| ≤ D)).trans
                (le_max_left _ _))
          · exact hHF y hyC
        · have : H ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) = 0 := by
            refine hH0 _ fun ⟨y', hy', e⟩ ↦ hyC ?_
            have h1 := congrArg (extChartAt 𝓘(ℝ, 𝔼 n) x₀) e
            rw [(extChartAt 𝓘(ℝ, 𝔼 n) x₀).right_inv (hCT hy'),
              (extChartAt 𝓘(ℝ, 𝔼 n) x₀).right_inv hy] at h1
            exact h1 ▸ hy'
          rw [this]; simp
    _ ≤ ∫⁻ y, ENNReal.ofReal (max D 0) * F y := setLIntegral_le_lintegral _ _
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- A smooth function on `𝔼 n` vanishing off a compact subset `C` of the chart target lifts to a
smooth function on `M` supported in `φ⁻¹(C)`. -/
theorem chartLift_contMDiff_of_compact (p : M) {G : (𝔼 n) → ℝ} (hG : ContDiff ℝ ∞ G)
    {C : Set (𝔼 n)} (hC : IsCompact C) (hCT : C ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) p).target)
    (hGz : ∀ a ∉ C, G a = 0) :
    CMDiff ∞ (chartLift p G) ∧
      tsupport (chartLift p G) ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) p).symm '' C := by
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) p with hφ
  set S := φ.symm '' C with hS
  have hSc : IsCompact S := hC.image_of_continuousOn ((continuousOn_extChartAt_symm p).mono hCT)
  have hSc' : IsClosed S := hSc.isClosed
  have hzero : ∀ y ∉ S, chartLift p G y = 0 := by
    intro y hy
    unfold chartLift
    split_ifs with hys
    · refine hGz _ fun hc ↦ hy ⟨φ y, hc, ?_⟩
      exact φ.left_inv (by rwa [hφ, extChartAt_source])
    · rfl
  refine ⟨fun y ↦ ?_, closure_minimal (fun y hy ↦ by_contra fun h ↦ hy (hzero y h)) hSc'⟩
  by_cases hy : y ∈ (chartAt (𝔼 n) p).source
  · refine (hG.contMDiff.contMDiffAt.comp y (contMDiffAt_extChartAt' hy)).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt (𝔼 n) p).open_source.mem_nhds hy] with z hz
    simp [chartLift, hz]
  · have hyS : y ∉ S := fun h ↦ by
      obtain ⟨a, ha, rfl⟩ := h
      exact hy (by rw [← extChartAt_source (I := 𝓘(ℝ, 𝔼 n))]; exact φ.map_target (hCT ha))
    refine contMDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hSc'.isOpen_compl.mem_nhds hyS] with z hz
    exact hzero z hz

end RicciGeometry
