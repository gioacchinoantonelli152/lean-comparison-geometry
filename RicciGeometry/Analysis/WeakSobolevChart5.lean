module

public import RicciGeometry.Analysis.WeakSobolevChart4

/-!
# Chart transfer of `W^{1,2}` functions with support in a chart (LMS step 2)

**Main theorem `chart_transfer`.** Let `f ∈ L²(Ω)` have weak gradient `W ∈ L²(Ω)` on the open set `Ω`,
both vanishing outside a compact `K ⊆ Ω ∩ dom φ` (`φ = extChartAt x₀`). Then
`ũ = chartPush x₀ f` and `G = chartCoGrad x₀ W` (coordinates `⟪W, ∂_i⟫`) are in `L²(ℝⁿ)`, vanish
outside `φ(K)`, and satisfy `PDE.HasWeakGradOn univ ũ G` (the Euclidean weak gradient).
Together with `inner_eq_chartQ` (`‖W‖² = ⟪Q G, G⟫`), `chartCoGrad_rgrad` and
`lintegral_le_of_chart` this is the interface used for the Euclidean mollification.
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

/-- A smooth cutoff, equal to `1` near a compact `C`, with compact support in an open `U ⊇ C`. -/
theorem exists_cutoff_near {C U : Set (𝔼 n)} (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U) :
    ∃ ζ : (𝔼 n) → ℝ, IsTestFunctionOn U ζ ∧ ∃ O, IsOpen O ∧ C ⊆ O ∧ ∀ y ∈ O, ζ y = 1 := by
  obtain ⟨δ, hδ, hsub⟩ := exists_pos_cthickening_subset hU hC hCU
  obtain ⟨η, hη, hcs, hts, -, h1⟩ := exists_cutoff hC.cthickening hδ
  refine ⟨η, ⟨hη, hcs, hts.trans ((cthickening_cthickening_subset hδ.le hδ.le C).trans
    ((cthickening_mono (by linarith) C).trans hsub))⟩, thickening δ C, isOpen_thickening,
    self_subset_thickening hδ C, fun y hy ↦ h1 y (thickening_subset_cthickening δ C hy)⟩

section Support

variable {x₀ : M} {K : Set M} {f : M → ℝ} {W : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x}

theorem chartPush_eq_zero (hfK : ∀ z ∉ K, f z = 0) {y : 𝔼 n}
    (hy : y ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' K) : chartPush x₀ f y = 0 := by
  by_cases hyT : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target
  · rw [chartPush_of_mem f hyT]
    refine hfK _ fun hz ↦ hy ⟨_, hz, (extChartAt 𝓘(ℝ, 𝔼 n) x₀).right_inv hyT⟩
  · exact chartPush_of_notMem f hyT

theorem chartCoGrad_eq_zero (hWK : ∀ z ∉ K, W z = 0) {y : 𝔼 n}
    (hy : y ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' K) : chartCoGrad x₀ W y = 0 := by
  by_cases hyT : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target
  · refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_chartCoGrad W hyT, inner_zero_left,
      hWK _ fun hz ↦ hy ⟨_, hz, (extChartAt 𝓘(ℝ, 𝔼 n) x₀).right_inv hyT⟩, inner_zero_left]
  · exact chartCoGrad_of_notMem W hyT

end Support

section Extension

variable {μ : Measure M} {x₀ : M} {Ω : Set M} {K : Set M} {f : M → ℝ}
  {W : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x}

/-- The weak identity for **all** Euclidean test functions (not only those supported in the chart
image of `Ω`), when `f` and `W` vanish outside the compact `K ⊆ Ω ∩ dom φ`. -/
theorem chart_weak_identity_univ (hμ : IsRiemannianVolume n M μ) (hΩ : IsOpen Ω)
    (hloc : LocallyIntegrableOn f Ω μ) (hW : RicciGeometry.HasWeakGradOn μ Ω f W)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hKs : K ⊆ (chartAt (𝔼 n) x₀).source)
    (hfK : ∀ z ∉ K, f z = 0) (hWK : ∀ z ∉ K, W z = 0) {ϑ' : (𝔼 n) → ℝ}
    (hϑ' : IsTestFunctionOn univ ϑ') (v : 𝔼 n) :
    ∫ y, chartPush x₀ f y * fderiv ℝ ϑ' y v = -∫ y, ⟪chartCoGrad x₀ W y, v⟫ * ϑ' y := by
  have hKs' : K ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source := by rwa [extChartAt_source]
  have hKi : IsCompact ((extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt x₀).mono hKs')
  have hsub : (extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' K ⊆ chartΩ (n := n) x₀ Ω := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨(extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_source (hKs' hz), ?_⟩
    show (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm ((extChartAt 𝓘(ℝ, 𝔼 n) x₀) z) ∈ Ω
    rw [(extChartAt 𝓘(ℝ, 𝔼 n) x₀).left_inv (hKs' hz)]; exact hKΩ hz
  obtain ⟨ζ, hζ, O, hO, hCO, hζ1⟩ := exists_cutoff_near (isOpen_chartΩ x₀ hΩ) hKi hsub
  have hϑ : IsTestFunctionOn (chartΩ (n := n) x₀ Ω) (fun y ↦ ϑ' y * ζ y) :=
    IsTestFunctionOn.mul_left hϑ'.1 hζ
  have h := chart_weak_identity hμ hloc hW hϑ v
  have e1 : ∫ y, chartPush x₀ f y * fderiv ℝ (fun y ↦ ϑ' y * ζ y) y v =
      ∫ y, chartPush x₀ f y * fderiv ℝ ϑ' y v := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' K
    · have hev : (fun y' ↦ ϑ' y' * ζ y') =ᶠ[𝓝 y] ϑ' := by
        filter_upwards [hO.mem_nhds (hCO hy)] with y' hy'
        rw [hζ1 y' hy', mul_one]
      simp only [hev.fderiv_eq]
    · simp [chartPush_eq_zero hfK hy]
  have e2 : ∫ y, ⟪chartCoGrad x₀ W y, v⟫ * (ϑ' y * ζ y) =
      ∫ y, ⟪chartCoGrad x₀ W y, v⟫ * ϑ' y := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' K
    · dsimp only
      rw [hζ1 y (hCO hy), mul_one]
    · simp [chartCoGrad_eq_zero hWK hy]
  rw [← e1, ← e2]
  exact h

end Extension

end RicciGeometry
