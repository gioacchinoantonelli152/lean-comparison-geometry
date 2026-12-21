module

public import RicciGeometry.Analysis.WeakSobolevChart2
public import IntermediateCurvature.Analysis.DualFrame

/-!
# Test fields built from Euclidean test functions in a chart

For `θ : (𝔼 n) → ℝ` a test function with support in the chart target `T`, and `v : 𝔼 n`,
`chartTestField x₀ θ v = (θ ∘ φ) · Dφ⁻¹ v` is a test field on `M` (`isTestFieldOn_chartTestField`),
with coordinate expression `θ v`, and with `√det g · div X = ∂_v (√det g θ)`
(`sqrt_det_mul_rdiv_chartTestField`, for `θ = ϑ/√det g`).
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
  [MeasurableSpace M] [BorelSpace M]

section Field

variable (x₀ : M)

/-- The constant coordinate field `z ↦ Dφ⁻¹ v`, in terms of the local frame of the tangent
trivialization at `x₀` (zero outside the chart domain). -/
def chartConstField (v : 𝔼 n) : Π z : M, TangentSpace 𝓘(ℝ, 𝔼 n) z :=
  fun z ↦ ∑ i, ((Module.finBasis ℝ (𝔼 n)).repr v i) • frameF (𝔼 n) x₀ i z

/-- The test field `(θ ∘ φ) · Dφ⁻¹ v`. -/
def chartTestField (θ : (𝔼 n) → ℝ) (v : 𝔼 n) : Π z : M, TangentSpace 𝓘(ℝ, 𝔼 n) z :=
  pullFn x₀ θ • chartConstField x₀ v

variable {x₀}

theorem chartConstField_apply {z : M} (hz : z ∈ (chartAt (𝔼 n) x₀).source) (v : 𝔼 n) :
    chartConstField x₀ v z = chartFrame (E := 𝔼 n) x₀ z v := by
  have hb : z ∈ (frameTriv (𝔼 n) x₀).baseSet := hz
  let L := (frameTriv (𝔼 n) x₀).linearEquivAt (R := ℝ) z hb
  have h1 : ∀ i, frameF (𝔼 n) x₀ i z = L.symm (Module.finBasis ℝ (𝔼 n) i) := fun i ↦
    frameF_apply hb i
  have h2 : chartFrame (E := 𝔼 n) x₀ z v = L.symm v := by
    rw [chartFrame_eq_symm hz]
    exact ((frameTriv (𝔼 n) x₀).linearEquivAt_symm_apply z hb v).symm
  rw [h2, chartConstField]
  simp_rw [h1]
  calc ∑ i, ((Module.finBasis ℝ (𝔼 n)).repr v i) • L.symm (Module.finBasis ℝ (𝔼 n) i)
      = L.symm (∑ i, ((Module.finBasis ℝ (𝔼 n)).repr v i) • Module.finBasis ℝ (𝔼 n) i) := by
        rw [map_sum]; simp only [map_smul]
    _ = L.symm v := by rw [(Module.finBasis ℝ (𝔼 n)).sum_repr v]

theorem chartConstField_of_notMem {z : M} (hz : z ∉ (chartAt (𝔼 n) x₀).source) (v : 𝔼 n) :
    chartConstField x₀ v z = 0 := by
  have hb : z ∉ (frameTriv (𝔼 n) x₀).baseSet := hz
  simp [chartConstField, frameF, Bundle.Trivialization.localFrame, hz]

theorem contMDiffAt_chartConstField {z : M} (hz : z ∈ (chartAt (𝔼 n) x₀).source) (v : 𝔼 n) :
    CMDiffAt ∞ (T% (chartConstField x₀ v)) z := by
  refine ContMDiffAt.sum_section fun i _ ↦ ?_
  exact contMDiffAt_const.smul_section
    (contMDiffAt_localFrame_of_mem (I := 𝓘(ℝ, 𝔼 n)) ∞ (frameTriv (𝔼 n) x₀)
      (Module.finBasis ℝ (𝔼 n)) i (show z ∈ (frameTriv (𝔼 n) x₀).baseSet from hz))

theorem chartTestField_apply {θ : (𝔼 n) → ℝ} {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) (v : 𝔼 n) :
    chartTestField x₀ θ v ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) =
      θ y • chartVec x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) v := by
  have hz : (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y ∈ (chartAt (𝔼 n) x₀).source := by
    rw [← extChartAt_source (I := 𝓘(ℝ, 𝔼 n))]; exact (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target hy
  change pullFn x₀ θ _ • chartConstField x₀ v _ = _
  rw [chartConstField_apply hz, pullFn_comp_symm x₀ θ hy]

theorem chartTestField_of_notMem_source {θ : (𝔼 n) → ℝ} {z : M}
    (hz : z ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source) (v : 𝔼 n) : chartTestField x₀ θ v z = 0 := by
  change pullFn x₀ θ z • chartConstField x₀ v z = 0
  rw [pullFn, indicator_of_notMem hz, zero_smul]

/-- The field `(θ ∘ φ) · Dφ⁻¹ v` is a test field on `Ω` when `θ` is a test function in the chart
image of `Ω`. -/
theorem isTestFieldOn_chartTestField {Ω : Set M} {θ : (𝔼 n) → ℝ}
    (hθ : IsTestFunctionOn (chartΩ (n := n) x₀ Ω) θ) (v : 𝔼 n) :
    IsTestFieldOn Ω (chartTestField x₀ θ v) := by
  have hψT : tsupport θ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := hθ.2.2.trans inter_subset_left
  have hsub := tsupport_pullFn_subset x₀ hθ.2.1 hψT
  have hK : IsCompact ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm '' tsupport θ) :=
    IsCompact.image_of_continuousOn hθ.2.1 ((continuousOn_extChartAt_symm x₀).mono hψT)
  have hP := isTestFnOn_pullFn x₀ hθ
  refine ⟨?_, _, hK, ?_, fun z hz ↦ ?_⟩
  · refine ContMDiffOn.smul_section_of_tsupport (u := (chartAt (𝔼 n) x₀).source) hP.1.contMDiffOn
      (chartAt (𝔼 n) x₀).open_source ?_ fun z hz ↦ (contMDiffAt_chartConstField hz _).contMDiffWithinAt
    refine hsub.trans ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [← extChartAt_source (I := 𝓘(ℝ, 𝔼 n))]
    exact (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target (hψT hy)
  · rintro _ ⟨y, hy, rfl⟩
    exact (hθ.2.2 hy).2
  · have : pullFn x₀ θ z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz (hsub h)
    simp [chartTestField, this]

theorem chartTestField_of_notMem_image {θ : (𝔼 n) → ℝ} (hψT : tsupport θ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    (hθc : HasCompactSupport θ) {z : M}
    (hz : z ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm '' tsupport θ) (v : 𝔼 n) :
    chartTestField x₀ θ v z = 0 := by
  have : pullFn x₀ θ z = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hz (tsupport_pullFn_subset x₀ hθc hψT h)
  simp [chartTestField, this]

/-- Coordinate expression of the test field. -/
theorem coordVF_chartTestField {θ : (𝔼 n) → ℝ} {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) (v : 𝔼 n) :
    coordVF x₀ (chartTestField x₀ θ v) y = θ y • v := by
  have hz : (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y ∈ (chartAt (𝔼 n) x₀).source := by
    rw [← extChartAt_source (I := 𝓘(ℝ, 𝔼 n))]; exact (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target hy
  have h1 := coordVF_apply (x₀ := x₀) (chartTestField x₀ θ v) hz
  rw [(extChartAt 𝓘(ℝ, 𝔼 n) x₀).right_inv hy] at h1
  rw [h1, chartTestField_apply hy]
  exact ((chartFrame_isInvertible hz).inverse_apply_eq).2 (map_smul (chartFrame (E := 𝔼 n) x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) (θ y) v).symm

end Field

end RicciGeometry
