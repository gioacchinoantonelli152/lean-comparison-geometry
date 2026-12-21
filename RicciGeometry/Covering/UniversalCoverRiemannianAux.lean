module

public import RicciGeometry.Covering.UniversalCoverManifold
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# Universal cover (auxiliary): tangent data of `UCover` versus `M`

Write `I = 𝓘(ℝ, 𝔼 n)`.  For the pulled-back structure of `UCover n M x₀` (charts
`p ↦ chartAt (pr z) (pr p)`), the tangent coordinate changes, the tangent-bundle trivializations and
the coordinate expression of bilinear forms on tangent spaces coincide with those of `M` at the
projected points (on the chart domains), under the definitional identification
`TangentSpace I z = 𝔼 n = TangentSpace I (pr z)`.  This is the analogue of the open-subset comparison
in `RicciGeometry/Manifold/OpenSubset.lean`.
-/

@[expose] public section

noncomputable section

open Set Function Topology Filter Bundle Manifold ContinuousLinearMap
open scoped ContDiff

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace UCover

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M] [ChartedSpace (𝔼 n) M]
  {x₀ : M} [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] in
/-- Extended charts of `UCover` are those of `M`, read through `pr`, on the chart domain. -/
theorem extChartAt_apply (z p : UCover n M x₀) :
    extChartAt 𝓘(ℝ, 𝔼 n) z p = extChartAt 𝓘(ℝ, 𝔼 n) (pr n M x₀ z) (pr n M x₀ p) :=
  congrArg 𝓘(ℝ, 𝔼 n) (chartAt_apply n M x₀ z p)

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] in
/-- On the target of the extended chart at `z`, `pr` composed with the inverse extended chart is the
inverse extended chart of `M` at `pr z`. -/
theorem pr_comp_extChartAt_symm_eqOn (z : UCover n M x₀) :
    EqOn (pr n M x₀ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) z).symm) (extChartAt 𝓘(ℝ, 𝔼 n) (pr n M x₀ z)).symm
      (extChartAt 𝓘(ℝ, 𝔼 n) z).target := by
  intro w hw
  rw [extChartAt_target] at hw
  exact (isLocalHomeomorph_pr n M x₀).f_pullChart_symm (z := z) hw.1

/-- Tangent coordinate changes of `UCover` are those of `M` at the projected points. -/
theorem tangentCoordChange_eq {x y z : UCover n M x₀} (hz : z ∈ (chartAt (𝔼 n) x).source) :
    tangentCoordChange 𝓘(ℝ, 𝔼 n) x y z =
      tangentCoordChange 𝓘(ℝ, 𝔼 n) (pr n M x₀ x) (pr n M x₀ y) (pr n M x₀ z) := by
  rw [tangentCoordChange_def, tangentCoordChange_def]
  have hp : extChartAt 𝓘(ℝ, 𝔼 n) x z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x).target :=
    (extChartAt 𝓘(ℝ, 𝔼 n) x).map_source (by rwa [_root_.extChartAt_source])
  have heq : EqOn (extChartAt 𝓘(ℝ, 𝔼 n) y ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x).symm)
      (extChartAt 𝓘(ℝ, 𝔼 n) (pr n M x₀ y) ∘ (extChartAt 𝓘(ℝ, 𝔼 n) (pr n M x₀ x)).symm)
      (extChartAt 𝓘(ℝ, 𝔼 n) x).target := by
    intro w hw
    simp only [Function.comp_apply]
    rw [extChartAt_apply, ← Function.comp_apply (f := pr n M x₀),
      pr_comp_extChartAt_symm_eqOn x hw]
  have h2 : extChartAt 𝓘(ℝ, 𝔼 n) x z = extChartAt 𝓘(ℝ, 𝔼 n) x z := rfl
  have h3 : extChartAt 𝓘(ℝ, 𝔼 n) (pr n M x₀ x) (pr n M x₀ z) = extChartAt 𝓘(ℝ, 𝔼 n) x z :=
    (extChartAt_apply x z).symm
  rw [(Filter.eventuallyEq_of_mem (extChartAt_target_mem_nhdsWithin_of_mem hp)
    heq).fderivWithin_eq (heq hp), h3]

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] in
theorem pr_mem_chartAt_source {x z : UCover n M x₀} (hz : z ∈ (chartAt (𝔼 n) x).source) :
    pr n M x₀ z ∈ (chartAt (𝔼 n) (pr n M x₀ x)).source := pr_mem_chart_source n M x₀ hz

/-- The tangent-bundle trivialization of `UCover` at `x`, as a linear map at `z`, is that of `M`. -/
theorem continuousLinearMapAt_trivializationAt_eq {x z : UCover n M x₀}
    (hz : z ∈ (chartAt (𝔼 n) x).source) :
    (trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) x).continuousLinearMapAt ℝ z =
      (trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) (pr n M x₀ x)).continuousLinearMapAt ℝ
        (pr n M x₀ z) := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hz,
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (pr_mem_chartAt_source hz)]
  exact tangentCoordChange_eq (mem_chart_source (𝔼 n) z)

/-- The inverse tangent-bundle trivialization of `UCover` at `x`, at `z`, is that of `M`. -/
theorem symmL_trivializationAt_eq {x z : UCover n M x₀} (hz : z ∈ (chartAt (𝔼 n) x).source) :
    (trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) x).symmL ℝ z =
      (trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) (pr n M x₀ x)).symmL ℝ (pr n M x₀ z) := by
  rw [TangentBundle.symmL_trivializationAt_eq_core hz,
    TangentBundle.symmL_trivializationAt_eq_core (pr_mem_chartAt_source hz)]
  exact tangentCoordChange_eq hz

/-- Bilinear forms on the tangent spaces of `UCover`, written in the tangent-bundle trivializations
of `UCover`, coincide with the same forms written in the trivializations of `M` (on the chart
domain). -/
theorem inCoordinates_bilin_eq {x₁ x : UCover n M x₀} (hx : x ∈ (chartAt (𝔼 n) x₁).source)
    (ϕ : TangentSpace 𝓘(ℝ, 𝔼 n) x →L[ℝ] TangentSpace 𝓘(ℝ, 𝔼 n) x →L[ℝ] ℝ) :
    inCoordinates (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) ((𝔼 n) →L[ℝ] ℝ)
        (fun b : UCover n M x₀ ↦ TangentSpace 𝓘(ℝ, 𝔼 n) b →L[ℝ] ℝ) x₁ x x₁ x ϕ =
      inCoordinates (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) ((𝔼 n) →L[ℝ] ℝ)
        (fun b : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) b →L[ℝ] ℝ)
        (pr n M x₀ x₁) (pr n M x₀ x) (pr n M x₀ x₁) (pr n M x₀ x)
        (id ϕ : TangentSpace 𝓘(ℝ, 𝔼 n) (pr n M x₀ x) →L[ℝ]
          TangentSpace 𝓘(ℝ, 𝔼 n) (pr n M x₀ x) →L[ℝ] ℝ) := by
  have hx' := pr_mem_chartAt_source hx
  have hxb : x ∈ (trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) x₁).baseSet := hx
  have hxb' : pr n M x₀ x ∈
      (trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) (pr n M x₀ x₁)).baseSet := hx'
  ext v w
  rw [inCoordinates_apply_eq₂ hxb hxb (mem_univ _), inCoordinates_apply_eq₂ hxb' hxb' (mem_univ _)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq]
  rw [← Trivialization.symmL_apply (R := ℝ) _ hxb, ← Trivialization.symmL_apply (R := ℝ) _ hxb,
    ← Trivialization.symmL_apply (R := ℝ) _ hxb', ← Trivialization.symmL_apply (R := ℝ) _ hxb',
    symmL_trivializationAt_eq hx]
  rfl

end UCover

end RicciGeometry
