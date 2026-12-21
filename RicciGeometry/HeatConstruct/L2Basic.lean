module

public import IntermediateCurvature.PDE.Dirichlet2
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# `L²(M)` on a closed manifold (heat-kernel construction)

On a compact manifold with its Riemannian volume `μ`:

* `heatL2_isFiniteMeasure`, `heatL2_isOpenPosMeasure`;
* `heatL2ToL2 : C(M, ℝ) →L[ℝ] Lp ℝ 2 μ`, injective, inner product `∫ f g dμ`;
* `heatL2_denseRange`: continuous functions are dense in `L²(μ)`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- On a compact manifold the Riemannian volume is finite. -/
theorem heatL2_isFiniteMeasure [CompactSpace M] (hμ : IsRiemannianVolume n M μ) :
    IsFiniteMeasure μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  exact ⟨(isCompact_univ (X := M)).measure_lt_top (μ := μ)⟩

/-- Nonempty open sets have positive Riemannian volume. -/
theorem heatL2_isOpenPosMeasure (hμ : IsRiemannianVolume n M μ) : μ.IsOpenPosMeasure :=
  PDE.isOpenPosMeasure_of_isRiemannianVolume hμ

/-- The Riemannian volume of a closed manifold is weakly regular. -/
theorem heatL2_weaklyRegular [CompactSpace M] (hμ : IsRiemannianVolume n M μ) :
    μ.WeaklyRegular := by
  have := heatL2_isFiniteMeasure hμ
  exact Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure μ

variable [CompactSpace M]

/-- A continuous function on the closed manifold `M`, viewed as an element of `L²(μ)`. -/
def heatL2ToL2 (hμ : IsRiemannianVolume n M μ) : C(M, ℝ) →L[ℝ] Lp ℝ 2 μ :=
  haveI := heatL2_isFiniteMeasure hμ
  ContinuousMap.toLp 2 μ ℝ

theorem heatL2ToL2_ae (hμ : IsRiemannianVolume n M μ) (f : C(M, ℝ)) :
    heatL2ToL2 hμ f =ᵐ[μ] f := by
  have := heatL2_isFiniteMeasure hμ
  exact ContinuousMap.coeFn_toLp μ f

theorem heatL2ToL2_injective (hμ : IsRiemannianVolume n M μ) :
    Function.Injective (heatL2ToL2 hμ) := by
  have := heatL2_isFiniteMeasure hμ
  have := heatL2_isOpenPosMeasure hμ
  exact ContinuousMap.toLp_injective μ

/-- Every continuous function lies in `L²(μ)`. -/
theorem heatL2_memLp (hμ : IsRiemannianVolume n M μ) {f : M → ℝ} (hf : Continuous f) :
    MemLp f 2 μ := by
  have := heatL2_isFiniteMeasure hμ
  exact hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- The inner product on `L²(μ)` of two continuous functions is `∫ f g dμ`. -/
theorem heatL2_inner_toL2 (hμ : IsRiemannianVolume n M μ) (f g : C(M, ℝ)) :
    ⟪heatL2ToL2 hμ f, heatL2ToL2 hμ g⟫ = ∫ x, f x * g x ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [heatL2ToL2_ae hμ f, heatL2ToL2_ae hμ g] with x hf hg
  rw [hf, hg]
  simp [mul_comm]

/-- Continuous functions are dense in `L²(μ)`. -/
theorem heatL2_denseRange (hμ : IsRiemannianVolume n M μ) :
    DenseRange (heatL2ToL2 hμ) := by
  have := heatL2_isFiniteMeasure hμ
  have := heatL2_weaklyRegular hμ
  exact ContinuousMap.toLp_denseRange ℝ μ ℝ (by simp)

end RicciGeometry
