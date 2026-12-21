module

public import RicciGeometry.HeatConstruct.SpectralBasis
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Countability of the eigenbasis index (heat-kernel construction)

`L²(M)` is second countable for a closed manifold `M` with its (finite) Riemannian volume, hence
every orthonormal family in `L²₀(M)` is countable; in particular the Hilbert basis of
`heatSpec_exists_hilbertBasis` has a countable index type.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function Metric Module
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- An orthonormal family in a separable inner product space has countable index. -/
theorem heatSpec_orthonormal_countable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace.SeparableSpace E] {ι : Type*} {v : ι → E} (hv : Orthonormal ℝ v) :
    Countable ι := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense E
  have : ∀ i, ∃ d ∈ D, dist (v i) d < 1 / 2 := fun i ↦ by
    obtain ⟨d, hd, h⟩ := hD.exists_dist_lt (v i) (by norm_num : (0 : ℝ) < 1 / 2)
    exact ⟨d, hd, h⟩
  choose d hdD hd using this
  have hinj : Function.Injective fun i ↦ (⟨d i, hdD i⟩ : D) := by
    intro i j hij
    by_contra hne
    have hdij : d i = d j := congrArg Subtype.val hij
    have h2 : dist (v i) (v j) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, hv.1 i, hv.1 j, hv.2 hne]
      norm_num
    have h3 : dist (v i) (v j) < 1 := by
      calc dist (v i) (v j) ≤ dist (v i) (d i) + dist (d i) (v j) := dist_triangle _ _ _
        _ = dist (v i) (d i) + dist (v j) (d j) := by rw [hdij, dist_comm (d j) (v j)]
        _ < 1 := by linarith [hd i, hd j]
    have h5 := dist_nonneg (x := v i) (y := v j)
    nlinarith
  have := hDc.to_subtype
  exact hinj.countable

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [ConnectedSpace M] {μ : Measure M}

/-- `L²(M, μ)` is second countable for a closed manifold with its Riemannian volume. -/
theorem heatSpec_secondCountableL2 (hμ : IsRiemannianVolume n M μ) :
    SecondCountableTopology (Lp ℝ 2 μ) := by
  have := heatL2_isFiniteMeasure hμ
  have : Fact ((2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology M := inferInstance
  have : MeasurableSpace.CountablyGenerated M := inferInstance
  infer_instance

/-- `L²(M, μ)` is separable for a closed manifold with its Riemannian volume. -/
theorem heatSpec_separableL2 (hμ : IsRiemannianVolume n M μ) :
    TopologicalSpace.SeparableSpace (Lp ℝ 2 μ) := by
  have := heatSpec_secondCountableL2 hμ
  infer_instance

/-- `L²₀(M)` is separable. -/
theorem heatSpec_separableL2Zero (hμ : IsRiemannianVolume n M μ) :
    TopologicalSpace.SeparableSpace (heatL2Zero hμ) := by
  have := heatSpec_secondCountableL2 hμ
  infer_instance

/-- **Countable eigenbasis**: the Hilbert basis of `heatSpec_exists_hilbertBasis` has countable index. -/
theorem heatSpec_exists_hilbertBasis_countable (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) :
    ∃ (ι : Type) (_ : Countable ι) (b : HilbertBasis ι ℝ (heatL2Zero hμ)) (ν : ι → ℝ),
      (∀ i, 0 < ν i) ∧ (∀ i, heatGreenOp hn hμ (b i) = ν i • b i) ∧
        ∀ c : ℝ, {i | ν i = c}.Finite := by
  obtain ⟨ι, b, ν, h1, h2, h3⟩ := heatSpec_exists_hilbertBasis hn hμ
  have := heatSpec_separableL2Zero hμ
  have hc : Countable ι := heatSpec_orthonormal_countable (v := fun i ↦ b i) b.orthonormal
  exact ⟨ι, hc, b, ν, h1, h2, h3⟩

end RicciGeometry
