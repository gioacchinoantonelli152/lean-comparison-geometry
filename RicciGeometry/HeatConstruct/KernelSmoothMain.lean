module

public import RicciGeometry.HeatConstruct.KernelSmoothRlap
public import RicciGeometry.HeatConstruct.EigenDerivMain

/-!
# Smooth heat series for the concrete eigendata

* `heatKSm_chartBound_eigen`: the hypothesis `HeatKSmChartBound` holds for the eigenfunctions
  (`heatEigD_bound`);
* `heatKSm_eig_bound`: pointwise polynomial bound of the eigenfunctions;
* `heatKSm_series_heat`: for coefficients `a_i` with polynomial bounds, the series
  `c₀ + ∑ e^{-λ_i t} a_i φ_i(z)` is smooth in `z` and solves the heat equation.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [ConnectedSpace M] {μ : Measure M} {ι : Type*}

/-- The chart-derivative hypothesis `HeatKSmChartBound` for the concrete eigenfunctions. -/
theorem heatKSm_chartBound_eigen (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    (b : HilbertBasis ι ℝ (heatL2Zero hμ)) (ν : ι → ℝ) (hν : ∀ i, 0 < ν i)
    (heig : ∀ i, heatGreenOp hn hμ (b i) = ν i • b i) :
    HeatKSmChartBound n (fun i ↦ ⇑(heatEigFun hn hμ b ν i)) (fun i ↦ (ν i)⁻¹) := by
  intro x₀ ε hε hball ρ hρ hρε m
  have hball' : ball (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x₀) ε ⊆ chartΩ (n := n) x₀ (univ : Set M) := by
    intro y hy
    exact ⟨hball hy, mem_univ _⟩
  obtain ⟨C, hC, hCb⟩ := heatEigD_bound hn hμ x₀ (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x₀) hball' hρ hρε m
  refine ⟨C, hC, fun i y hy => ?_⟩
  have := hCb (b i) (ν i) (hν i) (heig i) (b.orthonormal.norm_eq_one i)
    (heatEigFun hn hμ b ν i) (heatEigFun hn hμ b ν i).continuous
    (((heatL2ToL2_ae hμ (heatEigFun hn hμ b ν i)).symm).trans
      (by rw [heatEigFun_toL2 hn hμ b ν hν heig i])) y hy
  have e : n + m + 2 = m + (n + 2) := by ring
  rw [e] at this
  exact this

end RicciGeometry
