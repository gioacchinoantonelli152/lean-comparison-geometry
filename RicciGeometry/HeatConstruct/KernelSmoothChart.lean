module

public import RicciGeometry.HeatConstruct.KernelSmoothAbs
public import RicciGeometry.HeatConstruct.KernelSeries
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Chart bumps for the heat-kernel series

The hypothesis `HeatKSmChartBound` records polynomial bounds, in `(1 + λ_i)`, for the chart derivatives
of the eigenfunctions (proved for the concrete eigenfunctions in `heatKSm_chartBound_eigen` from
`heatEigD_bound`).  Under it, a chart bump times `φ_i ∘ Ψ⁻¹` is a globally `C^∞` family with
`heatKSmPB` bounds.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

universe u

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] {ι : Type*}

/-- Polynomial bounds, uniform in `i`, for the chart derivatives of the family `φ i` on small balls
inside chart targets. -/
def HeatKSmChartBound (n : ℕ) {M : Type u} [TopologicalSpace M] [ChartedSpace (𝔼 n) M]
    {ι : Type*} (φ : ι → M → ℝ) (lam : ι → ℝ) : Prop :=
  ∀ (x₀ : M) {ε : ℝ}, 0 < ε →
    ball (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x₀) ε ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target →
    ∀ {ρ : ℝ}, 0 < ρ → ρ < ε → ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ i, ∀ y ∈ closedBall (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x₀) ρ,
        ‖iteratedFDeriv ℝ m (φ i ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y‖ ≤
          C * (1 + lam i) ^ (m + (n + 2))

/-- A chart bump times the chart representatives of `φ i` is a `heatKSmPB` family. -/
theorem heatKSm_chart_PB {φ : ι → M → ℝ} {lam : ι → ℝ}
    (hφ : ∀ i, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (φ i)) (hl : ∀ i, 0 ≤ lam i)
    (hb : HeatKSmChartBound n φ lam) (x₀ : M) :
    ∃ c : ContDiffBump (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x₀),
      heatKSmPB lam (n + 2) (fun _ => (1 : ℝ))
        (fun i a => c a * φ i ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm a)) := by
  set y₀ := extChartAt 𝓘(ℝ, 𝔼 n) x₀ x₀ with hy₀
  have hy : y₀ ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := mem_extChartAt_target x₀
  obtain ⟨ε, hε, hεt⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x₀) y₀ hy
  let c : ContDiffBump y₀ := ⟨ε / 8, ε / 4, by positivity, by linarith⟩
  have hc : c.rOut < ε := by show ε / 4 < ε; linarith
  have hfc : ∀ i, ContDiffOn ℝ ∞ (φ i ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) (ball y₀ ε) := fun i =>
    (ContMDiffOn.contDiffOn
      ((hφ i).comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))).mono hεt
  refine ⟨c, fun i => heatKSm_bump_mul_contDiff c hc (hfc i), fun m => ?_⟩
  obtain ⟨K, hK, hKb⟩ := heatKSm_bump_mul_bound c hc m
  have hbd : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ y ∈ closedBall y₀ (ε / 2),
      ‖iteratedFDeriv ℝ k (φ i ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y‖ ≤
        C * (1 + lam i) ^ (k + (n + 2)) := fun k => hb x₀ hε hεt (ρ := ε / 2) (by positivity)
    (by linarith) k
  choose Ck hCk0 hCk using hbd
  set S : ℝ := ∑ k ∈ Finset.range (m + 1), Ck k with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => hCk0 k
  refine ⟨K * S, mul_nonneg hK hS0, fun i x => ?_⟩
  have hli := hl i
  have h1 : (1 : ℝ) ≤ 1 + lam i := by linarith
  have key := hKb (hfc i) (S * (1 + lam i) ^ (m + (n + 2))) (by positivity)
    (fun k hk y hy => ?_) x
  · calc _ ≤ K * (S * (1 + lam i) ^ (m + (n + 2))) := key
      _ = _ := by ring
  · have hy' : y ∈ closedBall y₀ (ε / 2) := closedBall_subset_closedBall
      (show c.rOut ≤ ε / 2 by show ε / 4 ≤ ε / 2; linarith) hy
    calc ‖iteratedFDeriv ℝ k (φ i ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y‖
        ≤ Ck k * (1 + lam i) ^ (k + (n + 2)) := hCk k i y hy'
      _ ≤ S * (1 + lam i) ^ (m + (n + 2)) := by
        refine mul_le_mul ?_ (pow_le_pow_right₀ h1 (by omega)) (by positivity) hS0
        exact Finset.single_le_sum (f := Ck) (fun k _ => hCk0 k)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

/-- Near `x₀` the chart bump is `1` and the point lies in the chart source. -/
theorem heatKSm_chart_eventually (x₀ : M) (c : ContDiffBump (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x₀)) :
    ∀ᶠ x in 𝓝 x₀, x ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source ∧ c (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x) = 1 := by
  have h1 := extChartAt_source_mem_nhds (I := 𝓘(ℝ, 𝔼 n)) x₀
  have h2 : ∀ᶠ x in 𝓝 x₀, extChartAt 𝓘(ℝ, 𝔼 n) x₀ x ∈ ball (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x₀) c.rIn :=
    (continuousAt_extChartAt (I := 𝓘(ℝ, 𝔼 n)) x₀).eventually (ball_mem_nhds _ c.rIn_pos)
  filter_upwards [h1, h2] with x hx1 hx2
  exact ⟨hx1, c.one_of_mem_closedBall (ball_subset_closedBall hx2)⟩

end RicciGeometry
