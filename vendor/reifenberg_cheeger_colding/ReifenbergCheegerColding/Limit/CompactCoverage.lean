module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith

public section
open Set Filter Metric
open scoped Topology
namespace ReifenbergCheegerColding

/-- Uniformly vanishing errors and approximate preimages in a fixed compact set
put each target point in the image of the continuous limiting map. -/
theorem subset_image_of_compact_approximation
    {X Z : Type*} [TopologicalSpace X] [MetricSpace Z]
    {K : Set X} {S : Set Z} (hK : IsCompact K)
    (F : X → Z) (hF : ContinuousOn F K) (f : ℕ → X → Z) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0))
    (hclose : ∀ n x, x ∈ K → dist (F x) (f n x) ≤ e n)
    (hdense : ∀ n z, z ∈ S → ∃ x ∈ K, dist (f n x) z ≤ e n) :
    S ⊆ F '' K := by
  intro z hz
  have hclosed : IsClosed (F '' K) := (hK.image_of_continuousOn hF).isClosed
  rw [← hclosed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro δ hδ
  obtain ⟨n, hn⟩ := ((tendsto_order.mp he).2 (δ / 2) (by linarith only [hδ])).exists
  obtain ⟨x, hx, hdist⟩ := hdense n z hz
  refine ⟨F x, mem_image_of_mem F hx, ?_⟩
  have htri := dist_triangle (F x) (f n x) z
  have hcx := hclose n x hx
  rw [dist_comm]
  linarith only [htri, hcx, hdist, hn]

/-- Protected compact preimages give coverage even when the open parameter
space itself is not complete. All error budgets are explicit. -/
theorem subset_range_of_protected_approximation
    {X Z : Type*} [MetricSpace X] [ProperSpace X] [MetricSpace Z]
    {U : Set X} (x₀ : U) (z₀ : Z) (S : Set Z)
    (F : U → Z) (hF : Continuous F) (f : ℕ → U → Z) (g : U → Z)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (a c d η R ρ : ℝ)
    (hprotected : Metric.closedBall (x₀ : X) ρ ⊆ U)
    (hbudget : R + a + c + d + η ≤ ρ)
    (hS : S ⊆ Metric.closedBall z₀ R)
    (he_bound : ∀ n, e n ≤ η)
    (hcenter : dist (g x₀) z₀ ≤ c)
    (hdist : ∀ x, dist x x₀ ≤ dist (g x) (g x₀) + a)
    (hmove : ∀ n x, dist (f n x) (g x) ≤ d)
    (hclose : ∀ n x, dist (F x) (f n x) ≤ e n)
    (hdense : ∀ n z, z ∈ S → ∃ x, dist (f n x) z ≤ e n) :
    S ⊆ range F := by
  let K : Set U := Subtype.val ⁻¹' Metric.closedBall (x₀ : X) ρ
  have hK : IsCompact K := by
    apply Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
      (isCompact_closedBall (x₀ : X) ρ)
    simpa only [Subtype.range_val] using hprotected
  have hdenseK : ∀ n z, z ∈ S → ∃ x ∈ K, dist (f n x) z ≤ e n := by
    intro n z hz
    obtain ⟨x, hx⟩ := hdense n z hz
    refine ⟨x, ?_, hx⟩
    change dist (x : X) (x₀ : X) ≤ ρ
    have htri := dist_triangle4 (g x) (f n x) z (g x₀)
    have htri' := dist_triangle z z₀ (g x₀)
    have hzR : dist z z₀ ≤ R := hS hz
    have hmovex := hmove n x
    have hdistx := hdist x
    have hen := he_bound n
    rw [dist_comm (g x) (f n x)] at htri
    rw [dist_comm z₀ (g x₀)] at htri'
    change dist (x : X) (x₀ : X) ≤ dist (g x) (g x₀) + a at hdistx
    linarith only [htri, htri', hzR, hmovex, hdistx, hen, hx, hcenter, hbudget]
  exact (subset_image_of_compact_approximation hK F hF.continuousOn f e he
    (fun n x _ => hclose n x) hdenseK).trans (image_subset_range _ _)

end ReifenbergCheegerColding
