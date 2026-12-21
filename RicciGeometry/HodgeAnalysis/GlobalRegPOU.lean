module

public import RicciGeometry.HodgeAnalysis.AtlasPOU

/-!
# A chart-ball atlas adapted to a predicate

`exists_chartPOU_of`: on a compact manifold, if every point `x` has arbitrarily small admissible radii
`r` (a predicate `Q x r`) with `ball (φ_x x) (2 r) ⊆ target`, then there is a `ChartPOU` whose charts
`i` all satisfy `Q (pt i) (rad i)` and `ctr i = φ_{pt i} (pt i)`.  This is the proof of `exists_chartPOU` with the radius chosen
from `Q`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter Metric
open scoped Manifold ContDiff Topology

universe u

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [CompactSpace M]

/-- **Chart-ball atlas adapted to a predicate.** -/
theorem exists_chartPOU_of (Q : M → ℝ → Prop)
    (hQ : ∀ x : M, ∃ r : ℝ, 0 < r ∧
      ball (extChartAt 𝓘(ℝ, 𝔼 n) x x) (2 * r) ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x).target ∧ Q x r) :
    ∃ P : ChartPOU n M, (∀ i, P.ctr i = extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i) (P.pt i)) ∧
      ∀ i, Q (P.pt i) (P.rad i) := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  choose r hr0 hrt hQr using hQ
  set Uo : M → Set M := fun x ↦ (extChartAt 𝓘(ℝ, 𝔼 n) x).source ∩
    extChartAt 𝓘(ℝ, 𝔼 n) x ⁻¹' ball (extChartAt 𝓘(ℝ, 𝔼 n) x x) (r x) with hUo
  have hUoo : ∀ x, IsOpen (Uo x) := fun x ↦
    (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) isOpen_ball
  have hxU : ∀ x, x ∈ Uo x := fun x ↦ ⟨mem_extChartAt_source x, mem_ball_self (hr0 x)⟩
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover Uo (fun x _ ↦ (hUoo x).mem_nhds (hxU x))
  let e := t.equivFin
  let pt : Fin t.card → M := fun i ↦ (e.symm i).1
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, 𝔼 n) isClosed_univ
    (fun i : Fin t.card ↦ Uo (pt i)) (fun i ↦ hUoo _) (by
      intro z _
      obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (ht (mem_univ z))
      exact mem_iUnion.2 ⟨e ⟨x, hxt⟩, by simpa [pt] using hzx⟩)
  refine ⟨⟨t.card, pt, fun i ↦ extChartAt 𝓘(ℝ, 𝔼 n) (pt i) (pt i), fun i ↦ r (pt i),
    fun i ↦ hr0 _, fun i ↦ ?_, fun i ↦ ρ i, fun i ↦ (ρ i).contMDiff, fun i z ↦ ρ.nonneg i z,
    fun z ↦ ?_, fun i ↦ ?_⟩, fun i ↦ rfl, fun i ↦ hQr (pt i)⟩
  · exact (closedBall_subset_ball (by linarith [hr0 (pt i)])).trans (hrt (pt i))
  · have := ρ.sum_eq_one (mem_univ z)
    rwa [finsum_eq_sum_of_fintype] at this
  · refine (hρ i).trans ?_
    rintro z ⟨hz1, hz2⟩
    exact ⟨_, hz2, (extChartAt 𝓘(ℝ, 𝔼 n) (pt i)).left_inv hz1⟩

end RicciGeometry
