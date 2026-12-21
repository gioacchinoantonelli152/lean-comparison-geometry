module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# A finite chart-ball atlas with a smooth partition of unity on a compact manifold

`ChartPOU n M`: finitely many points `pt i`, closed balls
`closedBall (ctr i) (rad i)` inside the chart targets `(extChartAt (pt i)).target` and smooth
`chi i : M → ℝ`, `0 ≤ chi i`, `∑ chi i = 1`, `tsupport (chi i) ⊆ (extChartAt (pt i)).symm '' ball (ctr i) (rad i)`
(so inside the interior of the closed ball).  Existence on a compact manifold: `exists_chartPOU`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter Metric
open scoped Manifold ContDiff Topology

universe u

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable (n : ℕ) (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]

/-- A finite smooth partition of unity subordinate to chart balls. -/
structure ChartPOU where
  /-- number of charts -/
  N : ℕ
  /-- the chart base points -/
  pt : Fin N → M
  /-- centres of the closed balls in the chart targets -/
  ctr : Fin N → 𝔼 n
  /-- radii -/
  rad : Fin N → ℝ
  rad_pos : ∀ i, 0 < rad i
  closedBall_subset : ∀ i, closedBall (ctr i) (rad i) ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) (pt i)).target
  /-- the partition of unity -/
  chi : Fin N → M → ℝ
  contMDiff_chi : ∀ i, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (chi i)
  chi_nonneg : ∀ i z, 0 ≤ chi i z
  sum_chi : ∀ z, ∑ i, chi i z = 1
  tsupport_chi : ∀ i, tsupport (chi i) ⊆
    (extChartAt 𝓘(ℝ, 𝔼 n) (pt i)).symm '' ball (ctr i) (rad i)

variable {n M}

namespace ChartPOU

variable (P : ChartPOU n M)

theorem ball_subset (i : Fin P.N) :
    ball (P.ctr i) (P.rad i) ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).target :=
  ball_subset_closedBall.trans (P.closedBall_subset i)

theorem tsupport_chi_subset_interior (i : Fin P.N) :
    tsupport (P.chi i) ⊆
      (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).symm '' _root_.interior (closedBall (P.ctr i) (P.rad i)) := by
  refine (P.tsupport_chi i).trans (image_mono ?_)
  rw [_root_.interior_closedBall _ (P.rad_pos i).ne']

theorem chi_eq_zero_of_notMem_source {i : Fin P.N} {z : M}
    (hz : z ∉ (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).source) : P.chi i z = 0 := by
  by_contra h
  obtain ⟨y, hy, rfl⟩ := P.tsupport_chi i (subset_tsupport _ h)
  exact hz ((extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).map_target (P.ball_subset i hy))

theorem chi_eq_zero_of_notMem_image {i : Fin P.N} {z : M}
    (hz : z ∉ (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).symm '' ball (P.ctr i) (P.rad i)) :
    P.chi i z = 0 := by
  by_contra h
  exact hz (P.tsupport_chi i (subset_tsupport _ h))

end ChartPOU

variable [CompactSpace M]

/-- **Finite chart atlas with a smooth partition of unity** on a compact manifold. -/
theorem exists_chartPOU : Nonempty (ChartPOU n M) := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have hr : ∀ x : M, ∃ r : ℝ, 0 < r ∧
      ball (extChartAt 𝓘(ℝ, 𝔼 n) x x) (2 * r) ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x).target := by
    intro x
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x) _
      (mem_extChartAt_target x)
    exact ⟨ε / 2, by positivity, by rw [show 2 * (ε / 2) = ε by ring]; simpa using hsub⟩
  choose r hr0 hrt using hr
  set Uo : M → Set M := fun x ↦ (extChartAt 𝓘(ℝ, 𝔼 n) x).source ∩
    extChartAt 𝓘(ℝ, 𝔼 n) x ⁻¹' ball (extChartAt 𝓘(ℝ, 𝔼 n) x x) (r x) with hUo
  have hUoo : ∀ x, IsOpen (Uo x) := fun x ↦ (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) isOpen_ball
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
    fun z ↦ ?_, fun i ↦ ?_⟩⟩
  · exact (closedBall_subset_ball (by linarith [hr0 (pt i)])).trans (hrt (pt i))
  · have := ρ.sum_eq_one (mem_univ z)
    rwa [finsum_eq_sum_of_fintype] at this
  · refine (hρ i).trans ?_
    rintro z ⟨hz1, hz2⟩
    exact ⟨_, hz2, (extChartAt 𝓘(ℝ, 𝔼 n) (pt i)).left_inv hz1⟩

end RicciGeometry
