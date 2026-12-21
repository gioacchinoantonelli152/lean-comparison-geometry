module

public import RicciGeometry.Measure.IsodiametricTransferCover
public import RicciGeometry.GromovHausdorff.PointedConverse

/-!
# Isodiametric transfer, deterministic core

Let `g : X → ℝⁿ` be a map with additive distortion `dθ` on `B̄_{2d}(e)` (distances in `ℝⁿ` measured
at scale `d`), `g e = 0`, `dθ`-dense. For a set `E ⊆ B̄_d(e)` let `Q` be the set of net points of a
finite `h`-net `N` of `B̄_2(0)` whose `h`-ball meets `g(E)`, and `U_Q` the union of those balls. Then
`E ⊆ g⁻¹(U_Q)`; given a finite cover of `U_Q` by balls of radii `r_k ≤ 2`, `ν E` is bounded by the sum
of the ball bounds at radii `d (r_k + 2θ)`, and `diam U_Q ≤ 1 + θ + 4h` if `diam E ≤ d`.
-/

@[expose] public section

open MeasureTheory Measure Set Filter Metric
open scoped ENNReal Topology

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The union of the closed `h`-balls around the points of a finite set `Q ⊆ ℝⁿ`. -/
noncomputable def netUnion (n : ℕ) (h : ℝ) (Q : Finset (𝔼 n)) : Set (𝔼 n) :=
  ⋃ w ∈ (Q : Set (𝔼 n)), closedBall w h

theorem isCompact_netUnion (n : ℕ) (h : ℝ) (Q : Finset (𝔼 n)) : IsCompact (netUnion n h Q) :=
  Q.finite_toSet.isCompact_biUnion fun w _ ↦ isCompact_closedBall w h

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [BorelSpace X] in
theorem exists_net_measure_le {n : ℕ} (ν : Measure X) (e : X) {d θ h δ : ℝ} (hd : 0 < d)
    (hθ8 : θ ≤ 1 / 8) (hθ0 : 0 < θ) (hh : h ≤ 1 / 8) (g : X → 𝔼 n) (hg0 : g e = 0)
    (hdist : ∀ x ∈ closedBall e (2 * d), ∀ x' ∈ closedBall e (2 * d),
      |d * dist (g x) (g x') - dist x x'| ≤ d * θ)
    (hdense : ∀ c ∈ closedBall (0 : 𝔼 n) 2, ∃ z ∈ closedBall e (2 * d), dist (g z) c ≤ θ)
    (hν : ∀ z, dist e z < 3 * d → ∀ r ∈ Ioc 0 (3 * d),
      ν (ball z r) ≤ ENNReal.ofReal ((1 + δ) * unitBallVolume n * r ^ n))
    (N : Finset (𝔼 n)) (hN : ∀ y ∈ closedBall (0 : 𝔼 n) 2, ∃ w ∈ N, dist y w ≤ h)
    (T : Finset (𝔼 n) → Finset ((𝔼 n) × ℝ))
    (hT : ∀ Q ⊆ N, (∀ p ∈ T Q, p.1 ∈ netUnion n h Q ∧ 0 < p.2 ∧ p.2 ≤ 2) ∧
      netUnion n h Q ⊆ ⋃ p ∈ T Q, ball p.1 p.2)
    {E : Set X} (hE : E ⊆ closedBall e d) :
    ∃ Q ⊆ N, ν E ≤ ∑ p ∈ T Q,
        ENNReal.ofReal ((1 + δ) * unitBallVolume n * (d * (p.2 + 2 * θ)) ^ n) ∧
      (ediam E ≤ ENNReal.ofReal d →
        ediam (netUnion n h Q) ≤ ENNReal.ofReal (1 + θ + 4 * h)) := by
  classical
  set Q : Finset (𝔼 n) := N.filter (fun w ↦ ∃ x ∈ E, dist (g x) w ≤ h) with hQ
  have hQN : Q ⊆ N := Finset.filter_subset _ _
  have hE2 : ∀ x ∈ E, x ∈ closedBall e (2 * d) := fun x hx ↦
    closedBall_subset_closedBall (by linarith) (hE hx)
  have hgnorm : ∀ x ∈ E, dist (g x) 0 ≤ 1 + θ := by
    intro x hx
    have hxe : dist x e ≤ d := mem_closedBall.1 (hE hx)
    have h1 := hdist x (hE2 x hx) e (mem_closedBall_self (by linarith))
    rw [hg0] at h1
    have h2 := (abs_le.1 h1).2
    have h3 : d * dist (g x) 0 ≤ d * (1 + θ) := by nlinarith
    exact le_of_mul_le_mul_left h3 hd
  have hmem : ∀ u ∈ netUnion n h Q, ∃ x ∈ E, dist u (g x) ≤ 2 * h := by
    intro u hu
    simp only [netUnion, mem_iUnion, mem_closedBall, Finset.mem_coe, exists_prop] at hu
    obtain ⟨w, hwQ, huw⟩ := hu
    obtain ⟨-, x, hxE, hx⟩ := Finset.mem_filter.1 hwQ
    refine ⟨x, hxE, ?_⟩
    have := dist_triangle u w (g x)
    rw [dist_comm w] at this
    linarith
  have hcov : ∀ x ∈ E, g x ∈ netUnion n h Q := by
    intro x hx
    have hx2 : g x ∈ closedBall (0 : 𝔼 n) 2 := by
      rw [mem_closedBall]; linarith [hgnorm x hx]
    obtain ⟨w, hwN, hw⟩ := hN _ hx2
    have hwQ : w ∈ Q := Finset.mem_filter.2 ⟨hwN, x, hx, hw⟩
    simp only [netUnion, mem_iUnion, mem_closedBall, Finset.mem_coe, exists_prop]
    exact ⟨w, hwQ, hw⟩
  have hTQ := hT Q hQN
  have hcen : ∀ p ∈ T Q, dist p.1 0 ≤ 2 := by
    intro p hp
    obtain ⟨x, hx, hux⟩ := hmem _ (hTQ.1 p hp).1
    have := dist_triangle p.1 (g x) 0
    linarith [hgnorm x hx]
  have key : ∀ p ∈ T Q, ∃ z, dist e z < 3 * d ∧
      {x | x ∈ E ∧ g x ∈ ball p.1 p.2} ⊆ ball z (d * (p.2 + 2 * θ)) := by
    intro p hp
    obtain ⟨z, hzc, hzd⟩ := hdense p.1 (mem_closedBall.2 (hcen p hp))
    refine ⟨z, ?_, ?_⟩
    · rw [dist_comm]; have := mem_closedBall.1 hzc; linarith
    · rintro x ⟨hxE, hxb⟩
      rw [mem_ball] at hxb
      rw [mem_ball]
      have h1 := hdist x (hE2 x hxE) z hzc
      have h2 := (abs_le.1 h1).1
      have h3 : dist (g x) (g z) < p.2 + θ := by
        have := dist_triangle (g x) p.1 (g z)
        rw [dist_comm (g z) p.1] at hzd
        linarith
      have h4 : d * dist (g x) (g z) < d * (p.2 + θ) := mul_lt_mul_of_pos_left h3 hd
      nlinarith
  have : Nonempty X := ⟨e⟩
  choose! z hz using key
  refine ⟨Q, hQN, ?_, ?_⟩
  · have hsub : E ⊆ ⋃ p ∈ T Q, ball (z p) (d * (p.2 + 2 * θ)) := by
      intro x hx
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hTQ.2 (hcov x hx))
      exact mem_iUnion₂.2 ⟨p, hp, (hz p hp).2 ⟨hx, hxp⟩⟩
    calc ν E ≤ ν (⋃ p ∈ T Q, ball (z p) (d * (p.2 + 2 * θ))) := measure_mono hsub
      _ ≤ ∑ p ∈ T Q, ν (ball (z p) (d * (p.2 + 2 * θ))) := measure_biUnion_finset_le _ _
      _ ≤ _ := Finset.sum_le_sum fun p hp ↦ by
          obtain ⟨-, hp0, hp2⟩ := hTQ.1 p hp
          exact hν (z p) (hz p hp).1 _ ⟨by positivity, by nlinarith⟩
  · intro hEd
    apply Metric.ediam_le_of_forall_dist_le
    intro u hu u' hu'
    obtain ⟨x, hx, hux⟩ := hmem u hu
    obtain ⟨x', hx', hux'⟩ := hmem u' hu'
    have hxx : dist x x' ≤ d := by
      have := (edist_le_ediam_of_mem hx hx').trans hEd
      rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hd.le] at this
      exact this
    have h1 := (abs_le.1 (hdist x (hE2 x hx) x' (hE2 x' hx'))).2
    have h2 : d * dist (g x) (g x') ≤ d * (1 + θ) := by nlinarith
    have h3 := le_of_mul_le_mul_left h2 hd
    have t := dist_triangle4 u (g x) (g x') u'
    rw [dist_comm (g x') u'] at t
    linarith

end RicciGeometry
