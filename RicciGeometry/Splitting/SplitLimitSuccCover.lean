module

public import RicciGeometry.Splitting.RicciLimitCover
public import RicciGeometry.GromovHausdorff.Convergence

/-!
# Covering numbers of the approximants of a converging sequence

If `(A j, a j)` converges weakly to a proper space `X`, the closed balls `B̄_R(a j)` are covered,
for all large `j`, by a bounded number of balls of radius `θ`, with centres in `A j`: the
compact ball `B̄_{R+1}(x)` is covered by finitely many `θ/4`-balls, which are pulled back through
the approximations.
-/

@[expose] public section

open Set Metric Filter
open scoped Topology

noncomputable section

universe u v

namespace RicciGeometry

open IntermediateCurvature

/-- **Covers of the approximants.** For a weakly convergent sequence `(A j, a j) → (X, x)` with `X`
proper, for all `R, θ > 0` there is `N` such that for all large `j` the ball `B̄_R(a j)` is covered
by at most `N` closed balls of radius `θ` with centres in `A j`. -/
theorem PointedGHCloseConverges.eventually_cover {A : ℕ → Type u} [∀ j, PseudoMetricSpace (A j)]
    {X : Type v} [MetricSpace X] [ProperSpace X] {a : ∀ j, A j} {x : X}
    (h : PointedGHCloseConverges a x) {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) :
    ∃ N : ℕ, ∀ᶠ j in atTop, ∃ s : Finset (A j), s.card ≤ N ∧
      closedBall (a j) R ⊆ ⋃ c ∈ s, closedBall c θ := by
  classical
  obtain ⟨t, htK, ht, hcov⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall x (R + 1)) (show 0 < θ / 4 by positivity)
  obtain ⟨T, ε, f, hT, hε, hf⟩ := h
  refine ⟨ht.toFinset.card, ?_⟩
  filter_upwards [hf, hT.eventually_ge_atTop (R + 1 + 1),
    hε.eventually (ge_mem_nhds (show (0 : ℝ) < min (θ / 4) (1 / 2) by positivity))] with j hj hTj hεj
  obtain ⟨h1, h2, h3⟩ := hj
  have hε0 : 0 ≤ ε j := dist_nonneg.trans h1
  have hεθ : ε j ≤ θ / 4 := hεj.trans (min_le_left _ _)
  have hε1 : ε j ≤ 1 / 2 := hεj.trans (min_le_right _ _)
  have hex : ∀ y : X, ∃ c : A j, y ∈ closedBall x (R + 1) →
      c ∈ closedBall (a j) (T j) ∧ dist (f j c) y ≤ ε j := by
    intro y
    by_cases hy : y ∈ closedBall x (R + 1)
    · obtain ⟨c, hc, hcy⟩ := h3 y (mem_closedBall.2 (by
        rw [mem_closedBall] at hy; linarith))
      exact ⟨c, fun _ ↦ ⟨hc, hcy⟩⟩
    · exact ⟨a j, fun h' ↦ absurd h' hy⟩
  choose g hg using hex
  refine ⟨ht.toFinset.image g, Finset.card_image_le, fun b hb ↦ ?_⟩
  rw [mem_closedBall] at hb
  have haT : a j ∈ closedBall (a j) (T j) := mem_closedBall_self (by linarith)
  have hbT : b ∈ closedBall (a j) (T j) := mem_closedBall.2 (by linarith)
  have k1 := h2 b hbT (a j) haT
  obtain ⟨k1a, k1b⟩ := abs_le.1 k1
  have hfb : f j b ∈ closedBall x (R + 1) := by
    rw [mem_closedBall]
    linarith [dist_triangle (f j b) (f j (a j)) x]
  obtain ⟨y, hy, hfy⟩ := mem_iUnion₂.1 (hcov hfb)
  rw [mem_ball] at hfy
  have hyb : y ∈ closedBall x (R + 1) := htK hy
  obtain ⟨hgy, hgy'⟩ := hg y hyb
  refine mem_iUnion₂.2 ⟨g y, Finset.mem_image_of_mem _ (ht.mem_toFinset.2 hy), mem_closedBall.2 ?_⟩
  have k2 := h2 b hbT (g y) hgy
  obtain ⟨k2a, k2b⟩ := abs_le.1 k2
  linarith [dist_triangle (f j b) y (f j (g y)), dist_comm y (f j (g y))]

end RicciGeometry
