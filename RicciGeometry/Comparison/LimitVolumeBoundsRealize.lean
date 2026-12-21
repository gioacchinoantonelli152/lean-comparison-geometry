module

public import RicciGeometry.GromovHausdorff.BallFlatLimit
public import RicciGeometry.GromovHausdorff.PointedBridge
public import RicciGeometry.Cone.PointedBalls

/-!
# Recentred ball closeness through a realization

`pghEDist_eball_le_of_realization`: if isometric embeddings `Φ : A → Z`, `Ψ : X → Z` satisfy the
clauses of Definition 9.6 at scale `(ε, R)` around the base points `(a₀, x)`, and `a ∈ A`,
`x' ∈ X` satisfy `d(Φ a, Ψ x') ≤ ε`, then the pointed balls `(B_t(a), a)`, `(B_t(x'), x')` are
at pointed GH distance `≤ 640 ε`, for `64 ε ≤ t` and `R ≥ t + 8ε + d(x', x) + 2ε`
(both `A`, `X` having approximate segments, `A`, `X` proper).
The clauses around `(a₀, x)` are transported to `(a, x')` and `exists_map_of_isometry` produces
the approximation.
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped ENNReal Topology

universe u v w

namespace RicciGeometry

open IntermediateCurvature

variable {A : Type u} [MetricSpace A] [ProperSpace A] {X : Type v} [MetricSpace X]
  [ProperSpace X] {Z : Type w} [MetricSpace Z]

theorem pghEDist_eball_le_of_realization {Φ : A → Z} {Ψ : X → Z} (hΦ : Isometry Φ)
    (hΨ : Isometry Ψ) (hA : HasApproxSegments A) (hX : HasApproxSegments X) {a₀ : A} {x : X}
    {ε R : ℝ} (hε : 0 < ε) (hbase : dist (Φ a₀) (Ψ x) ≤ ε)
    (h2 : Φ '' closedBall a₀ R ⊆ cthickening ε (Ψ '' closedBall x (R + ε)))
    (h3 : Ψ '' closedBall x R ⊆ cthickening ε (Φ '' closedBall a₀ (R + ε)))
    {a : A} {x' : X} (hax : dist (Φ a) (Ψ x') ≤ ε) {t : ℝ} (ht : 0 < t) (h64 : 64 * ε ≤ t)
    (hR : t + 8 * ε + dist x' x + 2 * ε ≤ R) :
    pghEDist (EBall a t) (EBall x' t) (EBall.center a ht) (EBall.center x' ht) ≤
      ENNReal.ofReal (640 * ε) := by
  set D := dist x' x with hD
  set R' : ℝ := t + 8 * ε with hR'
  have hR'0 : 0 < R' := by positivity
  have hD0 : 0 ≤ D := dist_nonneg
  have hΨx : dist (Ψ x') (Ψ x) = D := hΨ.dist_eq x' x
  have haa₀ : dist a a₀ ≤ D + 2 * ε := by
    rw [← hΦ.dist_eq]
    have := dist_triangle4 (Φ a) (Ψ x') (Ψ x) (Φ a₀)
    rw [dist_comm (Ψ x) (Φ a₀)] at this
    linarith
  -- the clauses transported to `(a, x')` at scale `(2ε, R')`
  have h2' : Φ '' closedBall a R' ⊆ cthickening (2 * ε) (Ψ '' closedBall x' (R' + 2 * ε)) := by
    rintro _ ⟨p, hp, rfl⟩
    have hp0 : p ∈ closedBall a₀ R := by
      rw [mem_closedBall] at hp ⊢
      linarith [dist_triangle p a a₀]
    have hmem := h2 ⟨p, hp0, rfl⟩
    rw [((isCompact_closedBall _ _).image hΨ.continuous).cthickening_eq_biUnion_closedBall
      hε.le] at hmem
    obtain ⟨w, ⟨y, hy, rfl⟩, hw⟩ := mem_iUnion₂.1 hmem
    have hw' := mem_closedBall.1 hw
    refine mem_cthickening_of_dist_le _ (Ψ y) _ _ ⟨y, ?_, rfl⟩ (by linarith)
    rw [mem_closedBall, ← hΨ.dist_eq]
    have hpa : dist (Φ p) (Φ a) ≤ R' := by rw [hΦ.dist_eq]; exact mem_closedBall.1 hp
    have := dist_triangle4 (Ψ y) (Φ p) (Φ a) (Ψ x')
    rw [dist_comm (Ψ y) (Φ p)] at this
    linarith
  have h3' : Ψ '' closedBall x' R' ⊆ cthickening (2 * ε) (Φ '' closedBall a (R' + 2 * ε)) := by
    rintro _ ⟨w, hw, rfl⟩
    have hw0 : w ∈ closedBall x R := by
      rw [mem_closedBall] at hw ⊢
      linarith [dist_triangle w x' x]
    have hmem := h3 ⟨w, hw0, rfl⟩
    rw [((isCompact_closedBall _ _).image hΦ.continuous).cthickening_eq_biUnion_closedBall
      hε.le] at hmem
    obtain ⟨_, ⟨b, hb, rfl⟩, hbw⟩ := mem_iUnion₂.1 hmem
    have hbw' := mem_closedBall.1 hbw
    refine mem_cthickening_of_dist_le _ (Φ b) _ _ ⟨b, ?_, rfl⟩ (by linarith)
    rw [mem_closedBall, ← hΦ.dist_eq]
    have hwx : dist (Ψ w) (Ψ x') ≤ R' := by rw [hΨ.dist_eq]; exact mem_closedBall.1 hw
    have := dist_triangle4 (Φ b) (Ψ w) (Ψ x') (Φ a)
    rw [dist_comm (Φ b) (Ψ w), dist_comm (Ψ x') (Φ a)] at this
    linarith
  obtain ⟨f, hb, hdist, hdense⟩ := exists_map_of_isometry hΦ hΨ (a := a) (b := x')
    (ε := 2 * ε) (R := R') (by positivity) hR'0 (by linarith) h2' h3'
  have hgh := ghClose_of_weak hA (f := f) (a := a) (b := x') (T := R') (ε := 4 * (2 * ε))
    (R := t) (η := 4 * (2 * ε)) (by positivity) (by positivity) ht.le
    (by rw [hR']; linarith) hb hdist hdense
  have := pghEDist_eball_le_of_ghClose hA hX ht (by positivity) (by linarith) hgh
  refine this.trans (ENNReal.ofReal_le_ofReal (by linarith))

end RicciGeometry
