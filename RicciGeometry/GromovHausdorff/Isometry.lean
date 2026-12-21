module

public import RicciGeometry.GromovHausdorff.GHScale
public import RicciGeometry.GromovHausdorff.Pointed

/-!
# Isometry invariance of `ghEDist` and balls as subtypes

* `ghEDist_congr` — `ghEDist` is invariant under isometry equivalences of either factor
  (unpointed analogue of `pghEDist_congr`).
* `ballEBallIsometryEquiv` — for a `MetricSpace`, the open ball `Metric.ball z r` (a subtype with
  the restricted metric, as in the pinned Reifenberg theorem) is isometric to `EBall z r`.
* `ghEDist_ball_eq_eball` — hence `ghEDist` of metric balls equals `ghEDist` of `EBall`s.

(For balls of a manifold versus balls of its `PointedComponent` see `eballIsometryEquiv` in
`RicciGeometry/Cone/ConeLimitManifold.lean`.)
-/

@[expose] public section

open Set Metric
open ReifenbergCheegerColding

universe u u' v v'

namespace RicciGeometry

/-- **Isometry invariance** of `ghEDist` (unpointed). -/
theorem ghEDist_congr {X : Type u} {X' : Type u'} {Y : Type v} {Y' : Type v'}
    [MetricSpace X] [MetricSpace X'] [MetricSpace Y] [MetricSpace Y']
    (e : X ≃ᵢ X') (e' : Y ≃ᵢ Y') : ghEDist X' Y' = ghEDist X Y := by
  have h := ghEDist_eq_of_scale (X' := X') (Y' := Y') (X := X) (Y := Y) one_pos e.symm
    e.symm.surjective (fun a b ↦ by rw [one_mul, e.symm.dist_eq]) e'.symm e'.symm.surjective
    (fun a b ↦ by rw [one_mul, e'.symm.dist_eq])
  simpa using h

section Ball

variable {Z : Type u} [MetricSpace Z]

/-- For a metric space, the open ball `B_r(z)` with the restricted metric (a subtype) is isometric
to `EBall z r`. -/
def ballEBallIsometryEquiv (z : Z) (r : ℝ) : ↥(Metric.ball z r) ≃ᵢ EBall z r where
  toFun a := ⟨a.1, by
    have h := a.2
    rw [Metric.mem_ball] at h
    rw [mem_eball', edist_comm, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).2 h⟩
  invFun a := ⟨a.1, by
    have h := mem_eball'.1 a.2
    rw [edist_comm, edist_dist] at h
    rw [Metric.mem_ball]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).1 h⟩
  left_inv a := Subtype.ext rfl
  right_inv a := Subtype.ext rfl
  isometry_toFun := fun a b ↦ rfl

/-- `ghEDist` of metric balls (subtypes) equals `ghEDist` of the `EBall`s. -/
theorem ghEDist_ball_eq_eball {Z' : Type v} [MetricSpace Z'] (z : Z) (r : ℝ) (z' : Z') (r' : ℝ) :
    ghEDist ↥(Metric.ball z r) ↥(Metric.ball z' r') = ghEDist (EBall z r) (EBall z' r') :=
  (ghEDist_congr (ballEBallIsometryEquiv z r) (ballEBallIsometryEquiv z' r')).symm

end Ball

end RicciGeometry
