module

public import ReifenbergCheegerColding.Metric.GHCoupling

/-!
# Pointed Gromov–Hausdorff distance and open balls as metric spaces

The lecture notes write `d_pGH((B₁(p), p), (B₁(q), q))` without defining it (only pointed GH
*convergence* is defined, Definition 9.6). Reading: it is the
pointed Gromov–Hausdorff distance of the open balls with their restricted distances,

  `d_pGH((X, x), (Y, y)) = inf_d max (d_H(X, Y), d(x, y))`,

the infimum over all pseudometrics `d` on the disjoint union `X ⊔ Y` restricting to the given
metrics on `X` and `Y` (Burago–Burago–Ivanov, §7.3.1 and §8.1; plain Hausdorff normalization, no
factor `1/2`, values in `[0, ∞]`, no compactness). Couplings are those of the interior Reifenberg
source (`ReifenbergCheegerColding.GHCoupling`), so that `pghEDist` dominates its unpointed
`ghEDist`.

Open balls of an extended metric space (a possibly disconnected Riemannian manifold) are metric
spaces, since two points of `B_r(p)` are at distance `< 2r`; no connectedness is needed.
-/

@[expose] public section

open Metric
open scoped ENNReal

universe u v

namespace RicciGeometry

/-- **Pointed Gromov–Hausdorff distance** of pointed metric spaces `(X, x)` and `(Y, y)`: the
infimum over couplings (pseudometrics on `X ⊕ Y` extending both metrics) of the maximum of the
Hausdorff distance of the two copies and the distance of the base points. -/
noncomputable def pghEDist (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y]
    (x : X) (y : Y) : ℝ≥0∞ :=
  ⨅ c : ReifenbergCheegerColding.GHCoupling X Y,
    max c.hausdorffEDist (letI := c.metric; edist (Sum.inl x : X ⊕ Y) (Sum.inr y))

/-- The open ball `B_r(p) = {y | d(p, y) < r}` of an extended metric space, as a type. -/
def EBall {M : Type u} [EMetricSpace M] (p : M) (r : ℝ) : Type u :=
  eball p (ENNReal.ofReal r)

/-- Two points of an open ball are at finite distance. -/
theorem edist_ne_top_of_mem_eball {M : Type u} [EMetricSpace M] (p : M) (r : ℝ)
    (x y : eball p (ENNReal.ofReal r)) : edist x y ≠ ⊤ := by
  have hx : edist p (x : M) < ⊤ := lt_of_lt_of_le (mem_eball'.1 x.2) le_top
  have hy : edist p (y : M) < ⊤ := lt_of_lt_of_le (mem_eball'.1 y.2) le_top
  have h : edist (x : M) (y : M) ≤ edist p x + edist p y := edist_triangle_left _ _ _
  exact ne_top_of_le_ne_top (ENNReal.add_lt_top.2 ⟨hx, hy⟩).ne h

/-- The open ball `B_r(p)` with the restricted distance `d(x, y) = edist(x, y)` (finite). -/
noncomputable instance EBall.instMetricSpace {M : Type u} [EMetricSpace M] (p : M) (r : ℝ) :
    MetricSpace (EBall p r) :=
  EMetricSpace.toMetricSpace (α := eball p (ENNReal.ofReal r)) (edist_ne_top_of_mem_eball p r)

/-- The center of the ball `B_r(p)`, `r > 0`. -/
def EBall.center {M : Type u} [EMetricSpace M] (p : M) {r : ℝ} (hr : 0 < r) : EBall p r :=
  ⟨p, by simpa [mem_eball] using hr⟩

/-- The distance of two points of `B_r(p)` is their distance in `M`. -/
theorem EBall.edist_eq {M : Type u} [EMetricSpace M] {p : M} {r : ℝ} (x y : EBall p r) :
    edist x y = edist (x.1 : M) y.1 := rfl

end RicciGeometry
