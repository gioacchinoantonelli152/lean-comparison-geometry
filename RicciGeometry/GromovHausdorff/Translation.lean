module

public import RicciGeometry.GromovHausdorff.Approximations
public import RicciGeometry.GromovHausdorff.Distance

/-!
# Translation between the two Gromov–Hausdorff conventions

The interior Reifenberg project measures closeness with the extended GH distance `ghEDist`; the
intermediate-curvature project uses approximation maps with bounded distortion (`DistortionLE`)
and dense image. This file proves the direction available from the sources: a GH bound gives a
map with bounded distortion on the whole space and dense image, in the intermediate-curvature
convention. The converse and the pointed/closed-ball versions are recorded as planned bridges in
`ROADMAP.md`.
-/

public section

open Set

namespace RicciGeometry

/-- If `d_GH(X, Y) < r` with `r > 0`, there is `f : X → Y` whose distortion on all of `X` is at most
`2r` (in the sense of `IntermediateCurvature.DistortionLE`) and whose image is `2r`-dense in `Y`. -/
theorem exists_distortionLE_of_ghEDist_lt {X : Type*} {Y : Type*} [MetricSpace X] [MetricSpace Y]
    {r : ℝ} (hr : 0 < r) (h : ReifenbergCheegerColding.ghEDist X Y < ENNReal.ofReal r) :
    ∃ f : X → Y, IntermediateCurvature.DistortionLE f univ (2 * r) ∧
      ∀ y : Y, ∃ x : X, dist (f x) y ≤ 2 * r := by
  obtain ⟨f, hdist, hdense⟩ := ReifenbergCheegerColding.exists_approximation_of_ghEDist_lt hr h
  refine ⟨f, fun x _ x' _ ↦ (hdist x x').le, fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := hdense y
  exact ⟨x, hx.le⟩

end RicciGeometry
