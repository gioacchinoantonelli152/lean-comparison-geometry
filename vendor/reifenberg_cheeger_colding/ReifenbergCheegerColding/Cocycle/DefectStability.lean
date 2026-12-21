module

public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.Linarith

public section
namespace ReifenbergCheegerColding

/-- Global value errors relative to isometries control a composition defect
at each starting point. No bound on the intermediate point is needed. -/
theorem dist_comp_defect_le_of_close_isometries
    {E : Type*} [MetricSpace E] (f g h : E → E) (I J K : E ≃ᵢ E)
    (e d : ℝ) (hf : ∀ x, dist (f x) (I x) ≤ e)
    (hg : ∀ x, dist (g x) (J x) ≤ e)
    (hh : ∀ x, dist (h x) (K x) ≤ e)
    (x : E) (hdefect : dist (J (I x)) (K x) ≤ d) :
    dist (g (f x)) (h x) ≤ 3 * e + d := by
  have hfirst := hg (f x)
  have hmiddle := hf x
  have hlast := hh x
  have htri := dist_triangle4 (g (f x)) (J (f x)) (J (I x)) (h x)
  rw [J.dist_eq] at htri
  have hend := dist_triangle (J (I x)) (K x) (h x)
  rw [dist_comm (K x) (h x)] at hend
  linarith only [htri, hend, hfirst, hmiddle, hlast, hdefect]

end ReifenbergCheegerColding
