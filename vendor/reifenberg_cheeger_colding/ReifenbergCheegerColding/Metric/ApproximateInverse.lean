module

public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith

public section
namespace ReifenbergCheegerColding

/-- Choosing preimages of a dense approximation gives a compatible reverse map.
The error bounds require no continuity, injectivity, compactness or nonemptiness. -/
theorem exists_approximate_inverse
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) (δ : ℝ)
    (hdist : ∀ x x', |dist (f x) (f x') - dist x x'| ≤ δ)
    (hdense : ∀ y, ∃ x, dist (f x) y ≤ δ) :
    ∃ g : Y → X,
      (∀ y, dist (f (g y)) y ≤ δ) ∧
      (∀ x, dist (g (f x)) x ≤ 2 * δ) ∧
      (∀ y y', |dist (g y) (g y') - dist y y'| ≤ 3 * δ) := by
  classical
  choose g hg using hdense
  refine ⟨g, hg, ?_, ?_⟩
  · intro x
    have hd := (abs_le.mp (hdist (g (f x)) x)).1
    linarith only [hd, hg (f x)]
  · intro y y'
    have hd := abs_le.mp (hdist (g y) (g y'))
    have he := dist_dist_dist_le (f (g y)) (f (g y')) y y'
    rw [Real.dist_eq] at he
    have he' := abs_le.mp he
    rw [abs_le]
    constructor <;> linarith only [hd.1, hd.2, he'.1, he'.2, hg y, hg y']

end ReifenbergCheegerColding
