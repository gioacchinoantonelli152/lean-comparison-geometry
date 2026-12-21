module

public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Lines in metric spaces (lecture notes, Definition 12.3, metric reading)

Definition 12.3 (p. 64) is stated on a Riemannian manifold: a unit-speed geodesic
`γ : ℝ → M` is a *line* if `d(γ(t), γ(s)) = |t − s|` for all `s, t`. Theorem 16.2 (p. 95) applies
"line" to a metric space `X`, where "unit-speed geodesic" has no meaning. Reading: a line in a metric space is a map `γ : ℝ → X` with
`d(γ(s), γ(t)) = |s − t|` for all `s, t`, i.e. an isometric embedding of `ℝ`.
-/

@[expose] public section

noncomputable section

universe u

namespace RicciGeometry

/-- **Line** (Definition 12.3, p. 64, metric reading): `γ : ℝ → X` with
`d(γ(s), γ(t)) = |s − t|` for all `s, t ∈ ℝ`. -/
def IsLine {X : Type u} [PseudoMetricSpace X] (γ : ℝ → X) : Prop :=
  ∀ s t : ℝ, dist (γ s) (γ t) = |s - t|

/-- A line is an isometric embedding of `ℝ`. -/
theorem IsLine.isometry {X : Type u} [PseudoMetricSpace X] {γ : ℝ → X} (h : IsLine γ) :
    Isometry γ :=
  Isometry.of_dist_eq fun s t ↦ by rw [h s t, Real.dist_eq]

/-- An isometric embedding of `ℝ` is a line. -/
theorem isLine_iff_isometry {X : Type u} [PseudoMetricSpace X] {γ : ℝ → X} :
    IsLine γ ↔ Isometry γ :=
  ⟨IsLine.isometry, fun h s t ↦ by rw [h.dist_eq, Real.dist_eq]⟩

end RicciGeometry
