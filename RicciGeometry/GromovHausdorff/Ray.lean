module

public import RicciGeometry.GromovHausdorff.Line
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Rays in metric spaces (lecture notes, Definition 12.3, metric reading)

Definition 12.3 (p. 64) is stated on a Riemannian manifold: a unit-speed geodesic
`γ : [0, ∞) → M` is a *ray* if `d(γ(t), γ(0)) = t` for every `t ≥ 0`; "together with the
unit-speed condition, this implies `d(γ(t), γ(s)) = |t − s|` for all `s, t ≥ 0`". As for lines
(`RicciGeometry.IsLine`), the metric reading drops "unit-speed
geodesic", which has no meaning in a metric space, and keeps the distance identity that the notes
derive from it: a ray in a metric space is a map `γ : [0, ∞) → X` with
`d(γ(s), γ(t)) = |s − t|` for all `s, t ≥ 0`, i.e. an isometric embedding of `[0, ∞)`.
The half-line `[0, ∞)` is `ℝ≥0` (`NNReal`), whose distance is `|s − t|` (`NNReal.dist_eq`).

On a Riemannian manifold the identity `d(γ(t), γ(0)) = t` alone (the printed defining condition)
is weaker than the metric reading for an arbitrary curve; for a unit-speed curve the two agree
(the notes' remark).

* `IsRay` — the definition; `isRay_iff_isometry`.
* `IsRay.dist_zero` — the printed defining condition `d(γ(t), γ(0)) = t`.
* `IsLine.isRay` — a line restricted to `[0, ∞)` is a ray.
-/

@[expose] public section

noncomputable section

open scoped NNReal

universe u

namespace RicciGeometry

/-- **Ray** (Definition 12.3, p. 64, metric reading): `γ : [0, ∞) → X` (with
`[0, ∞) = ℝ≥0`) such that `d(γ(s), γ(t)) = |s − t|` for all `s, t ≥ 0`. -/
def IsRay {X : Type u} [PseudoMetricSpace X] (γ : ℝ≥0 → X) : Prop :=
  ∀ s t : ℝ≥0, dist (γ s) (γ t) = |(s : ℝ) - t|

/-- A ray is an isometric embedding of `[0, ∞)`. -/
theorem IsRay.isometry {X : Type u} [PseudoMetricSpace X] {γ : ℝ≥0 → X} (h : IsRay γ) :
    Isometry γ :=
  Isometry.of_dist_eq fun s t ↦ by rw [h s t, NNReal.dist_eq]

/-- A ray is exactly an isometric embedding of `[0, ∞)`. -/
theorem isRay_iff_isometry {X : Type u} [PseudoMetricSpace X] {γ : ℝ≥0 → X} :
    IsRay γ ↔ Isometry γ :=
  ⟨IsRay.isometry, fun h s t ↦ by rw [h.dist_eq, NNReal.dist_eq]⟩

/-- The printed defining condition of Definition 12.3: `d(γ(t), γ(0)) = t` for every `t ≥ 0`. -/
theorem IsRay.dist_zero {X : Type u} [PseudoMetricSpace X] {γ : ℝ≥0 → X} (h : IsRay γ)
    (t : ℝ≥0) : dist (γ t) (γ 0) = t := by
  rw [h t 0, NNReal.coe_zero, sub_zero, NNReal.abs_eq]

/-- A line restricted to `[0, ∞)` is a ray. -/
theorem IsLine.isRay {X : Type u} [PseudoMetricSpace X] {γ : ℝ → X} (h : IsLine γ) :
    IsRay fun t : ℝ≥0 ↦ γ t :=
  fun s t ↦ h s t

end RicciGeometry
