module

public import RicciGeometry.GromovHausdorff.Convergence
public import Mathlib.Topology.MetricSpace.Kuratowski

/-!
# Definition 9.6 does not depend on the universe of the realization

`PointedGHConverges` quantifies the realization `Z` over `Type (max u v)`. The notes
quantify over all complete separable metric spaces. Every complete separable metric space embeds
isometrically in `ℓ^∞(ℕ)` (Kuratowski), onto a subset whose closure is complete and separable, and
this closure can be lifted to any universe. Hence the choice of universe does not matter:
`pointedGHConverges_iff_univ`.
-/

@[expose] public section

open Set Metric Filter
open scoped Topology

noncomputable section

universe u v w₁ w₂

namespace RicciGeometry

/-- An isometry maps a set inside a closed `ε`-thickening into the closed `ε`-thickening of the
image. -/
theorem image_subset_cthickening_of_isometry {Z Z' : Type*} [PseudoMetricSpace Z]
    [PseudoMetricSpace Z'] {e : Z → Z'} (he : Isometry e) {A B : Set Z} {ε : ℝ}
    (h : A ⊆ cthickening ε B) : e '' A ⊆ cthickening ε (e '' B) := by
  rintro _ ⟨a, ha, rfl⟩
  rw [mem_cthickening_iff, Metric.infEDist_image he]
  exact mem_cthickening_iff.1 (h ha)

/-- Transfer of a realization of Definition 9.6 from universe `w₁` to universe `w₂`. -/
theorem exists_realization_transfer {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {x : ∀ i, X i}
    {Y : Type v} [MetricSpace Y] {y : Y}
    (h : ∃ (Z : Type w₁) (_ : MetricSpace Z), CompleteSpace Z ∧
      TopologicalSpace.SeparableSpace Z ∧
      ∃ (Ψi : ∀ i, X i → Z) (Ψ : Y → Z), (∀ i, Isometry (Ψi i)) ∧ Isometry Ψ ∧
        ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
          dist (Ψi i (x i)) (Ψ y) ≤ ε ∧
          Ψi i '' closedBall (x i) R ⊆ cthickening ε (Ψ '' closedBall y (R + ε)) ∧
          Ψ '' closedBall y R ⊆ cthickening ε (Ψi i '' closedBall (x i) (R + ε))) :
    ∃ (Z : Type w₂) (_ : MetricSpace Z), CompleteSpace Z ∧ TopologicalSpace.SeparableSpace Z ∧
      ∃ (Ψi : ∀ i, X i → Z) (Ψ : Y → Z), (∀ i, Isometry (Ψi i)) ∧ Isometry Ψ ∧
        ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
          dist (Ψi i (x i)) (Ψ y) ≤ ε ∧
          Ψi i '' closedBall (x i) R ⊆ cthickening ε (Ψ '' closedBall y (R + ε)) ∧
          Ψ '' closedBall y R ⊆ cthickening ε (Ψi i '' closedBall (x i) (R + ε)) := by
  obtain ⟨Z, _, -, hZs, Ψi, Ψ, hΨi, hΨ, hconv⟩ := h
  obtain ⟨κ, hκ⟩ := KuratowskiEmbedding.exists_isometric_embedding Z
  set S := closure (range κ) with hS
  have : CompleteSpace S := isClosed_closure.completeSpace_coe
  have : TopologicalSpace.SeparableSpace S :=
    (TopologicalSpace.isSeparable_range hκ.continuous).closure.separableSpace
  have : TopologicalSpace.SeparableSpace (ULift.{w₂} S) := by
    rw [← TopologicalSpace.isSeparable_univ_iff, ← Set.range_eq_univ.2 ULift.up_surjective]
    exact TopologicalSpace.isSeparable_range continuous_uliftUp
  let e : Z → ULift.{w₂} S := fun z ↦ ULift.up ⟨κ z, subset_closure (mem_range_self z)⟩
  have he : Isometry e := Isometry.of_dist_eq fun a b ↦ hκ.dist_eq a b
  refine ⟨ULift.{w₂} S, inferInstance, inferInstance, inferInstance, fun i ↦ e ∘ Ψi i, e ∘ Ψ,
    fun i ↦ he.comp (hΨi i), he.comp hΨ, fun ε hε R hR ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := hconv ε hε R hR
  refine ⟨i₀, fun i hi ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hi₀ i hi
  refine ⟨by simpa [he.dist_eq] using h1, ?_, ?_⟩
  · rw [image_comp, image_comp]
    exact image_subset_cthickening_of_isometry he h2
  · rw [image_comp, image_comp]
    exact image_subset_cthickening_of_isometry he h3

/-- **Universe independence of Definition 9.6**: `PointedGHConverges x y` holds iff a
realization exists in an arbitrary universe `w`. -/
theorem pointedGHConverges_iff_univ {X : ℕ → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, ProperSpace (X i)] {x : ∀ i, X i} {Y : Type v} [MetricSpace Y] [ProperSpace Y]
    {y : Y} :
    PointedGHConverges x y ↔
      ∃ (Z : Type w₁) (_ : MetricSpace Z), CompleteSpace Z ∧
        TopologicalSpace.SeparableSpace Z ∧
        ∃ (Ψi : ∀ i, X i → Z) (Ψ : Y → Z), (∀ i, Isometry (Ψi i)) ∧ Isometry Ψ ∧
          ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
            dist (Ψi i (x i)) (Ψ y) ≤ ε ∧
            Ψi i '' closedBall (x i) R ⊆ cthickening ε (Ψ '' closedBall y (R + ε)) ∧
            Ψ '' closedBall y R ⊆ cthickening ε (Ψi i '' closedBall (x i) (R + ε)) :=
  ⟨exists_realization_transfer, exists_realization_transfer⟩

end RicciGeometry
