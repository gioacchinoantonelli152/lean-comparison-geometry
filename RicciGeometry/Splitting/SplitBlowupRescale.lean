module

public import RicciGeometry.Cone.Rescale
public import IntermediateCurvature.Paper.Split

/-!
# Rescaling helpers for the blow-up splitting

* `isSplit_rescaled` — `(k, ε)`-splitting at radius `s` in `X` is `(k, ε)`-splitting at radius `1`
  in `(X, s⁻¹ d)`; the mirror of `IntermediateCurvature.isSplitBall_of_rescale`.
* `PointedGHCloseConverges.rescale_one` — drop the factor `1 *` in the scales of a weakly
  convergent sequence of rescaled spaces with target `(Y, 1⁻¹ d)`.
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped Topology

universe u v

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- `(k, ε)`-splitting at radius `s` is `(k, ε)`-splitting at radius `1` in `(X, s⁻¹ d)`. -/
theorem isSplit_rescaled {X : Type u} [MetricSpace X] {k : ℕ} {ε s : ℝ} (hs : 0 < s) {x : X}
    (h : IsSplit k ε s x) : IsSplit k ε 1 (toRescaled s x) := by
  have : Fact (0 < s⁻¹) := ⟨inv_pos.2 hs⟩
  obtain ⟨Z, _, hZp, hZl, z, f, hf⟩ := h
  refine ⟨ScaledMetric s⁻¹ Z, inferInstance, inferInstance,
    ScaledMetric.isLengthSpace_scaled hZl, ScaledMetric.toScaled s⁻¹ z,
    fun p ↦ prodScale s⁻¹ (f (ofRescaled p)), ?_⟩
  have := hf.scale (c := s⁻¹) (inv_pos.2 hs) (φ := ofRescaled (r := s))
    ofRescaled_surjective (fun a b ↦ dist_rescaled hs a b) (ψ := prodScale s⁻¹)
    prodScale_surjective dist_prodScale (a := toRescaled s x)
  rw [prodScale_toLp, smul_zero, show s⁻¹ * (ε⁻¹ * s) = ε⁻¹ * 1 by field_simp,
    show s⁻¹ * (ε * s) = ε * 1 by field_simp] at this
  exact this

/-- Drop the factor `1 *` in the scales of a weakly convergent sequence of rescaled spaces. -/
theorem PointedGHCloseConverges.rescale_one {A : ℕ → Type u} [∀ i, MetricSpace (A i)]
    {Y : Type v} [MetricSpace Y] {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) {a : ∀ i, A i} {y : Y}
    (h : PointedGHCloseConverges (X := fun j ↦ Rescaled (1 * r j) (A j))
      (fun j ↦ toRescaled (1 * r j) (a j)) (toRescaled 1 y)) :
    PointedGHCloseConverges (X := fun j ↦ Rescaled (r j) (A j))
      (fun j ↦ toRescaled (r j) (a j)) y := by
  refine h.of_scale (c := 1) one_pos (fun j z ↦ toRescaled (1 * r j) (ofRescaled z))
    (fun _ z ↦ ⟨toRescaled _ (ofRescaled z), rfl⟩) (fun j z z' ↦ ?_) (ofRescaled (r := 1))
    ofRescaled_surjective (fun z z' ↦ ?_) _ (fun _ ↦ rfl)
  · rw [dist_rescaled (hr j), dist_toRescaled (mul_pos one_pos (hr j)), one_mul, one_mul]
  · rw [dist_rescaled one_pos, inv_one, one_mul, one_mul]

end RicciGeometry
