module

public import RicciGeometry.GromovHausdorff.GHScale
public import RicciGeometry.Cone.Rescale
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# `ghEDist` of balls of a rescaled space

* `completeSpace_rescaled` — `Rescaled r X` is complete when `X` is (properness is already an
  instance, see `Cone/Rescale.lean`).
* `ghEDist_ball_rescaled` — for `ρ > 0`, the open ball of radius `r` about `z` in
  `(Z, ρ⁻¹ d)` and the Euclidean ball `B_r(0)` have `ghEDist` equal to `ρ⁻¹` times the `ghEDist`
  of the ball `B_{ρ r}(z)` of `Z` and the Euclidean ball `B_{ρ r}(0)`.
-/

@[expose] public section

open Set Metric
open ReifenbergCheegerColding
open scoped ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

/-- `(X, r⁻¹ d)` is complete when `X` is (same uniformity). -/
instance completeSpace_rescaled {X : Type u} [MetricSpace X] [CompleteSpace X] (r : ℝ) :
    CompleteSpace (Rescaled r X) :=
  inferInstanceAs (CompleteSpace X)

/-- **Scaling of `ghEDist` of balls.** For `ρ > 0`: the ball `B_r(z)` of `(Z, ρ⁻¹ d)` against the
Euclidean ball `B_r(0)` has `ghEDist` equal to `ρ⁻¹` times that of the ball `B_{ρ r}(ofRescaled z)`
of `Z` against `B_{ρ r}(0)`. -/
theorem ghEDist_ball_rescaled {Z : Type u} [MetricSpace Z] {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (z : Rescaled ρ Z) (r : ℝ) :
    ghEDist ↥(Metric.ball z r) ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) =
      ENNReal.ofReal ρ⁻¹ * ghEDist ↥(Metric.ball (ofRescaled z) (ρ * r))
        ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (ρ * r)) := by
  have hρ' : ρ⁻¹ ≠ 0 := (inv_pos.2 hρ).ne'
  refine ghEDist_eq_of_scale (inv_pos.2 hρ)
    (fun a ↦ (⟨ofRescaled a.1, ?_⟩ : ↥(Metric.ball (ofRescaled z) (ρ * r))))
    ?_ ?_ (fun a ↦ (⟨ρ • a.1, ?_⟩ : ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (ρ * r)))) ?_ ?_
  · have h := a.2
    rw [Metric.mem_ball, dist_rescaled hρ, inv_mul_lt_iff₀ hρ] at h
    rwa [Metric.mem_ball]
  · intro b
    have h : dist b.1 (ofRescaled z) < ρ * r := Metric.mem_ball.1 b.2
    refine ⟨⟨toRescaled ρ b.1, ?_⟩, rfl⟩
    rw [Metric.mem_ball, dist_rescaled hρ, inv_mul_lt_iff₀ hρ]
    exact h
  · intro a b
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_rescaled hρ]
  · have h := a.2
    rw [mem_ball_zero_iff] at h ⊢
    rw [norm_smul, Real.norm_of_nonneg hρ.le]
    exact mul_lt_mul_of_pos_left h hρ
  · intro b
    have h : ‖b.1‖ < ρ * r := mem_ball_zero_iff.1 b.2
    refine ⟨⟨ρ⁻¹ • b.1, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le,
        inv_mul_lt_iff₀ hρ]
      exact h
    · exact Subtype.ext (by simp [smul_smul, hρ.ne'])
  · intro a b
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_smul₀, Real.norm_of_nonneg hρ.le, ← mul_assoc,
      inv_mul_cancel₀ hρ.ne', one_mul]

end RicciGeometry
