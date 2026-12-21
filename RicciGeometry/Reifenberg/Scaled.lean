module

public import RicciGeometry.Reifenberg.Interior
public import RicciGeometry.GromovHausdorff.GHScaleRescaled

/-!
# Scaled metric Reifenberg theorem (derived from the unit-scale pinned theorem)

The pinned unit-scale
theorem `reifenberg_interior` (Gigli–Violo Theorem 1.2) transported to an arbitrary scale `ρ > 0`
by rescaling `Z` to `(Z, ρ⁻¹ d)` and precomposing with the dilation `x ↦ ρ⁻¹ x` of the Euclidean
balls. The relative flatness constant `ε` and the Hölder exponent `β` are unchanged;
the Hölder constants are `H ρ^{1-β}`, `K ρ^{1-β}` (existential, as in the pinned theorem).
-/

@[expose] public section

open Set Metric
open ReifenbergCheegerColding
open scoped ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

theorem scaled_hoelder_aux {ρ β t : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t) :
    ρ * (ρ⁻¹ * t) ^ β = ρ ^ (1 - β) * t ^ β := by
  rw [Real.mul_rpow (inv_nonneg.2 hρ.le) ht, Real.inv_rpow hρ.le, Real.rpow_sub hρ,
    Real.rpow_one]
  field_simp

/-- **Scaled metric Reifenberg theorem** (derived from `reifenberg_interior`). For every `n` there
is `ε > 0` such that for every complete metric space `Z`, `z₀ : Z` and `ρ > 0`: if
`ghEDist(B_r(z), B_r^{ℝⁿ}(0)) ≤ ε r` for all `z ∈ B_ρ(z₀)` and `0 < r < ρ`, then there are a
bi-Hölder embedding `F : B_ρ^{ℝⁿ}(0) → Z` (exponent `β ∈ (0,1)`) with `B_{ρ/2}(z₀) ⊆ range F`. -/
theorem reifenberg_interior_scaled (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (Z : Type u) [MetricSpace Z] [CompleteSpace Z] (z₀ : Z) (ρ : ℝ), 0 < ρ →
        (∀ z : Z, z ∈ Metric.ball z₀ ρ → ∀ r : ℝ, 0 < r → r < ρ →
          ghEDist ↥(Metric.ball z r) ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ≤
            ENNReal.ofReal (ε * r)) →
        ∃ (F : ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ) → Z) (β H K : ℝ),
          0 < β ∧ β < 1 ∧ 0 < H ∧ 0 < K ∧ Function.Injective F ∧
          (∀ x y, dist (F x) (F y) ≤ H * dist x y ^ β) ∧
          (∀ x y, dist x y ≤ K * dist (F x) (F y) ^ β) ∧
          Metric.ball z₀ (ρ / 2) ⊆ range F := by
  obtain ⟨ε, hε, hmain⟩ := reifenberg_interior.{u} n
  refine ⟨ε, hε, fun Z _ _ z₀ ρ hρ hflat ↦ ?_⟩
  have hflat' : ∀ z : Rescaled ρ Z, z ∈ Metric.ball (toRescaled ρ z₀) 1 → ∀ r : ℝ, 0 < r → r < 1 →
      ghEDist ↥(Metric.ball z r) ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ≤
        ENNReal.ofReal (ε * r) := by
    intro z hz r hr hr1
    have hz' : ofRescaled z ∈ Metric.ball z₀ ρ := by
      have h := Metric.mem_ball.1 hz
      rw [dist_rescaled hρ, inv_mul_lt_iff₀ hρ, mul_one] at h
      exact Metric.mem_ball.2 h
    rw [ghEDist_ball_rescaled hρ z r]
    refine (mul_le_mul_right (hflat _ hz' (ρ * r) (by positivity)
      (by nlinarith)) _).trans ?_
    rw [← ENNReal.ofReal_mul (inv_pos.2 hρ).le]
    refine le_of_eq (congrArg _ ?_)
    field_simp
  obtain ⟨F', β, H', K', hβ0, hβ1, hH', hK', hinj, hup, hlow, hrange⟩ :=
    hmain (Rescaled ρ Z) (toRescaled ρ z₀) hflat'
  have hdil : ∀ x : ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ),
      ρ⁻¹ • x.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    intro x
    have h := mem_ball_zero_iff.1 x.2
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_lt_iff₀ hρ]
    simpa using h
  let D : ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ) →
      ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := fun x ↦ ⟨ρ⁻¹ • x.1, hdil x⟩
  have hD : ∀ x y, dist (D x) (D y) = ρ⁻¹ * dist x y := by
    intro x y
    rw [Subtype.dist_eq, Subtype.dist_eq]
    show dist (ρ⁻¹ • x.1) (ρ⁻¹ • y.1) = _
    rw [dist_smul₀, norm_inv, Real.norm_of_nonneg hρ.le]
  have hDinj : Function.Injective D := fun x y h ↦ by
    have := hD x y
    rw [h, dist_self] at this
    exact Subtype.ext (dist_eq_zero.1 (by
      have h0 : ρ⁻¹ * dist x y = 0 := this.symm
      have := (mul_eq_zero.1 h0).resolve_left (inv_pos.2 hρ).ne'
      exact this))
  have hdist : ∀ a b : Rescaled ρ Z, dist (ofRescaled a) (ofRescaled b) = ρ * dist a b := by
    intro a b
    rw [dist_rescaled hρ, ← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]
  refine ⟨fun x ↦ ofRescaled (F' (D x)), β, ρ ^ (1 - β) * H', ρ ^ (1 - β) * K',
    hβ0, hβ1, by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · intro x y h
    exact hDinj (hinj h)
  · intro x y
    show dist (ofRescaled (F' (D x))) (ofRescaled (F' (D y))) ≤ _
    rw [hdist]
    refine (mul_le_mul_of_nonneg_left (hup (D x) (D y)) hρ.le).trans (le_of_eq ?_)
    rw [hD, ← mul_assoc, mul_comm ρ, mul_assoc, scaled_hoelder_aux hρ dist_nonneg]
    ring
  · intro x y
    have h := hlow (D x) (D y)
    rw [hD] at h
    have h2 := mul_le_mul_of_nonneg_left h hρ.le
    rw [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul] at h2
    refine h2.trans (le_of_eq ?_)
    show _ = _ * dist (ofRescaled (F' (D x))) (ofRescaled (F' (D y))) ^ β
    have e : dist (F' (D x)) (F' (D y)) =
        ρ⁻¹ * dist (ofRescaled (F' (D x))) (ofRescaled (F' (D y))) := dist_rescaled hρ _ _
    rw [e, ← mul_assoc, mul_comm ρ, mul_assoc, scaled_hoelder_aux hρ dist_nonneg]
    ring
  · intro w hw
    have hw' : toRescaled ρ w ∈ Metric.ball (toRescaled ρ z₀) (1 / 2) := by
      rw [Metric.mem_ball, dist_toRescaled hρ, inv_mul_lt_iff₀ hρ]
      have := Metric.mem_ball.1 hw
      linarith
    obtain ⟨x', hx'⟩ := hrange hw'
    have hx'm : ρ • x'.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ := by
      have h := mem_ball_zero_iff.1 x'.2
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ.le]
      nlinarith
    refine ⟨⟨ρ • x'.1, hx'm⟩, ?_⟩
    have : D ⟨ρ • x'.1, hx'm⟩ = x' := Subtype.ext (by
      show ρ⁻¹ • ρ • x'.1 = x'.1
      rw [smul_smul, inv_mul_cancel₀ hρ.ne', one_smul])
    show ofRescaled (F' (D ⟨ρ • x'.1, hx'm⟩)) = w
    rw [this, hx']
    rfl

end RicciGeometry
