module

public import RicciGeometry.Reifenberg.LimitChart
public import RicciGeometry.GromovHausdorff.Isometry

/-!
# Bi-Hölder chart at a regular point of a Ricci limit

`reifenberg_regular_point`: if one tangent cone of a Ricci-limit space `X` at `x'` is `𝔼 n`, there
are `ρ > 0`, a bi-Hölder embedding `F : B_ρ^{ℝⁿ}(0) → X` and `B_{ρ/2}(x') ⊆ range F`
(derived, not printed). The homeomorphism statement for a neighbourhood of
`x'` is not formalized here.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal

universe u v' w

namespace RicciGeometry

open IntermediateCurvature ReifenbergCheegerColding

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Main

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]

/-- The case `n ≥ 1` of `reifenberg_regular_point`. -/
theorem reifenberg_regular_point_pos (hn : 1 ≤ n) (hRic : ∀ i, RicciGE n (M i) (-1))
    (p : ∀ i, M i) {X : Type w} [MetricSpace X] [ProperSpace X] {x : X}
    (hconv : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x) (x' : X)
    {Y₀ : Type v'} [MetricSpace Y₀] [ProperSpace Y₀] {y₀ : Y₀} (h₀ : IsTangentCone X x' Y₀ y₀)
    (e₀ : Nonempty (Y₀ ≃ᵢ 𝔼 n)) :
    ∃ (ρ : ℝ) (F : ↥(Metric.ball (0 : 𝔼 n) ρ) → X) (β H K : ℝ),
      0 < ρ ∧ 0 < β ∧ β < 1 ∧ 0 < H ∧ 0 < K ∧ Function.Injective F ∧
      (∀ a b, dist (F a) (F b) ≤ H * dist a b ^ β) ∧
      (∀ a b, dist a b ≤ K * dist (F a) (F b) ^ β) ∧ Metric.ball x' (ρ / 2) ⊆ range F := by
  obtain ⟨e₀⟩ := e₀
  obtain ⟨εp, hεp, hmain⟩ := reifenberg_interior_scaled.{w} n
  obtain ⟨ρ, hρ, hflat⟩ := flat_limit_nbhd_of_euclidean_tangent_cone hn hRic p hconv x' h₀ e₀
    (ε := εp / 2) (by positivity)
  have hXc := hconv.pointedGHCloseConverges
  have hXg : IsGeodesicSpace X :=
    isGeodesicSpace_of_pointedGHCloseConverges (fun i ↦ isGeodesicSpace_pointedComponent (p i)) hXc
  haveI : CompleteSpace X := complete_of_proper
  obtain ⟨F, β, H, K, hβ0, hβ1, hH, hK, hinj, hup, hlow, hrange⟩ := hmain X x' (ρ / 4)
    (by positivity) (fun z hz r hr hrρ ↦ by
      have hzd : dist x' z < ρ / 4 := by rw [dist_comm]; exact Metric.mem_ball.1 hz
      have h := hflat z r hr (by linarith)
      rw [ghEDist_ball_eq_eball]
      refine (ghEDist_le_pghEDist (EBall.center z hr) (EBall.center (0 : 𝔼 n) hr)).trans
        (le_of_lt (lt_of_lt_of_eq h ?_))
      congr 1; ring)
  exact ⟨ρ / 4, F, β, H, K, by positivity, hβ0, hβ1, hH, hK, hinj, hup, hlow, hrange⟩

/-- **Bi-Hölder chart at a point with a Euclidean tangent cone** (derived from Corollary 16.19/16.20
and the scaled Reifenberg theorem; not printed in the notes). Binders as in
`corollary_16_20`. -/
theorem reifenberg_regular_point (hRic : ∀ i, RicciGE n (M i) (-1))
    (p : ∀ i, M i) {X : Type w} [MetricSpace X] [ProperSpace X] {x : X}
    (hconv : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x) (x' : X)
    {Y₀ : Type v'} [MetricSpace Y₀] [ProperSpace Y₀] {y₀ : Y₀} (h₀ : IsTangentCone X x' Y₀ y₀)
    (e₀ : Nonempty (Y₀ ≃ᵢ 𝔼 n)) :
    ∃ (ρ : ℝ) (F : ↥(Metric.ball (0 : 𝔼 n) ρ) → X) (β H K : ℝ),
      0 < ρ ∧ 0 < β ∧ β < 1 ∧ 0 < H ∧ 0 < K ∧ Function.Injective F ∧
      (∀ a b, dist (F a) (F b) ≤ H * dist a b ^ β) ∧
      (∀ a b, dist a b ≤ K * dist (F a) (F b) ^ β) ∧ Metric.ball x' (ρ / 2) ⊆ range F := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hpt : ∀ i (z : PointedComponent 0 (p i)), z = PointedComponent.base 0 (p i) := by
      intro i z
      refine dist_le_zero.1 (le_of_eq ?_)
      rw [dist_pc, pcVal_base, eq_of_edist_ne_top_of_dim_zero
        (edist_pc_ne_top z (PointedComponent.base 0 (p i))), pcVal_base, edist_self,
        ENNReal.toReal_zero]
    have hX := hconv.pointedGHCloseConverges.eq_of_subsingleton hpt
    have hsub : ∀ a b : (𝔼 0), a = b := fun a b ↦ Subsingleton.elim a b
    refine ⟨1, fun _ ↦ x', 1 / 2, 1, 1, one_pos, by norm_num, by norm_num, one_pos, one_pos,
      fun a b _ ↦ Subtype.ext (hsub _ _), fun a b ↦ ?_, fun a b ↦ ?_, fun w _ ↦ ⟨⟨0, by simp⟩, ?_⟩⟩
    · simp; positivity
    · have hab : a = b := Subtype.ext (hsub a.1 b.1)
      subst hab
      simp
    · exact (hX x').trans (hX w).symm
  · exact reifenberg_regular_point_pos hn hRic p hconv x' h₀ e₀

end Main

end RicciGeometry
