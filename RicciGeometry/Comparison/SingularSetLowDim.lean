module

public import RicciGeometry.Cone.TangentCone
public import RicciGeometry.Cone.VolumeConeBlowup
public import RicciGeometry.GromovHausdorff.ConvergenceGluing
public import RicciGeometry.GromovHausdorff.LimitGeodesic
public import RicciGeometry.GromovHausdorff.LimitUnique
public import RicciGeometry.GromovHausdorff.Line
public import RicciGeometry.Splitting.RicciLimitLowDim

/-!
# Low-dimensional supporting lemmas for the singular set, `n = 0`

* `n = 0`: a one-point space has the one-point tangent cone
  (`isTangentCone_zero_of_subsingleton`); a pointed limit of components of `0`-manifolds is a
  point (`subsingleton_of_pointedGHConverges_dim_zero`).

The `n = 1` part is in `SingularSetLowDimLine.lean` and `SingularSetLowDimOne.lean`.
-/

@[expose] public section

noncomputable section

open Set Metric Manifold Bundle Filter
open scoped ENNReal Manifold ContDiff Topology

universe u v w

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### `n = 0` -/

/-- A one-point (subsingleton) proper metric space has the one-point tangent cone `(𝔼 0, 0)` at
each of its points. -/
theorem isTangentCone_zero_of_subsingleton {X : Type w} [MetricSpace X] [ProperSpace X]
    [Subsingleton X] (x : X) : IsTangentCone X x (𝔼 0) 0 := by
  refine ⟨fun j ↦ 1 / ((j : ℝ) + 1), fun j ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat,
    id, strictMono_id, ?_⟩
  have hs : ∀ (j : ℕ) (a b : Rescaled (1 / ((j : ℝ) + 1)) X), a = b := fun j a b ↦ by
    rw [← toRescaled_ofRescaled a, ← toRescaled_ofRescaled b,
      Subsingleton.elim (ofRescaled a) (ofRescaled b)]
  refine pointedGHConverges_of_pointedConverges ?_
  refine ⟨fun j ↦ (j : ℝ), fun _ ↦ 0, fun _ _ ↦ 0, tendsto_natCast_atTop_atTop,
    tendsto_const_nhds, Eventually.of_forall fun j ↦ ⟨fun a _ ↦ ?_, rfl, fun a _ b _ ↦ ?_, ?_⟩⟩
  · exact mem_closedBall_self (Nat.cast_nonneg j)
  · rw [hs j a b]; simp
  · intro y _
    refine ⟨toRescaled _ x, ?_, ?_⟩
    · exact mem_closedBall_self (Nat.cast_nonneg j)
    · rw [Subsingleton.elim y 0]; simp

section Zero

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]

/-- **`n = 0`**: a pointed limit (Definition 9.6) of complete `0`-manifolds is a one-point space. -/
theorem subsingleton_of_pointedGHConverges_dim_zero (hn : n = 0) (p : ∀ i, M i) {X : Type v}
    [MetricSpace X] [ProperSpace X] {x : X}
    (hconv : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x) : Subsingleton X := by
  subst hn
  have hpt : ∀ i (z : PointedComponent 0 (p i)), z = PointedComponent.base 0 (p i) := by
    intro i z
    refine dist_le_zero.1 (le_of_eq ?_)
    rw [dist_pc, pcVal_base, eq_of_edist_ne_top_of_dim_zero
      (edist_pc_ne_top z (PointedComponent.base 0 (p i))), pcVal_base, edist_self,
      ENNReal.toReal_zero]
  have hX := hconv.pointedGHCloseConverges.eq_of_subsingleton hpt
  exact ⟨fun a b ↦ (hX a).trans (hX b).symm⟩

end Zero

end RicciGeometry
