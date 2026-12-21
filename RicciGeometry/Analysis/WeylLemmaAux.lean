module

public import RicciGeometry.Analysis.WeakLipschitzTest
public import IntermediateCurvature.PDE.ChartTransfer3
public import IntermediateCurvature.PDE.Regularity

/-!
# Weyl's lemma, Euclidean part

Lecture notes, proof of Theorem 12.5 (Weyl's lemma for `b₊`).
For a globally Lipschitz `H : ℝⁿ → ℝ`, the a.e. gradient `∇H` (`gradient H`) is the weak gradient
of `H` (`hasWeakGradOn_gradient`, Mathlib's integration by parts for Lipschitz functions), and
`H`, `∇H` are `L²_loc`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Euclid

variable {n : ℕ}

/-- A function Lipschitz on a set extends to a globally Lipschitz function. -/
theorem exists_lipschitzWith_ext {B : Set (𝔼 n)} {f : (𝔼 n) → ℝ} {L : ℝ≥0}
    (hf : LipschitzOnWith L f B) : ∃ H : (𝔼 n) → ℝ, (∃ L' : ℝ≥0, LipschitzWith L' H) ∧ EqOn f H B := by
  obtain ⟨H, hH, hHeq⟩ := hf.extend_real
  exact ⟨H, ⟨_, hH⟩, hHeq⟩

theorem norm_gradient_le_of_lipschitzWith {H : (𝔼 n) → ℝ} {L : ℝ≥0} (hH : LipschitzWith L H)
    (x : 𝔼 n) : ‖gradient H x‖ ≤ L := by
  have h := norm_fderiv_le_of_lipschitz ℝ hH (x₀ := x)
  simpa [gradient] using h

theorem locallyIntegrable_inner_gradient {H : (𝔼 n) → ℝ} {L : ℝ≥0} (hH : LipschitzWith L H)
    (v : 𝔼 n) : LocallyIntegrable (fun x ↦ ⟪gradient H x, v⟫) volume := by
  have hm : Measurable fun x ↦ ⟪gradient H x, v⟫ := by
    simp_rw [inner_gradient_apply']
    exact measurable_fderiv_apply_const ℝ H v
  refine (memLp_top_of_bound hm.aestronglyMeasurable (L * ‖v‖) (Eventually.of_forall fun x ↦ ?_)).locallyIntegrable le_top
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_gradient_le_of_lipschitzWith hH x) (norm_nonneg _))

/-- The a.e. gradient of a Lipschitz function is its weak gradient. -/
theorem hasWeakGradOn_gradient {H : (𝔼 n) → ℝ} {L : ℝ≥0} (hH : LipschitzWith L H) (Ω : Set (𝔼 n)) :
    HasWeakGradOn Ω H (gradient H) := by
  intro v
  refine ⟨hH.continuous.locallyIntegrable.locallyIntegrableOn Ω,
    (locallyIntegrable_inner_gradient hH v).locallyIntegrableOn Ω, fun ψ hψ ↦ ?_⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ≥0, LipschitzWith D ψ :=
    ContDiff.lipschitzWith_of_hasCompactSupport hψ.2.1 hψ.1 (by simp)
  have hI := LipschitzWith.integral_lineDeriv_mul_eq (μ := volume) hH hD hψ.2.1 v
  have e1 : ∫ x, lineDeriv ℝ H x v * ψ x = ∫ x, ⟪gradient H x, v⟫ * ψ x := by
    refine integral_congr_ae ?_
    filter_upwards [hH.ae_differentiableAt (μ := volume)] with x hx
    rw [hx.lineDeriv_eq_fderiv, inner_gradient_apply']
  have e2 : ∫ x, lineDeriv ℝ ψ x (-v) * H x = -∫ x, H x * fderiv ℝ ψ x v := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hd : DifferentiableAt ℝ ψ x := (hψ.1.differentiable (by simp)).differentiableAt
    simp only [hd.lineDeriv_eq_fderiv, map_neg]
    ring
  rw [← e1, hI, e2, neg_neg]

theorem memLpLoc_two_of_lipschitzWith {H : (𝔼 n) → ℝ} {L : ℝ≥0} (hH : LipschitzWith L H)
    (Ω : Set (𝔼 n)) : MemLpLoc Ω 2 H := fun _ _ hK ↦
  memLp_two_of_continuousOn hK hH.continuous.continuousOn

theorem memLpLoc_two_gradient {H : (𝔼 n) → ℝ} {L : ℝ≥0} (hH : LipschitzWith L H)
    (Ω : Set (𝔼 n)) : MemLpLoc Ω 2 (gradient H) := fun K _ hK ↦ by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  refine MemLp.of_bound ?_ L (Eventually.of_forall fun x ↦ norm_gradient_le_of_lipschitzWith hH x)
  exact ((InnerProductSpace.toDual ℝ (𝔼 n)).symm.continuous.measurable.comp
    (measurable_fderiv ℝ H)).aestronglyMeasurable

end Euclid

end RicciGeometry
