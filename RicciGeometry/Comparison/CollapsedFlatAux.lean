module

public import RicciGeometry.Comparison.StratificationDefs
public import RicciGeometry.GromovHausdorff.FlatLimit
public import RicciGeometry.GromovHausdorff.SegmentLp
public import RicciGeometry.GromovHausdorff.LimitProduct

/-!
# Flat slabs at varying scales (auxiliary)

* `exists_isometry_of_slabs`: if `(C, s_j⁻¹ d, y) → (C', o')` and, for every large `j`, a map
  `F j : ℝᵏ × ℝ → C` is isometric on the ball of radius `R j` with `R j / s j → ∞` and
  `s_j⁻¹ d(F j 0, y) → 0`, then `ℝ^{k+1}` embeds isometrically in `C'` through `o'`.
  This is `exists_isometry_of_flat_blowup` with slabs that vary with the scale.
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped ENNReal NNReal Topology

universe w

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **E1 for slabs varying with the scale.** -/
theorem exists_isometry_of_slabs {C : Type w} [MetricSpace C] {k : ℕ} {y : C}
    {C' : Type w} [MetricSpace C'] [ProperSpace C'] {o' : C'} [ProperSpace C] {s : ℕ → ℝ}
    (hs : ∀ i, 0 < s i)
    (hconv : PointedGHConverges (fun i ↦ toRescaled (s i) y) o')
    (F : ℕ → WithLp 2 ((𝔼 k) × ℝ) → C) (R : ℕ → ℝ)
    (hF : ∀ᶠ i in atTop, ∀ p q, dist p 0 ≤ R i → dist q 0 ≤ R i → dist (F i p) (F i q) = dist p q)
    (hR : Tendsto (fun i ↦ R i / s i) atTop atTop)
    (h0 : Tendsto (fun i ↦ (s i)⁻¹ * dist (F i 0) y) atTop (𝓝 0)) :
    ∃ g : (𝔼 (k + 1)) → C', Isometry g ∧ g 0 = o' := by
  let Φ : (𝔼 (k + 1)) ≃ᵢ WithLp 2 ((𝔼 k) × ℝ) := (euclideanAddIsometryEquiv k 1).trans
    (IsometryEquiv.withLpProdCongr 2 (IsometryEquiv.refl _) isometryEquivEuclideanOne)
  let ι : ∀ i, (𝔼 (k + 1)) → Rescaled (s i) C := fun i z ↦
    toRescaled (s i) (F i (Φ (s i • z) - Φ 0))
  have hnorm : ∀ i (z : 𝔼 (k + 1)), dist (Φ (s i • z) - Φ 0) 0 = s i * ‖z‖ := fun i z ↦ by
    rw [dist_zero_right, ← dist_eq_norm, Φ.dist_eq, dist_eq_norm, sub_zero, norm_smul,
      Real.norm_of_nonneg (hs i).le]
  have hle : ∀ i (z : 𝔼 (k + 1)), z ∈ closedBall (0 : 𝔼 (k + 1)) (R i / s i) →
      dist (Φ (s i • z) - Φ 0) 0 ≤ R i := by
    intro i z hz
    rw [hnorm]
    have := mem_closedBall_zero_iff.1 hz
    calc s i * ‖z‖ ≤ s i * (R i / s i) := mul_le_mul_of_nonneg_left this (hs i).le
      _ = R i := by have hsi := (hs i).ne'; field_simp
  have hι : ∀ᶠ i in atTop, DistortionLE (ι i) (closedBall 0 (R i / s i)) 0 := by
    filter_upwards [hF] with i hFi
    intro z hz z' hz'
    have : dist (ι i z) (ι i z') = dist z z' := by
      simp only [ι]
      rw [dist_toRescaled (hs i), hFi _ _ (hle i z hz) (hle i z' hz'), dist_sub_right, Φ.dist_eq,
        dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (hs i).le,
        ← mul_assoc, inv_mul_cancel₀ (hs i).ne', one_mul]
    rw [this, sub_self, abs_zero]
  obtain ⟨g, hg0, hg⟩ := exists_isometry_of_pointedGHCloseConverges hconv.pointedGHCloseConverges
    (R := fun i ↦ R i / s i) (η := fun _ ↦ 0) ι (hR.eventually_ge_atTop 0) hι
    tendsto_const_nhds hR (h0.congr fun i ↦ by
      simp only [ι, smul_zero, sub_self, dist_toRescaled (hs i)])
  exact ⟨g, hg, hg0⟩

end RicciGeometry
