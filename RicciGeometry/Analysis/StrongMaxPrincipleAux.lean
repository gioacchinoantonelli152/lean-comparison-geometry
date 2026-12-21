module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Interior ball (Theorem 12.13, step 1)

Euclidean geometry for the strong maximum principle: if `Z` is compact and `y₁ ∉ Z`, a nearest
point `z'` of `Z` to `y₁` gives a ball `B(y, R)`, `y` the midpoint of `[y₁, z']`, `R = |z' - y₁|/2`,
whose closure meets `Z` only in `z'` (parallelogram law).
-/

@[expose] public section

open Metric Set

namespace RicciGeometry

/-- **Interior ball.** For `Z` compact nonempty and `y₁ ∉ Z` there are `y`, `R > 0`, `z' ∈ Z`
with `|z' - y| = R`, `closedBall y R ∩ Z = {z'}` and `closedBall y R ⊆ closedBall y₁ |ζ - y₁|`
for every `ζ ∈ Z`. -/
theorem exists_interior_ball {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Z : Set E} (hZ : IsCompact Z) (hne : Z.Nonempty) {y₁ : E} (hy₁ : y₁ ∉ Z) :
    ∃ y : E, ∃ R : ℝ, ∃ z' : E, 0 < R ∧ z' ∈ Z ∧ ‖z' - y‖ = R ∧
      (∀ ξ ∈ closedBall y R, ξ ∈ Z → ξ = z') ∧
      ∀ ζ ∈ Z, closedBall y R ⊆ closedBall y₁ ‖ζ - y₁‖ := by
  obtain ⟨z', hz'Z, hd⟩ := hZ.exists_infDist_eq_dist hne y₁
  set R₁ : ℝ := ‖z' - y₁‖ with hR₁
  have hmin : ∀ ξ ∈ Z, R₁ ≤ ‖ξ - y₁‖ := fun ξ hξ ↦ by
    have := infDist_le_dist_of_mem (x := y₁) hξ
    rw [hd, dist_eq_norm, dist_eq_norm, norm_sub_rev y₁ z', norm_sub_rev y₁ ξ] at this
    exact this
  have hR₁0 : 0 < R₁ := by
    rw [hR₁]; refine norm_pos_iff.mpr (sub_ne_zero.mpr ?_)
    rintro rfl; exact hy₁ hz'Z
  set y : E := y₁ + (1 / 2 : ℝ) • (z' - y₁) with hy
  have hh : ‖(1 / 2 : ℝ) • (z' - y₁)‖ = R₁ / 2 := by
    rw [norm_smul]; norm_num; ring
  have hzy : z' - y = (1 / 2 : ℝ) • (z' - y₁) := by rw [hy]; module
  have hyy : y - y₁ = (1 / 2 : ℝ) • (z' - y₁) := by rw [hy]; module
  refine ⟨y, R₁ / 2, z', by linarith, hz'Z, by rw [hzy, hh], ?_, ?_⟩
  · intro ξ hξ hξZ
    rw [mem_closedBall, dist_eq_norm] at hξ
    set e : E := ξ - y with he
    have h1 : ξ - y₁ = e + (1 / 2 : ℝ) • (z' - y₁) := by rw [he, ← hyy]; abel
    have h2 : ξ - z' = e - (1 / 2 : ℝ) • (z' - y₁) := by rw [he, ← hzy]; abel
    have hpar := parallelogram_law_with_norm ℝ e ((1 / 2 : ℝ) • (z' - y₁))
    rw [hh] at hpar
    have hm := hmin ξ hξZ
    rw [← h1] at hpar
    have h0 := norm_nonneg e
    have he2 : ‖e‖ ^ 2 ≤ (R₁ / 2) ^ 2 := pow_le_pow_left₀ h0 hξ 2
    have ha2 : R₁ ^ 2 ≤ ‖ξ - y₁‖ ^ 2 := pow_le_pow_left₀ hR₁0.le hm 2
    have hb : ‖ξ - z'‖ ^ 2 ≤ 0 := by
      rw [h2]; rw [h2] at *; nlinarith
    have h3 : ‖ξ - z'‖ = 0 := by
      have := sq_nonneg ‖ξ - z'‖
      exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm hb this)
    exact sub_eq_zero.mp (norm_eq_zero.mp h3)
  · intro ζ hζ ξ hξ
    rw [mem_closedBall, dist_eq_norm] at hξ ⊢
    have h4 : ξ - y₁ = (ξ - y) + (1 / 2 : ℝ) • (z' - y₁) := by rw [← hyy]; abel
    calc ‖ξ - y₁‖ = ‖(ξ - y) + (1 / 2 : ℝ) • (z' - y₁)‖ := by rw [h4]
      _ ≤ ‖ξ - y‖ + ‖(1 / 2 : ℝ) • (z' - y₁)‖ := norm_add_le _ _
      _ ≤ R₁ / 2 + R₁ / 2 := by rw [hh]; linarith
      _ ≤ _ := by linarith [hmin ζ hζ]

end RicciGeometry
