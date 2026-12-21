module

public import RicciGeometry.Cone.Basic
public import RicciGeometry.GromovHausdorff.Line

/-!
# Two vertices give a line

If a metric space `C` is isometric to a metric cone with the tip at `a`, and also to a metric cone
with the tip at `b ≠ a`, then `C` contains a line through `a` and `b`
(`exists_isLine_of_two_vertices`).

Proof. In the cone at `a`, `b = (d, x₀)` with `d = d(a, b)`; in the cone at `b`, `a = (d, y₀)`. Let
`R₁(t) = (t, x₀)` and `R₂(t) = (t, y₀)` be the radial rays. For `u > 0` the point `p = R₂(d + u)`
has `d(a, p) = u` and `d(b, p) = d + u`; reading these in the cone at `a` forces the cone angle
between `x₀` and the cross-section point of `p` to be `π` (the cone formula), hence
`d(R₁(s), p) = s + u` (`coneDistFormula_pi`). The line is `R₁` on `[0, ∞)` followed by `R₂(d − ·)`.

No geodesic or diameter hypothesis is needed: the cone formula alone gives the angle `π`.
-/

@[expose] public section

noncomputable section

open Real
open scoped NNReal

universe u

namespace RicciGeometry

variable {C Z₁ Z₂ : Type u} [MetricSpace C] [MetricSpace Z₁] [MetricSpace Z₂]

/-- The cone angle between cross-section points is `π` if the cone distance is the sum of radii. -/
theorem coneAngle_eq_pi_of_dist_eq_add {Z : Type u} [MetricSpace Z] {t s : ℝ≥0} (ht : 0 < t)
    (hs : 0 < s) {x y : Z} (h : dist (MetricCone.mk t x) (MetricCone.mk s y) = t + s) :
    coneAngle x y = π := by
  rw [MetricCone.dist_mk_mk] at h
  have ht' : (0 : ℝ) < t := ht
  have hs' : (0 : ℝ) < s := hs
  have harg := coneDistFormula_arg_nonneg (t : ℝ) s (min (dist x y) π)
  have h2 : (t : ℝ) ^ 2 + (s : ℝ) ^ 2 - 2 * t * s * Real.cos (min (dist x y) π) =
      ((t : ℝ) + s) ^ 2 := by
    rw [← Real.sq_sqrt harg, h]
  have hc : Real.cos (min (dist x y) π) = -1 := by
    have : (t : ℝ) * s * (Real.cos (min (dist x y) π) + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 (by positivity)
    · linarith
  have hmin0 : 0 ≤ min (dist x y) π := le_min dist_nonneg Real.pi_pos.le
  have hminpi : min (dist x y) π ≤ π := min_le_right _ _
  have := Real.injOn_cos ⟨hmin0, hminpi⟩ ⟨Real.pi_pos.le, le_rfl⟩ (by rw [hc, Real.cos_pi])
  exact this

variable (e₁ : C ≃ᵢ MetricCone Z₁) (e₂ : C ≃ᵢ MetricCone Z₂)

/-- The ray in the cone with tip `o`, in `C`. -/
private def ray {Z : Type u} [MetricSpace Z] (e : C ≃ᵢ MetricCone Z) (x : Z) (t : ℝ) : C :=
  e.symm (MetricCone.mk t.toNNReal x)

private theorem dist_ray {Z : Type u} [MetricSpace Z] (e : C ≃ᵢ MetricCone Z) (x : Z) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) : dist (ray e x s) (ray e x t) = |s - t| := by
  simp only [ray, IsometryEquiv.dist_eq, MetricCone.dist_mk_mk_same, Real.coe_toNNReal _ hs,
    Real.coe_toNNReal _ ht]

private theorem dist_ray_cross {a b : C} (hab : a ≠ b) {x₀ y₀ : _}
    (h₁ : e₁ a = MetricCone.tip) (h₂ : e₂ b = MetricCone.tip)
    (hb : e₁ b = MetricCone.mk (dist a b).toNNReal x₀)
    (ha : e₂ a = MetricCone.mk (dist a b).toNNReal y₀) {s v : ℝ} (hs : 0 ≤ s) (hv : 0 ≤ v) :
    dist (ray e₁ x₀ s) (ray e₂ y₀ (dist a b + v)) = s + v := by
  set d := dist a b with hd
  have hd0 : 0 < d := dist_pos.2 hab
  set p := ray e₂ y₀ (d + v) with hp
  have hep : e₂ p = MetricCone.mk (d + v).toNNReal y₀ := by simp [hp, ray]
  have hap : dist a p = v := by
    rw [← e₂.dist_eq, ha, hep, MetricCone.dist_mk_mk_same, Real.coe_toNNReal _ hd0.le,
      Real.coe_toNNReal _ (by positivity)]
    rw [abs_of_nonpos (by linarith)]; ring
  have hbp : dist b p = d + v := by
    rw [← e₂.dist_eq, h₂, hep, MetricCone.dist_tip_mk, Real.coe_toNNReal _ (by positivity)]
  rcases hv.eq_or_lt with hv0 | hv0
  · subst hv0
    have : p = a := by rw [← dist_eq_zero, dist_comm, hap]
    rw [this, add_zero]
    simp only [ray, ← e₁.dist_eq, e₁.apply_symm_apply, h₁, MetricCone.dist_mk_tip,
      Real.coe_toNNReal _ hs]
  · rcases MetricCone.eq_tip_or_exists_mk (e₁ p) with h | ⟨τ, x, hx⟩
    · have : p = a := e₁.injective (h.trans h₁.symm)
      rw [this, dist_self] at hap; linarith
    · have hτ : (τ : ℝ) = v := by
        rw [← hap, ← e₁.dist_eq, h₁, hx, MetricCone.dist_tip_mk]
      have hτ0 : 0 < τ := by rw [← NNReal.coe_pos, hτ]; exact hv0
      have hdb : dist (MetricCone.mk (dist a b).toNNReal x₀) (MetricCone.mk τ x) =
          ((dist a b).toNNReal : ℝ) + τ := by
        rw [← hb, ← hx, e₁.dist_eq, hbp, Real.coe_toNNReal _ hd0.le, hτ]
      have hang := coneAngle_eq_pi_of_dist_eq_add (Real.toNNReal_pos.2 hd0) hτ0 hdb
      simp only [ray, ← e₁.dist_eq, e₁.apply_symm_apply]
      rw [hx, MetricCone.dist_mk_mk]
      change coneDistFormula _ _ (coneAngle x₀ x) = _
      rw [hang, coneDistFormula_pi (by positivity) (by positivity), hτ, Real.coe_toNNReal _ hs]

/-- **Two vertices give a line**. If `C` is isometric to a metric cone with tip
at `a` and to a metric cone with tip at `b ≠ a`, then there is a line `γ : ℝ → C` (Definition 12.3,
metric reading) with `γ 0 = a` and `γ (d(a, b)) = b`. -/
theorem exists_isLine_of_two_vertices {a b : C} (hab : a ≠ b)
    (h₁ : e₁ a = MetricCone.tip) (h₂ : e₂ b = MetricCone.tip) :
    ∃ γ : ℝ → C, IsLine γ ∧ γ 0 = a ∧ γ (dist a b) = b := by
  have hd0 : 0 < dist a b := dist_pos.2 hab
  obtain ⟨x₀, hb⟩ : ∃ x₀, e₁ b = MetricCone.mk (dist a b).toNNReal x₀ := by
    rcases MetricCone.eq_tip_or_exists_mk (e₁ b) with h | ⟨τ, x, hx⟩
    · exact absurd (e₁.injective (h.trans h₁.symm)).symm hab
    · refine ⟨x, ?_⟩
      have : (τ : ℝ) = dist a b := by
        rw [← e₁.dist_eq, h₁, hx, MetricCone.dist_tip_mk]
      rw [hx, ← this, Real.toNNReal_coe]
  obtain ⟨y₀, ha⟩ : ∃ y₀, e₂ a = MetricCone.mk (dist a b).toNNReal y₀ := by
    rcases MetricCone.eq_tip_or_exists_mk (e₂ a) with h | ⟨τ, y, hy⟩
    · exact absurd (e₂.injective (h.trans h₂.symm)) hab
    · refine ⟨y, ?_⟩
      have : (τ : ℝ) = dist a b := by
        rw [← e₂.dist_eq, h₂, hy, dist_comm, MetricCone.dist_tip_mk]
      rw [hy, ← this, Real.toNNReal_coe]
  have cross : ∀ {s v : ℝ}, 0 ≤ s → 0 ≤ v →
      dist (ray e₁ x₀ s) (ray e₂ y₀ (dist a b + v)) = s + v :=
    fun hs hv ↦ dist_ray_cross e₁ e₂ hab h₁ h₂ hb ha hs hv
  refine ⟨fun t ↦ if 0 ≤ t then ray e₁ x₀ t else ray e₂ y₀ (dist a b - t), ?_, ?_, ?_⟩
  · intro s t
    by_cases hs : 0 ≤ s <;> by_cases ht : 0 ≤ t <;> simp only [hs, ht, ite_true, ite_false]
    · exact dist_ray e₁ x₀ hs ht
    · have := cross (s := s) (v := -t) hs (by linarith)
      rw [sub_eq_add_neg, this, abs_of_nonneg (by linarith)]; ring
    · have := cross (s := t) (v := -s) ht (by linarith)
      rw [dist_comm, sub_eq_add_neg, this, abs_of_nonpos (by linarith)]; ring
    · rw [dist_ray e₂ y₀ (by linarith) (by linarith)]
      rw [show dist a b - s - (dist a b - t) = -(s - t) by ring, abs_neg]
  · simp only [ray, le_refl, ite_true, Real.toNNReal_zero, MetricCone.mk_zero]
    rw [← h₁, e₁.symm_apply_apply]
  · simp only [ray, dist_nonneg, ite_true]
    rw [← hb, e₁.symm_apply_apply]

end RicciGeometry
