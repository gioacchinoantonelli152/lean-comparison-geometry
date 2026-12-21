module

public import RicciGeometry.Comparison.VolumeConvergenceSubBall
public import RicciGeometry.Cone.PointedBalls

/-!
# Reach of a ball inside `B_{1/2}(p)` in an almost Euclidean ball

Supporting lemma for Corollary 16.19 (lecture notes, p. 100), with the
reading `B_r(x) ⋐ B_{1/2}(p)` as `closure (B_r(x)) ⊆ B_{1/2}(p)`: if `d_pGH((B_1(a), a), (B_1^{ℝⁿ}(0), 0)) < δ` with
`n ≥ 1`, `δ < 1/16`, and the open ball `B_r(x)` lies in `B_{1/2}(a)`, then
`d(a, x) + r ≤ 1/2 + 10 δ`. Proof: a correspondence `g : B_1^{ℝⁿ}(0) → B_1(a)` with distortion
`2δ`; push the Euclidean point corresponding to `x` radially outward.

* `exists_unit_smul_eq` — every vector of `ℝⁿ` (`n ≥ 1`) is `‖v‖ u` with `‖u‖ = 1`;
* **`dist_add_le_of_ball_subset`** — the metric-space statement;
* **`edist_toReal_add_le_of_closure_subset`** — the manifold form, with the hypothesis
  `closure (B_r(x)) ⊆ B_{1/2}(p)`.
-/

@[expose] public section

noncomputable section

open Set Metric Manifold Bundle
open scoped ENNReal Manifold

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Every vector of `ℝⁿ`, `n ≥ 1`, is `‖v‖ u` for a unit vector `u`. -/
theorem exists_unit_smul_eq {n : ℕ} (hn : 0 < n) (v : 𝔼 n) : ∃ u : 𝔼 n, ‖u‖ = 1 ∧ v = ‖v‖ • u := by
  by_cases hv : v = 0
  · refine ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp, by simp [hv]⟩
  · have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    refine ⟨‖v‖⁻¹ • v, norm_smul_inv_norm hv, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ hv', one_smul]

/-- **Reach of a ball inside `B_{1/2}(a)`.** If `d_pGH((B_1(a), a), (B_1^{ℝⁿ}(0), 0)) < δ`,
`n ≥ 1`, `0 < δ < 1/16`, and every point at distance `< r` from `x` lies in `B_{1/2}(a)`, then
`d(a, x) + r ≤ 1/2 + 10 δ`. -/
theorem dist_add_le_of_ball_subset {X : Type u} [MetricSpace X] {n : ℕ} (hn : 0 < n) {a : X}
    {δ : ℝ} (hδ16 : δ < 1 / 16)
    (h : pghEDist (EBall a 1) (EBall (0 : 𝔼 n) 1) (EBall.center a one_pos)
      (EBall.center 0 one_pos) < ENNReal.ofReal δ)
    {x : X} {r : ℝ} (hr : 0 < r) (hsub : ∀ y, dist x y < r → dist a y < 1 / 2) :
    dist a x + r ≤ 1 / 2 + 10 * δ := by
  rw [← pghEDist_comm] at h
  obtain ⟨c, hc⟩ := iInf_lt_iff.1 h
  rw [max_lt_iff] at hc
  obtain ⟨hH, h0⟩ := hc
  let := c.metric
  have hι : Isometry (Sum.inl : EBall (0 : 𝔼 n) 1 → EBall (0 : 𝔼 n) 1 ⊕ EBall a 1) :=
    c.isometry_inl
  have hκ : Isometry (Sum.inr : EBall a 1 → EBall (0 : 𝔼 n) 1 ⊕ EBall a 1) := c.isometry_inr
  have hH' : hausdorffEDist (range (Sum.inl : EBall (0 : 𝔼 n) 1 → EBall (0 : 𝔼 n) 1 ⊕ EBall a 1))
      (range (Sum.inr : EBall a 1 → EBall (0 : 𝔼 n) 1 ⊕ EBall a 1)) < ENNReal.ofReal δ := hH
  obtain ⟨g, hg0, hdist, -, hdense⟩ := exists_corr_of_isometry one_pos hι hκ
    (fun x ↦ by
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_edist_lt_of_hausdorffEDist_lt (mem_range_self x) hH'
      exact ⟨y, edist_lt_ofReal.1 hy⟩)
    (fun y ↦ by
      rw [hausdorffEDist_comm] at hH'
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_edist_lt_of_hausdorffEDist_lt (mem_range_self y) hH'
      exact ⟨x, by rw [dist_comm]; exact edist_lt_ofReal.1 hx⟩)
    (edist_lt_ofReal.1 h0)
  have hA : dist a x < 1 / 2 := hsub x (by rw [dist_self]; exact hr)
  have hA0 : 0 ≤ dist a x := dist_nonneg
  obtain ⟨v, hv1, hv0, hvx⟩ := hdense x (mem_ball'.2 (by linarith))
  rw [dist_zero_left] at hv0
  by_contra hcon
  push Not at hcon
  obtain ⟨u, hu, hvu⟩ := exists_unit_smul_eq hn v
  set t : ℝ := 1 / 2 + 6 * δ - dist a x with ht
  have hδ0 : 0 ≤ δ := by linarith [dist_nonneg (x := g v) (y := x)]
  have ht0 : 0 ≤ t := by linarith
  set w : 𝔼 n := (‖v‖ + t) • u with hw
  have hwn : ‖w‖ = ‖v‖ + t := by
    rw [hw, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hvw : v - w = (-t) • u := by
    rw [hw, sub_eq_iff_eq_add, ← add_smul, show -t + (‖v‖ + t) = ‖v‖ by ring]
    exact hvu
  have hwv : dist v w = t := by
    rw [dist_eq_norm, hvw, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht0]
  have hw1 : w ∈ ball (0 : 𝔼 n) 1 := by
    rw [mem_ball, dist_zero_right, hwn]
    linarith
  have h0m : (0 : 𝔼 n) ∈ ball (0 : 𝔼 n) 1 := mem_ball_self one_pos
  have e1 := abs_le.1 (hdist v hv1 w hw1)
  rw [hwv] at e1
  have e2 := abs_le.1 (hdist 0 h0m w hw1)
  rw [hg0, dist_zero_left, hwn] at e2
  have e3 := abs_le.1 (hdist 0 h0m v hv1)
  rw [hg0, dist_zero_left] at e3
  have hxy : dist x (g w) < r := by
    have := dist_triangle x (g v) (g w)
    rw [dist_comm x (g v)] at this
    linarith
  have hy := hsub (g w) hxy
  have := dist_triangle a (g v) x
  linarith

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

/-- **Reach lemma on a manifold**: if `d_pGH((B_1(p), p), (B_1^{ℝⁿ}(0), 0)) < δ`,
`n ≥ 1`, `δ < 1/16`, `r > 0` and `closure (B_r(x)) ⊆ B_{1/2}(p)`, then `d(p, x) < ∞`,
`d(p, x) < 1/2` and `d(p, x) + r ≤ 1/2 + 10 δ`. -/
theorem edist_toReal_add_le_of_closure_subset (hn : 0 < n) {p : M} {δ : ℝ} (hδ16 : δ < 1 / 16)
    (h : pghEDist (EBall p 1) (EBall (0 : 𝔼 n) 1) (EBall.center p one_pos)
      (EBall.center 0 one_pos) < ENNReal.ofReal δ)
    {x : M} {r : ℝ} (hr : 0 < r)
    (hsub : closure (eball x (ENNReal.ofReal r)) ⊆ eball p (ENNReal.ofReal (1 / 2))) :
    edist p x ≠ ⊤ ∧ (edist p x).toReal < 1 / 2 ∧
      (edist p x).toReal + r ≤ 1 / 2 + 10 * δ := by
  have hxmem : x ∈ eball p (ENNReal.ofReal (1 / 2)) :=
    hsub (subset_closure (mem_eball_self (ENNReal.ofReal_pos.2 hr)))
  have hx : edist p x ≠ ⊤ := ne_top_of_lt (mem_eball'.1 hxmem)
  have hxlt : (edist p x).toReal < 1 / 2 :=
    (ENNReal.lt_ofReal_iff_toReal_lt hx).1 (mem_eball'.1 hxmem)
  refine ⟨hx, hxlt, ?_⟩
  have hR' : pghEDist (EBall (PointedComponent.base n p) 1) (EBall (0 : 𝔼 n) 1)
      (EBall.center _ one_pos) (EBall.center 0 one_pos) < ENNReal.ofReal δ := by
    have e := pghEDist_congr (eballIsometryEquiv (n := n) p 1) (IsometryEquiv.refl _)
      (EBall.center p one_pos) (EBall.center (0 : 𝔼 n) one_pos)
    exact lt_of_eq_of_lt e h
  have key := dist_add_le_of_ball_subset hn hδ16 hR' (x := toPC (n := n) hx) hr (fun y hy ↦ by
    rw [dist_pc, pcVal_toPC] at hy
    have hfin : edist x (pcVal y) ≠ ⊤ := by
      have := edist_pc_ne_top (toPC (n := n) hx) y
      rwa [pcVal_toPC] at this
    have hy' : pcVal y ∈ eball x (ENNReal.ofReal r) :=
      mem_eball'.2 ((ENNReal.lt_ofReal_iff_toReal_lt hfin).2 hy)
    have hp := mem_eball'.1 (hsub (subset_closure hy'))
    rw [dist_pc, pcVal_base]
    exact (ENNReal.lt_ofReal_iff_toReal_lt (ne_top_of_lt hp)).1 hp)
  rwa [dist_pc, pcVal_base, pcVal_toPC] at key

end RicciGeometry
