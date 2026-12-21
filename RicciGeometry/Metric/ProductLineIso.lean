module

public import RicciGeometry.Metric.ProductLine

/-!
# Isometries of `N ×_{l^2} E` preserve the slices

If `N` contains no line, every isometry
`T` of `N ×_{l^2} E` maps points with equal `E`-coordinate to points with equal `E`-coordinate.

Proof: write `u = (T p).snd - (T q).snd` and suppose `u ≠ 0`; let `u' = u/‖u‖` and
`L'(t) = ((T p).fst, (T p).snd + t u')`, a line.  By the classification (`isLine_prod_eq_aux`) the
line `T⁻¹ ∘ L'` is `t ↦ (p.fst, p.snd + t v)`, which is at distance `√(D² + s²)` from `q`
(`D = d(p.fst, q.fst)`, using `p.snd = q.snd`); applying `T` and expanding the `l²` distance gives
`⟪u, u'⟫ = 0`, contradicting `⟪u, u'⟫ = ‖u‖ > 0`.
-/

@[expose] public section

noncomputable section

namespace RicciGeometry

section
variable {N : Type*} [MetricSpace N] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The vertical lines `t ↦ (y, a + t v)` with `‖v‖ = 1` are lines of `N ×_{l²} E`. -/
theorem isLine_prod_const (y : N) (a v : E) (hv : ‖v‖ = 1) :
    IsLine (fun t : ℝ => (WithLp.toLp 2 (y, a + t • v) : WithLp 2 (N × E))) := fun s t => by
  have e : a + s • v - (a + t • v) = (s - t) • v := by rw [sub_smul]; abel
  refine (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).1 ?_
  rw [prod_dist_sq_of_L2, sq_abs]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, dist_self, dist_eq_norm, e, norm_smul, hv,
    Real.norm_eq_abs, mul_one, sq_abs]
  ring

/-- Real core of the slice argument: if `A + ‖u + s w‖² = B + s²` for all `s` and `‖w‖ = 1`, then
`⟪u, w⟫ = 0`. -/
theorem inner_eq_zero_of_slice {u w : E} (hw : ‖w‖ = 1) {A B : ℝ}
    (h : ∀ s : ℝ, A + ‖u + s • w‖ ^ 2 = B + s ^ 2) : inner ℝ u w = 0 := by
  have key : ∀ s : ℝ, ‖u + s • w‖ ^ 2 = ‖u‖ ^ 2 + 2 * s * inner ℝ u w + s ^ 2 := fun s => by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, hw, Real.norm_eq_abs, sq_abs]
    ring
  have h1 := h 1
  have h2 := h (-1)
  rw [key] at h1 h2
  linarith

/-- **Slices are preserved**. -/
theorem isometryEquiv_prod_snd_eq_aux (hN : ∀ γ : ℝ → N, ¬ IsLine γ)
    (T : WithLp 2 (N × E) ≃ᵢ WithLp 2 (N × E)) {p q : WithLp 2 (N × E)} (h : p.snd = q.snd) :
    (T p).snd = (T q).snd := by
  by_contra hne
  set u : E := (T p).snd - (T q).snd with hu
  have hu0 : u ≠ 0 := sub_ne_zero.2 hne
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu0
  set w : E := ‖u‖⁻¹ • u with hw
  have hw1 : ‖w‖ = 1 := by
    rw [hw, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  set L' : ℝ → WithLp 2 (N × E) := fun t => WithLp.toLp 2 ((T p).fst, (T p).snd + t • w) with hL'
  have hL'line : IsLine L' := isLine_prod_const _ _ _ hw1
  have hL'0 : L' 0 = T p := by
    simp only [hL', zero_smul, add_zero]
    exact WithLp.ofLp_injective 2 (Prod.ext rfl rfl)
  have hline : IsLine (fun t => T.symm (L' t)) :=
    isLine_iff_isometry.2 (T.symm.isometry.comp hL'line.isometry)
  obtain ⟨y, a, v, hv, hc⟩ := isLine_prod_eq_aux hN hline
  have h0 := hc 0
  simp only [hL'0, zero_smul, add_zero, IsometryEquiv.symm_apply_apply] at h0
  have hy : y = p.fst := by simpa using congrArg WithLp.fst h0.symm
  have ha : a = p.snd := by simpa using congrArg WithLp.snd h0.symm
  have hs : ∀ s : ℝ, dist (L' s) (T q) ^ 2
      = dist p.fst q.fst ^ 2 + s ^ 2 := by
    intro s
    have e1 : L' s = T (WithLp.toLp 2 (p.fst, p.snd + s • v)) := by
      apply T.symm.injective
      rw [IsometryEquiv.symm_apply_apply, hc s, hy, ha]
    have e2 : dist (T (WithLp.toLp 2 (p.fst, p.snd + s • v))) (T q) ^ 2 =
        dist p.fst q.fst ^ 2 + s ^ 2 := by
      rw [T.dist_eq, prod_dist_sq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, dist_eq_norm, ← h, add_sub_cancel_left,
        norm_smul, hv, Real.norm_eq_abs, mul_one, sq_abs]
    rw [e1]; exact e2
  have hinner : inner ℝ u w = 0 := by
    refine inner_eq_zero_of_slice hw1 (A := dist (T p).fst (T q).fst ^ 2)
      (B := dist p.fst q.fst ^ 2) fun s => ?_
    have := hs s
    rw [prod_dist_sq_of_L2] at this
    simp only [hL', WithLp.toLp_fst, WithLp.toLp_snd, dist_eq_norm] at this
    have e : (T p).snd + s • w - (T q).snd = u + s • w := by rw [hu]; abel
    rw [e] at this
    simpa [dist_eq_norm] using this
  have : inner ℝ u w = ‖u‖ := by
    rw [hw, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  rw [hinner] at this
  exact hn.ne this

end

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **Isometries of `N ×_{l²} 𝔼 d` preserve the slices**: if `N`
contains no line and `p.snd = q.snd`, then `(T p).snd = (T q).snd`. -/
theorem isometryEquiv_prod_snd_eq {N : Type*} [MetricSpace N] (hN : ∀ γ : ℝ → N, ¬ IsLine γ)
    {d : ℕ} (T : WithLp 2 (N × 𝔼 d) ≃ᵢ WithLp 2 (N × 𝔼 d)) {p q : WithLp 2 (N × 𝔼 d)}
    (h : p.snd = q.snd) : (T p).snd = (T q).snd :=
  isometryEquiv_prod_snd_eq_aux hN T h

end RicciGeometry
