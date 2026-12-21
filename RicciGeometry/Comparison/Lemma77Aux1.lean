module

public import IntermediateCurvature.Geometry.ModelSpace

/-!
# Lemma 7.7(A), support: `cs_κ / sn_κ - 1/t = O(t)`

For every `κ ∈ ℝ` there are `δ > 0` and `C ≥ 0` with `|cs_κ(t)/sn_κ(t) - 1/t| ≤ C t` for
`t ∈ (0, δ)` (`C = 3 |κ|`). Proof: `H(t) = t cs_κ(t) - sn_κ(t)` has `H(0) = 0`,
`H′(t) = -κ t sn_κ(t)`, and `sn_κ(t) ∈ (t/2, 3t/2)` for small `t`.
-/

public section

noncomputable section

open Set Filter Topology

namespace RicciGeometry

open IntermediateCurvature

/-- `cs_κ / sn_κ = 1/t + O(t)` as `t → 0⁺`. -/
theorem exists_abs_cs_div_sn_sub_inv_le (κ : ℝ) :
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ, |cs κ t / sn κ t - 1 / t| ≤ 3 * |κ| * t := by
  have hlim := (tendsto_sn_div_self κ).mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), sn κ s / s ∈ Ioo (1 / 2 : ℝ) (3 / 2) :=
    hlim.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨δ, hδ, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have ht0 : 0 < t := ht.1
  have hsn : ∀ s ∈ Ioc 0 t, 1 / 2 * s < sn κ s ∧ sn κ s < 3 / 2 * s := by
    intro s hs
    have h := hsub ⟨hs.1, hs.2.trans_lt ht.2⟩
    have h2 : 1 / 2 < sn κ s / s := h.1
    have h3 : sn κ s / s < 3 / 2 := h.2
    rw [lt_div_iff₀ hs.1] at h2
    rw [div_lt_iff₀ hs.1] at h3
    constructor <;> linarith
  set H : ℝ → ℝ := fun s ↦ s * cs κ s - sn κ s with hH
  have hHd : ∀ s, HasDerivAt H (-κ * s * sn κ s) s := by
    intro s
    have h := ((hasDerivAt_id' s).mul (hasDerivAt_cs κ s)).sub (hasDerivAt_sn κ s)
    refine h.congr_deriv ?_
    ring
  have hbound : ∀ s ∈ Icc 0 t, ‖-κ * s * sn κ s‖ ≤ 3 / 2 * |κ| * t ^ 2 := by
    intro s hs
    rcases hs.1.eq_or_lt with h0 | hpos
    · subst h0; simp; positivity
    · have h := (hsn s ⟨hpos, hs.2⟩).2
      have hsn0 : 0 < sn κ s := lt_trans (by linarith) (hsn s ⟨hpos, hs.2⟩).1
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos hpos, abs_of_pos hsn0]
      calc |κ| * s * sn κ s ≤ |κ| * t * (3 / 2 * t) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hs.2 (abs_nonneg _))
              (by linarith [hs.2]) hsn0.le (by positivity)
        _ = 3 / 2 * |κ| * t ^ 2 := by ring
  have hHt : ‖H t - H 0‖ ≤ 3 / 2 * |κ| * t ^ 2 * ‖t - 0‖ :=
    (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hHd s).hasDerivWithinAt) hbound (left_mem_Icc.2 ht0.le) (right_mem_Icc.2 ht0.le)
  have hH0 : H 0 = 0 := by simp [hH]
  rw [hH0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos ht0] at hHt
  have hsnt := hsn t ⟨ht0, le_rfl⟩
  have hsnpos : 0 < sn κ t := lt_trans (by linarith) hsnt.1
  have heq : cs κ t / sn κ t - 1 / t = H t / (t * sn κ t) := by
    simp only [hH]; field_simp
  rw [heq, abs_div, abs_of_pos (mul_pos ht0 hsnpos), div_le_iff₀ (mul_pos ht0 hsnpos)]
  have : t * sn κ t ≥ t * (1 / 2 * t) := mul_le_mul_of_nonneg_left hsnt.1.le ht0.le
  calc |H t| ≤ 3 / 2 * |κ| * t ^ 2 * t := hHt
    _ = 3 * |κ| * t * (t * (1 / 2 * t)) := by ring
    _ ≤ 3 * |κ| * t * (t * sn κ t) :=
        mul_le_mul_of_nonneg_left this (by positivity)

end RicciGeometry
