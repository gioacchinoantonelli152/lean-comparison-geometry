module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Order.Field.Basic

/-!
# The Li-Yau max-point algebra

Pure real arithmetic (no geometry).  At a positive interior maximum `(t₀, x₀)` of `G = φ F`,
`F = s (y - α z)`, `s = t - ε`, `y = |∇f|²`, `z = ∂ₜf`, the first-order condition `∇(φF) = 0`
(paired with `∇f` and `∇φ`), the second-order condition `Δ(φF) ≤ 0`, the time condition `∂ₜF ≥ 0`, the
Li-Yau differential inequality
`ΔF - ∂ₜF ≥ -2⟨∇f, ∇F⟩ + (2 s / n)(y - z)² - F / s`, and the cutoff bounds `|∇φ|² ≤ C₁ φ / R²`,
`Δφ ≥ -C₄ / R²`, `0 < φ ≤ 1` give
`φ F ≤ n α² / 2 + liYauAlgConst n α C₁ C₄ · (T - ε) / R²` (for `s ≤ T - ε`).

Scalar names: `b = ⟨∇f, ∇φ⟩`, `g = |∇φ|²`, `c₁ = ⟨∇f, ∇F⟩`, `c₂ = ⟨∇φ, ∇F⟩`, `L = ΔF`,
`Lφ = Δφ`, `Ft = ∂ₜF`.  The constant is
`liYauAlgConst n α C₁ C₄ = (n α² / 2) (C₁ n α² / (4 (α - 1)) + 2 C₁ + C₄)`.

Proof structure: `liYau_young` (Young inequality for the cross term), `liYau_key` (the maximum-point
inequality `K1`, polynomial), then `li_yau_max_point_algebra`.
-/

@[expose] public section

noncomputable section

namespace RicciGeometry

/-- The explicit Li-Yau constant `C(n, α)` of the max-point algebra (`K = 0`), in terms of the cutoff
constants `C₁` (gradient bound) and `C₄` (Laplacian bound). -/
def liYauAlgConst (n : ℕ) (α C₁ C₄ : ℝ) : ℝ :=
  ((n : ℝ) * α ^ 2 / 2) * (C₁ * n * α ^ 2 / (4 * (α - 1)) + 2 * C₁ + C₄)

theorem liYauAlgConst_nonneg (n : ℕ) {α C₁ C₄ : ℝ} (hα : 1 < α) (hC₁ : 0 ≤ C₁) (hC₄ : 0 ≤ C₄) :
    0 ≤ liYauAlgConst n α C₁ C₄ := by
  unfold liYauAlgConst
  have h1 : 0 ≤ C₁ * n * α ^ 2 / (4 * (α - 1)) :=
    div_nonneg (by positivity) (by linarith)
  have h2 : 0 ≤ (n : ℝ) * α ^ 2 / 2 := by positivity
  exact mul_nonneg h2 (by linarith)

/-- Young's inequality for the cross term `⟨∇f, ∇φ⟩`: `-2 b ≤ θ φ y + (C₁ / θ) ρ`. -/
theorem liYau_young {b y g φ C₁ ρ θ : ℝ} (hθ : 0 < θ) (hρ : 0 ≤ ρ) (hy : 0 ≤ y) (hφ : 0 ≤ φ)
    (hC₁ : 0 ≤ C₁) (hb : b ^ 2 ≤ y * g) (hg : g ≤ C₁ * φ * ρ) :
    -2 * b ≤ θ * φ * y + C₁ / θ * ρ := by
  have hP : 0 ≤ θ * φ * y + C₁ / θ * ρ := by positivity
  have h1 : (-2 * b) ^ 2 ≤ (θ * φ * y + C₁ / θ * ρ) ^ 2 := by
    have e : (θ * φ * y) * (C₁ / θ * ρ) = C₁ * φ * ρ * y := by field_simp
    have h2 : 4 * b ^ 2 ≤ 4 * (y * (C₁ * φ * ρ)) := by
      nlinarith [mul_le_mul_of_nonneg_left hg hy]
    nlinarith [sq_nonneg (θ * φ * y - C₁ / θ * ρ)]
  exact (abs_le_of_sq_le_sq' h1 hP).2

/-- The maximum-point inequality (polynomial form): with `G = φ F`,
`2 (s φ (y - z))² ≤ n (φ G - 2 s G b + 2 s F g - s G Lφ)`. -/
theorem liYau_key {n s φ F y z b g c₁ c₂ L Lφ Ft : ℝ} (hn : 0 < n) (hs : 0 < s) (hφ : 0 < φ)
    (hgrad1 : φ * c₁ + F * b = 0) (hgrad2 : φ * c₂ + F * g = 0)
    (hlap : φ * L + 2 * c₂ + F * Lφ ≤ 0) (htime : 0 ≤ Ft)
    (hdiff : -2 * c₁ + 2 * s / n * (y - z) ^ 2 - F / s ≤ L - Ft) :
    2 * (s * φ * (y - z)) ^ 2 ≤
      n * (φ * (φ * F) - 2 * s * (φ * F) * b + 2 * s * F * g - s * (φ * F) * Lφ) := by
  have hns : 0 < n * s := mul_pos hn hs
  have hdiff2 : n * s * (-2 * c₁) + 2 * s ^ 2 * (y - z) ^ 2 - n * F ≤ n * s * (L - Ft) := by
    have h := mul_le_mul_of_nonneg_left hdiff hns.le
    have e : n * s * (-2 * c₁ + 2 * s / n * (y - z) ^ 2 - F / s) =
        n * s * (-2 * c₁) + 2 * s ^ 2 * (y - z) ^ 2 - n * F := by
      field_simp
    rwa [e] at h
  have hdiff3 : n * s * (-2 * c₁) + 2 * s ^ 2 * (y - z) ^ 2 - n * F ≤ n * s * L := by
    nlinarith [mul_nonneg hns.le htime]
  have k0 := mul_le_mul_of_nonneg_left hdiff3 (sq_nonneg φ)
  have k1 := mul_le_mul_of_nonneg_left hlap (mul_pos hns hφ).le
  have e1 : φ * (φ * c₁) = φ * (-(F * b)) := by rw [eq_neg_of_add_eq_zero_left hgrad1]
  have e2 : φ * (φ * c₂) = φ * (-(F * g)) := by rw [eq_neg_of_add_eq_zero_left hgrad2]
  nlinarith [e1, e2, k0, k1]

/-- **Li-Yau max-point algebra** (explicit constant).  See the module docstring for the meaning of
the scalars.  The conclusion is `φ F ≤ n α² / 2 + C(n, α) S / R²` with
`C(n, α) = liYauAlgConst n α C₁ C₄`, for any `S ≥ s`. -/
theorem li_yau_max_point_algebra {n : ℕ} (hn : 0 < n)
    {α C₁ C₄ R s S φ F y z b g c₁ c₂ L Lφ Ft : ℝ}
    (hα : 1 < α) (hR : 0 < R) (hC₁ : 0 ≤ C₁) (hC₄ : 0 ≤ C₄)
    (hs : 0 < s) (hsS : s ≤ S) (hφ : 0 < φ) (hφ1 : φ ≤ 1) (hy : 0 ≤ y)
    (hF : F = s * (y - α * z))
    (hgrad1 : φ * c₁ + F * b = 0) (hgrad2 : φ * c₂ + F * g = 0)
    (hlap : φ * L + 2 * c₂ + F * Lφ ≤ 0) (htime : 0 ≤ Ft)
    (hdiff : -2 * c₁ + 2 * s / n * (y - z) ^ 2 - F / s ≤ L - Ft)
    (hb : b ^ 2 ≤ y * g) (hg : g ≤ C₁ * φ / R ^ 2) (hLφ : -(C₄ / R ^ 2) ≤ Lφ) :
    φ * F ≤ n * α ^ 2 / 2 + liYauAlgConst n α C₁ C₄ * S / R ^ 2 := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hα1 : 0 < α - 1 := by linarith
  have hα0 : 0 < α := by linarith
  have hconst := liYauAlgConst_nonneg n hα hC₁ hC₄
  have hS : 0 < S := lt_of_lt_of_le hs hsS
  have hR2 : 0 < R ^ 2 := by positivity
  rcases le_or_gt F 0 with hF0 | hFpos
  · have h1 : φ * F ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hφ.le hF0
    have h2 : 0 ≤ liYauAlgConst n α C₁ C₄ * S / R ^ 2 := by positivity
    have h3 : 0 ≤ (n : ℝ) * α ^ 2 / 2 := by positivity
    linarith
  obtain ⟨G, hG⟩ : ∃ G, G = φ * F := ⟨_, rfl⟩
  have hGpos : 0 < G := by rw [hG]; exact mul_pos hφ hFpos
  set ρ : ℝ := (R ^ 2)⁻¹ with hρdef
  have hρ : 0 < ρ := inv_pos.2 hR2
  have hg' : g ≤ C₁ * φ * ρ := by rw [div_eq_mul_inv] at hg; exact hg
  have hLφ' : -(C₄ * ρ) ≤ Lφ := by rw [div_eq_mul_inv] at hLφ; exact hLφ
  have key := liYau_key hN hs hφ hgrad1 hgrad2 hlap htime hdiff
  rw [← hG] at key
  set θ : ℝ := 4 * (α - 1) / (n * α ^ 2) with hθdef
  have hθ : 0 < θ := by positivity
  have hθeq : (n : ℝ) * α ^ 2 * θ = 4 * (α - 1) := by rw [hθdef]; field_simp
  have hθinv : C₁ / θ = C₁ * n * α ^ 2 / (4 * (α - 1)) := by rw [hθdef]; field_simp
  have young := liYau_young hθ hρ.le hy hφ.le hC₁ hb hg'
  have hsG : 0 ≤ s * G := (mul_pos hs hGpos).le
  have t1 : s * G * (-2 * b) ≤ s * G * (θ * φ * y + C₁ / θ * ρ) :=
    mul_le_mul_of_nonneg_left young hsG
  have t2 : 2 * s * F * g ≤ 2 * s * F * (C₁ * φ * ρ) :=
    mul_le_mul_of_nonneg_left hg' (by positivity)
  have t3 : s * G * (-(C₄ * ρ)) ≤ s * G * Lφ := mul_le_mul_of_nonneg_left hLφ' hsG
  have t4 : φ * G ≤ G := by nlinarith
  have e6 : 2 * s * F * (C₁ * φ * ρ) = 2 * s * G * C₁ * ρ := by rw [hG]; ring
  have tsum : φ * G - 2 * s * G * b + 2 * s * F * g - s * G * Lφ ≤
      G + s * G * (θ * φ * y + C₁ / θ * ρ) + 2 * s * G * C₁ * ρ + s * G * C₄ * ρ := by
    linarith [t1, t2, t3, t4, e6]
  have hW : α * (s * φ * (y - z)) = (α - 1) * s * φ * y + G := by rw [hG, hF]; ring
  have K3 : 2 * ((α - 1) * s * φ * y + G) ^ 2 ≤
      n * α ^ 2 * (G + s * G * (θ * φ * y + C₁ / θ * ρ) + 2 * s * G * C₁ * ρ + s * G * C₄ * ρ) := by
    have h1 : 2 * ((α - 1) * s * φ * y + G) ^ 2 = α ^ 2 * (2 * (s * φ * (y - z)) ^ 2) := by
      rw [← hW]; ring
    rw [h1]
    calc α ^ 2 * (2 * (s * φ * (y - z)) ^ 2)
        ≤ α ^ 2 * (n * (φ * G - 2 * s * G * b + 2 * s * F * g - s * G * Lφ)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ ≤ α ^ 2 * (n * (G + s * G * (θ * φ * y + C₁ / θ * ρ) + 2 * s * G * C₁ * ρ +
            s * G * C₄ * ρ)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left tsum hN.le) (by positivity)
      _ = _ := by ring
  have e5 : (n : ℝ) * α ^ 2 * θ * (s * G * φ * y) = 4 * (α - 1) * (s * G * φ * y) := by
    rw [hθeq]
  have K4 : 2 * G ^ 2 ≤ n * α ^ 2 * G * (1 + s * (C₁ / θ + 2 * C₁ + C₄) * ρ) := by
    linarith [K3, e5, sq_nonneg ((α - 1) * s * φ * y)]
  have K5 : 2 * G ≤ n * α ^ 2 * (1 + s * (C₁ / θ + 2 * C₁ + C₄) * ρ) := by
    refine le_of_mul_le_mul_left ?_ hGpos
    linarith [K4]
  have hKc : 0 ≤ C₁ / θ + 2 * C₁ + C₄ := by positivity
  have hsρ : s * (C₁ / θ + 2 * C₁ + C₄) * ρ ≤ S * (C₁ / θ + 2 * C₁ + C₄) * ρ := by
    have := mul_le_mul_of_nonneg_right hsS hKc
    exact mul_le_mul_of_nonneg_right this hρ.le
  have hconst_eq : liYauAlgConst n α C₁ C₄ =
      ((n : ℝ) * α ^ 2 / 2) * (C₁ / θ + 2 * C₁ + C₄) := by
    rw [hθinv]; rfl
  have hfin : φ * F = G := hG.symm
  have hdivρ : liYauAlgConst n α C₁ C₄ * S / R ^ 2 = liYauAlgConst n α C₁ C₄ * S * ρ := by
    rw [hρdef, div_eq_mul_inv]
  rw [hfin, hdivρ, hconst_eq]
  have hNa : 0 ≤ (n : ℝ) * α ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_left hsρ hNa]

end RicciGeometry
