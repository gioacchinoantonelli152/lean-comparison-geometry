/-
Copyright (c) 2026 Gioacchino Antonelli.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Pointwise operator-norm estimates for a scalar times a vector-valued C² map.
Both mixed second-derivative terms are retained. -/

public section
open scoped ContDiff

namespace ReifenbergCheegerColding

/-- The first product estimate needs only differentiability at the point. -/
theorem norm_fderiv_scalar_product_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : E → ℝ) (u : E → F) (x : E) (a b p q : ℝ)
    (hφ : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u x)
    (ha : ‖φ x‖ ≤ a) (hb : ‖fderiv ℝ φ x‖ ≤ b)
    (hp : ‖u x‖ ≤ p) (hq : ‖fderiv ℝ u x‖ ≤ q) :
    ‖fderiv ℝ (fun y => φ y • u y) x‖ ≤ b * p + a * q := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  rw [fderiv_fun_smul hφ hu]
  calc
    ‖φ x • fderiv ℝ u x + (fderiv ℝ φ x).smulRight (u x)‖ ≤
        ‖φ x • fderiv ℝ u x‖ + ‖(fderiv ℝ φ x).smulRight (u x)‖ :=
      norm_add_le _ _
    _ = ‖φ x‖ * ‖fderiv ℝ u x‖ + ‖fderiv ℝ φ x‖ * ‖u x‖ := by
      rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
    _ ≤ a * q + b * p := add_le_add
      (mul_le_mul ha hq (norm_nonneg _) ha0)
      (mul_le_mul hb hp (norm_nonneg _) hb0)
    _ = b * p + a * q := by ring

private theorem norm_fderiv_bilinear_of_norm_le_one
    {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : F →L[ℝ] G →L[ℝ] H) (hL : ‖L‖ ≤ 1)
    (f : E → F) (g : E → G) (x : E)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ‖fderiv ℝ (fun y => L (f y) (g y)) x‖ ≤
      ‖f x‖ * ‖fderiv ℝ g x‖ + ‖fderiv ℝ f x‖ * ‖g x‖ := by
  let := ContinuousLinearMap.hasOpNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := F)
    (F := (E →L[ℝ] G) →L[ℝ] E →L[ℝ] H) (σ₁₂ := RingHom.id ℝ)
  let := ContinuousLinearMap.hasOpNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E →L[ℝ] F)
    (F := G →L[ℝ] E →L[ℝ] H) (σ₁₂ := RingHom.id ℝ)
  have hR : ‖L.precompR E‖ ≤ 1 :=
    (ContinuousLinearMap.norm_precompR_le E L).trans hL
  have hS : ‖L.precompL E‖ ≤ 1 :=
    (ContinuousLinearMap.norm_precompL_le E L).trans hL
  have hright : ‖L.precompR E (f x) (fderiv ℝ g x)‖ ≤
      ‖f x‖ * ‖fderiv ℝ g x‖ := by
    calc
      _ ≤ ‖L.precompR E‖ * ‖f x‖ * ‖fderiv ℝ g x‖ :=
        (L.precompR E).le_opNorm₂ _ _
      _ ≤ 1 * ‖f x‖ * ‖fderiv ℝ g x‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hR (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by rw [one_mul]
  have hleft : ‖L.precompL E (fderiv ℝ f x) (g x)‖ ≤
      ‖fderiv ℝ f x‖ * ‖g x‖ := by
    calc
      _ ≤ ‖L.precompL E‖ * ‖fderiv ℝ f x‖ * ‖g x‖ :=
        (L.precompL E).le_opNorm₂ _ _
      _ ≤ 1 * ‖fderiv ℝ f x‖ * ‖g x‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hS (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by rw [one_mul]
  rw [L.fderiv_of_bilinear hf hg]
  exact (norm_add_le _ _).trans (add_le_add hright hleft)

open scoped Topology

/-- Local C² scalar-product bounds. Smoothness is required only at x; the
first derivative identity is proved on a neighborhood before differentiating. -/
theorem norm_fderiv_and_second_fderiv_scalar_product_le_of_contDiffAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : E → ℝ) (u : E → F) (x : E) (a b c p q r : ℝ)
    (hφ : ContDiffAt ℝ 2 φ x) (hu : ContDiffAt ℝ 2 u x)
    (ha : ‖φ x‖ ≤ a) (hb : ‖fderiv ℝ φ x‖ ≤ b)
    (hc : ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ c)
    (hp : ‖u x‖ ≤ p) (hq : ‖fderiv ℝ u x‖ ≤ q)
    (hr : ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ r) :
    ‖fderiv ℝ (fun y => φ y • u y) x‖ ≤ b * p + a * q ∧
    ‖fderiv ℝ (fderiv ℝ (fun y => φ y • u y)) x‖ ≤
      c * p + 2 * b * q + a * r := by
  let := ContinuousLinearMap.hasOpNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E →L[ℝ] ℝ)
    (F := F →L[ℝ] E →L[ℝ] F) (σ₁₂ := RingHom.id ℝ)
  have hφd : DifferentiableAt ℝ φ x := hφ.differentiableAt (by norm_num)
  have hud : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hDφ : ContDiffAt ℝ 1 (fderiv ℝ φ) x := hφ.fderiv_right (by norm_num)
  have hDu : ContDiffAt ℝ 1 (fderiv ℝ u) x := hu.fderiv_right (by norm_num)
  have hDφd : DifferentiableAt ℝ (fderiv ℝ φ) x := hDφ.differentiableAt (by norm_num)
  have hDud : DifferentiableAt ℝ (fderiv ℝ u) x := hDu.differentiableAt (by norm_num)
  refine ⟨norm_fderiv_scalar_product_le φ u x a b p q hφd hud
    ha hb hp hq, ?_⟩
  let A : E → E →L[ℝ] F := fun y => φ y • fderiv ℝ u y
  let B : E → E →L[ℝ] F := fun y => (fderiv ℝ φ y).smulRight (u y)
  let L := ContinuousLinearMap.smulRightL ℝ E F
  have hBformula : (fun y => L (fderiv ℝ φ y) (u y)) = B := by
    funext y
    ext z
    rfl
  have hAd : DifferentiableAt ℝ A x := hφd.smul hDud
  have hBd : DifferentiableAt ℝ B x := by
    rw [← hBformula]
    exact (L.hasFDerivAt_of_bilinear hDφd.hasFDerivAt
      hud.hasFDerivAt).differentiableAt
  have hAest : ‖fderiv ℝ A x‖ ≤ b * q + a * r :=
    norm_fderiv_scalar_product_le φ (fderiv ℝ u) x a b q r
      hφd hDud ha hb hq hr
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_smulRightL_le
  have hBest : ‖fderiv ℝ B x‖ ≤ b * q + c * p := by
    have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
    have hc0 : 0 ≤ c := (norm_nonneg (fderiv ℝ (fderiv ℝ φ) x)).trans hc
    rw [← hBformula]
    exact (norm_fderiv_bilinear_of_norm_le_one L hL
      (fderiv ℝ φ) u x hDφd hud).trans
      (add_le_add (mul_le_mul hb hq (norm_nonneg _) hb0)
        (mul_le_mul hc hp (norm_nonneg _) hc0))
  have hfirst : fderiv ℝ (fun y => φ y • u y) =ᶠ[𝓝 x]
      (fun y => A y + B y) := by
    exact ((hφ.eventually (by simp)).and (hu.eventually (by simp))).mono
      (fun y hy => fderiv_fun_smul
        (hy.1.differentiableAt (by norm_num)) (hy.2.differentiableAt (by norm_num)))
  rw [hfirst.fderiv_eq, fderiv_fun_add hAd hBd]
  calc
    ‖fderiv ℝ A x + fderiv ℝ B x‖ ≤ ‖fderiv ℝ A x‖ + ‖fderiv ℝ B x‖ :=
      norm_add_le (fderiv ℝ A x) (fderiv ℝ B x)
    _ ≤ (b * q + a * r) + (b * q + c * p) := add_le_add hAest hBest
    _ = c * p + 2 * b * q + a * r := by ring


end ReifenbergCheegerColding
