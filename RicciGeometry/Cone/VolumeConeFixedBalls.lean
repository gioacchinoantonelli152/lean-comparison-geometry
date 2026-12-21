module

public import RicciGeometry.Cone.VolumeConeBalls

/-!
# Scaling identities for balls of cones, rescaled spaces and restricted isometries

Supporting infrastructure for the converse part of Theorem 16.18 at the fixed radius `1/16`
(p. 100):

* `MetricCone.dilate_dilate`, `MetricCone.dist_tip_dilate` — dilations of `C(Z)`;
* `pghEDist_eball_cone_scale` — `d_pGH(B_ρ(tip), B_ρ(0)) = ρ · d_pGH(B_1(tip), B_1(0))`;
* `pghEDist_eball_toRescaled` — `d_pGH(B_{sR}(x), B_{sR}(0)) = s · d_pGH` of the `R`-balls of
  `(X, s⁻¹ d)` and `ℝⁿ`;
* `EBall.restrictIsometryEquiv` — an isometry of unit balls fixing the centres restricts to the
  balls of radius `ρ ≤ 1`.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped ENNReal NNReal

universe u v

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

namespace MetricCone

variable {Z : Type u} [MetricSpace Z]

theorem dilate_dilate (c c' : ℝ≥0) (a : MetricCone Z) :
    dilate c (dilate c' a) = dilate (c * c') a := by
  induction a using Quotient.inductionOn with
  | h a =>
    rcases a with _ | ⟨t, z⟩
    · rfl
    · show Quotient.mk _ (some (c * (c' * t), z)) = Quotient.mk _ (some (c * c' * t, z))
      rw [mul_assoc]

theorem dilate_one (a : MetricCone Z) : dilate 1 a = a := by
  induction a using Quotient.inductionOn with
  | h a =>
    rcases a with _ | ⟨t, z⟩
    · rfl
    · show Quotient.mk _ (some (1 * t, z)) = Quotient.mk _ (some (t, z))
      rw [one_mul]

theorem dist_tip_dilate (c : ℝ≥0) (a : MetricCone Z) :
    dist (tip : MetricCone Z) (dilate c a) = c * dist tip a := by
  rw [← dist_dilate c tip a, dilate_tip]

end MetricCone

open MetricCone in
/-- **Scaling of cone balls**: `d_pGH(B_ρ(tip), B_ρ(0)) = ρ · d_pGH(B_1(tip), B_1(0))`. -/
theorem pghEDist_eball_cone_scale (Z : Type u) [MetricSpace Z] {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    pghEDist (EBall (tip : MetricCone Z) ρ) (EBall (0 : 𝔼 n) ρ) (EBall.center _ hρ)
      (EBall.center _ hρ) =
      ENNReal.ofReal ρ * pghEDist (EBall (tip : MetricCone Z) 1) (EBall (0 : 𝔼 n) 1)
        (EBall.center _ one_pos) (EBall.center _ one_pos) := by
  set c : ℝ≥0 := ⟨ρ, hρ.le⟩ with hc
  have hc0 : (c : ℝ) = ρ := rfl
  have hcinv : ((c⁻¹ : ℝ≥0) : ℝ) = ρ⁻¹ := by rw [NNReal.coe_inv, hc0]
  have hmem : ∀ a : EBall (tip : MetricCone Z) ρ,
      dilate c⁻¹ a.1 ∈ eball (tip : MetricCone Z) (ENNReal.ofReal 1) := by
    intro a
    have ha : dist (tip : MetricCone Z) a.1 < ρ := mem_eball_ofReal_iff.1 a.2
    rw [mem_eball_ofReal_iff, dist_tip_dilate, hcinv, inv_mul_lt_iff₀ hρ, mul_one]
    exact ha
  let φ : EBall (tip : MetricCone Z) ρ → EBall (tip : MetricCone Z) 1 :=
    fun a ↦ ⟨dilate c⁻¹ a.1, hmem a⟩
  have hmem' : ∀ v : EBall (0 : 𝔼 n) ρ, ρ⁻¹ • v.1 ∈ eball (0 : 𝔼 n) (ENNReal.ofReal 1) := by
    intro v
    have hv : dist (0 : 𝔼 n) v.1 < ρ := mem_eball_ofReal_iff.1 v.2
    rw [mem_eball_ofReal_iff, dist_zero_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hρ), inv_mul_lt_iff₀ hρ, mul_one]
    rwa [dist_zero_left] at hv
  let ψ : EBall (0 : 𝔼 n) ρ → EBall (0 : 𝔼 n) 1 := fun v ↦ ⟨ρ⁻¹ • v.1, hmem' v⟩
  have h := pghEDist_eq_of_scale hρ φ ?_ ?_ ψ ?_ ?_ (EBall.center _ hρ) (EBall.center _ hρ)
  · rw [h]
    congr 2
    exact Subtype.ext (show ρ⁻¹ • (0 : 𝔼 n) = 0 from smul_zero _)
  · intro b
    have hb : dist (tip : MetricCone Z) b.1 < 1 := mem_eball_ofReal_iff.1 b.2
    refine ⟨⟨dilate c b.1, ?_⟩, Subtype.ext ?_⟩
    · rw [mem_eball_ofReal_iff, dist_tip_dilate, hc0]
      nlinarith
    · show dilate c⁻¹ (dilate c b.1) = b.1
      have hcne : c ≠ 0 := (NNReal.coe_pos.1 (by rw [hc0]; exact hρ)).ne'
      rw [dilate_dilate, inv_mul_cancel₀ hcne, dilate_one]
  · intro a b
    rw [EBall.dist_eq, EBall.dist_eq]
    show dist a.1 b.1 = ρ * dist (dilate c⁻¹ a.1) (dilate c⁻¹ b.1)
    rw [dist_dilate, hcinv, ← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]
  · intro w
    have hw : dist (0 : 𝔼 n) w.1 < 1 := mem_eball_ofReal_iff.1 w.2
    refine ⟨⟨ρ • w.1, ?_⟩, Subtype.ext ?_⟩
    · rw [mem_eball_ofReal_iff, dist_zero_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
      rw [dist_zero_left] at hw
      nlinarith
    · show ρ⁻¹ • ρ • w.1 = w.1
      rw [smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  · intro a b
    rw [EBall.dist_eq, EBall.dist_eq]
    show dist a.1 b.1 = ρ * dist (ρ⁻¹ • a.1) (ρ⁻¹ • b.1)
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ), ← mul_assoc,
      mul_inv_cancel₀ hρ.ne', one_mul]

/-- Scaling of balls: `d_pGH(B_{sR}(x), B_{sR}(0)) = s · d_pGH` of the `R`-balls of `(X, s⁻¹ d)`
and `ℝⁿ`. -/
theorem pghEDist_eball_toRescaled {X : Type u} [MetricSpace X] (x : X) {s R : ℝ} (hs : 0 < s)
    (hR : 0 < R) (n : ℕ) :
    pghEDist (EBall x (s * R)) (EBall (0 : 𝔼 n) (s * R)) (EBall.center x (mul_pos hs hR))
      (EBall.center 0 (mul_pos hs hR)) =
      ENNReal.ofReal s * pghEDist (EBall (toRescaled s x) R) (EBall (0 : 𝔼 n) R)
        (EBall.center _ hR) (EBall.center _ hR) := by
  have hsR := mul_pos hs hR
  have hmem : ∀ a : EBall x (s * R), toRescaled s a.1 ∈ eball (toRescaled s x) (ENNReal.ofReal R) := by
    intro a
    have ha : dist x a.1 < s * R := mem_eball_ofReal_iff.1 a.2
    rw [mem_eball_ofReal_iff, dist_toRescaled hs, inv_mul_lt_iff₀ hs]
    exact ha
  let φ : EBall x (s * R) → EBall (toRescaled s x) R := fun a ↦ ⟨toRescaled s a.1, hmem a⟩
  have hmem' : ∀ v : EBall (0 : 𝔼 n) (s * R), s⁻¹ • v.1 ∈ eball (0 : 𝔼 n) (ENNReal.ofReal R) := by
    intro v
    have hv : dist (0 : 𝔼 n) v.1 < s * R := mem_eball_ofReal_iff.1 v.2
    rw [mem_eball_ofReal_iff, dist_zero_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hs), inv_mul_lt_iff₀ hs]
    rwa [dist_zero_left] at hv
  let ψ : EBall (0 : 𝔼 n) (s * R) → EBall (0 : 𝔼 n) R := fun v ↦ ⟨s⁻¹ • v.1, hmem' v⟩
  have h := pghEDist_eq_of_scale hs φ ?_ ?_ ψ ?_ ?_ (EBall.center x hsR) (EBall.center 0 hsR)
  · rw [h]
    congr 2
    exact Subtype.ext (by simp [ψ, EBall.center])
  · intro b
    have hb : dist (toRescaled s x) b.1 < R := mem_eball_ofReal_iff.1 b.2
    refine ⟨⟨ofRescaled b.1, ?_⟩, rfl⟩
    rw [mem_eball_ofReal_iff]
    have := dist_toRescaled hs x (ofRescaled b.1)
    rw [toRescaled_ofRescaled] at this
    rw [this, inv_mul_lt_iff₀ hs] at hb
    exact hb
  · intro a b
    rw [EBall.dist_eq, EBall.dist_eq]
    show dist a.1 b.1 = s * dist (toRescaled s a.1) (toRescaled s b.1)
    rw [dist_toRescaled hs, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  · intro w
    have hw : dist (0 : 𝔼 n) w.1 < R := mem_eball_ofReal_iff.1 w.2
    refine ⟨⟨s • w.1, ?_⟩, Subtype.ext ?_⟩
    · rw [mem_eball_ofReal_iff, dist_zero_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      rw [dist_zero_left] at hw
      nlinarith
    · show s⁻¹ • s • w.1 = w.1
      rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  · intro a b
    rw [EBall.dist_eq, EBall.dist_eq]
    show dist a.1 b.1 = s * dist (s⁻¹ • a.1) (s⁻¹ • b.1)
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs), ← mul_assoc,
      mul_inv_cancel₀ hs.ne', one_mul]

/-- `pghEDist_eball_toRescaled` with the radius `r = s R` given separately. -/
theorem pghEDist_eball_toRescaled' {X : Type u} [MetricSpace X] (x : X) {s R r : ℝ} (hs : 0 < s)
    (hR : 0 < R) (hr : 0 < r) (h : s * R = r) (n : ℕ) :
    pghEDist (EBall x r) (EBall (0 : 𝔼 n) r) (EBall.center x hr) (EBall.center 0 hr) =
      ENNReal.ofReal s * pghEDist (EBall (toRescaled s x) R) (EBall (0 : 𝔼 n) R)
        (EBall.center _ hR) (EBall.center _ hR) := by
  subst h
  exact pghEDist_eball_toRescaled x hs hR n

/-- An isometry `B_1(o) ≃ B_1(w)` sending the centre to the centre restricts to
`B_ρ(o) ≃ B_ρ(w)` for `0 < ρ ≤ 1`. -/
def EBall.restrictIsometryEquiv {Y : Type u} {W : Type v} [MetricSpace Y] [MetricSpace W]
    {o : Y} {w : W} (e : EBall o 1 ≃ᵢ EBall w 1)
    (he : e (EBall.center o one_pos) = EBall.center w one_pos) {ρ : ℝ} (hρ1 : ρ ≤ 1) :
    EBall o ρ ≃ᵢ EBall w ρ :=
  have hdist : ∀ a : EBall o 1, dist w (e a).1 = dist o a.1 := fun a ↦ by
    have := e.dist_eq (EBall.center o one_pos) a
    rwa [he, EBall.dist_eq, EBall.dist_eq] at this
  have hdist' : ∀ b : EBall w 1, dist o (e.symm b).1 = dist w b.1 := fun b ↦ by
    have := hdist (e.symm b)
    rw [e.apply_symm_apply] at this
    exact this.symm
  have h1 : ∀ a : EBall o ρ, a.1 ∈ eball o (ENNReal.ofReal 1) := fun a ↦
    mem_eball_ofReal_iff.2 ((mem_eball_ofReal_iff.1 a.2).trans_le hρ1)
  have h1' : ∀ b : EBall w ρ, b.1 ∈ eball w (ENNReal.ofReal 1) := fun b ↦
    mem_eball_ofReal_iff.2 ((mem_eball_ofReal_iff.1 b.2).trans_le hρ1)
  { toFun := fun a ↦ ⟨(e ⟨a.1, h1 a⟩).1, by
      rw [mem_eball_ofReal_iff]
      exact (hdist ⟨a.1, h1 a⟩).trans_lt (mem_eball_ofReal_iff.1 a.2)⟩
    invFun := fun b ↦ ⟨(e.symm ⟨b.1, h1' b⟩).1, by
      rw [mem_eball_ofReal_iff]
      exact (hdist' ⟨b.1, h1' b⟩).trans_lt (mem_eball_ofReal_iff.1 b.2)⟩
    left_inv := fun a ↦ by
      have h := congrArg Subtype.val (e.symm_apply_apply ⟨a.1, h1 a⟩)
      exact Subtype.ext h
    right_inv := fun b ↦ by
      have h := congrArg Subtype.val (e.apply_symm_apply ⟨b.1, h1' b⟩)
      exact Subtype.ext h
    isometry_toFun := fun a a' ↦ e.isometry ⟨a.1, h1 a⟩ ⟨a'.1, h1 a'⟩ }

end RicciGeometry
