module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The planar comparison lemma of Lemma 13.7 (pp. 76-77)

Lecture notes, Lemma 13.7, the concavity of `x ↦ d(x, bd C)` ("following Urs Lang"): the Euclidean
comparison configuration `p̄, x̄₀, x̄₁`, `q̄ = (1-λ) x̄₀ + λ x̄₁`, `e = (p̄ - q̄)/|p̄ - q̄|`, and the points
`ȳ_i(φ)` on the ray `x̄_i + s e`, `s ≥ 0`, with `∠_{p̄}(x̄_i, ȳ_i(φ)) = φ`.

Everything is stated in an arbitrary real inner product space `V` (the configuration is planar since
`q̄ - p̄ ∈ span (x̄₀ - p̄, x̄₁ - p̄)`; no dimension hypothesis is needed). Put `ℓ = |x̄_i - p̄|` and
`θ_i = ∠(x̄_i - p̄, e) = π - ∠_{p̄}(x̄_i, q̄) ∈ (0, π)`. By the law of sines, for `0 ≤ φ < θ_i`:

* `planeCmpS ℓ θ φ = ℓ sin φ / sin (θ - φ)` is `s_i(φ) = |x̄_i ȳ_i(φ)|`;
* `planeCmpR ℓ θ φ = ℓ sin θ / sin (θ - φ)` is `r_i(φ) = |p̄ ȳ_i(φ)|`.

Main results:
* `planeCmpS_nonneg`, `continuousOn_planeCmpS`, `continuousOn_planeCmpR`, `planeCmpR_pos`;
* `planeCmpS_sq` (law of cosines `s² = ℓ² + r² - 2 ℓ r cos φ`);
* `norm_planeCmp_point`, `angle_planeCmp_point`: the point `ȳ = x̄ + s e` has `|ȳ - p̄| = r` and
  `∠_{p̄}(x̄, ȳ) = φ`;
* `planeCmp_trapezoid`: if `ω₀ + γ̄ + ω₁ ≤ π` (`γ̄ = ∠_{p̄}(x̄₀, x̄₁)`) then
  `(1-λ) s₀(ω₀) + λ s₁(ω₁) ≤ |p̄ q̄|`.
-/

@[expose] public section

noncomputable section

namespace RicciGeometry

open InnerProductGeometry Real

section Scalar

/-- `s(φ) = |x̄ ȳ(φ)| = ℓ sin φ / sin (θ - φ)`. -/
def planeCmpS (ℓ θ φ : ℝ) : ℝ := ℓ * Real.sin φ / Real.sin (θ - φ)

/-- `r(φ) = |p̄ ȳ(φ)| = ℓ sin θ / sin (θ - φ)`. -/
def planeCmpR (ℓ θ φ : ℝ) : ℝ := ℓ * Real.sin θ / Real.sin (θ - φ)

lemma sin_sub_pos_of_lt {θ φ : ℝ} (hθ : θ < π) (hφ : 0 ≤ φ) (hφθ : φ < θ) :
    0 < Real.sin (θ - φ) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

lemma planeCmpS_nonneg {ℓ θ φ : ℝ} (hℓ : 0 ≤ ℓ) (hθ : θ < π) (hφ : 0 ≤ φ) (hφθ : φ < θ) :
    0 ≤ planeCmpS ℓ θ φ := by
  have h := sin_sub_pos_of_lt hθ hφ hφθ
  have : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ (by linarith)
  unfold planeCmpS; positivity

lemma planeCmpR_pos {ℓ θ φ : ℝ} (hℓ : 0 < ℓ) (hθ0 : 0 < θ) (hθ : θ < π) (hφ : 0 ≤ φ)
    (hφθ : φ < θ) : 0 < planeCmpR ℓ θ φ := by
  have h := sin_sub_pos_of_lt hθ hφ hφθ
  have : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ
  unfold planeCmpR; positivity

lemma continuousOn_planeCmpS (ℓ : ℝ) {θ : ℝ} (hθ : θ < π) :
    ContinuousOn (planeCmpS ℓ θ) (Set.Ico 0 θ) := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun φ hφ => ?_
  exact (sin_sub_pos_of_lt hθ hφ.1 hφ.2).ne'

lemma continuousOn_planeCmpR (ℓ : ℝ) {θ : ℝ} (hθ : θ < π) :
    ContinuousOn (planeCmpR ℓ θ) (Set.Ico 0 θ) := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun φ hφ => ?_
  exact (sin_sub_pos_of_lt hθ hφ.1 hφ.2).ne'

/-- Law of cosines for the triangle `p̄, x̄, ȳ(φ)`. -/
lemma planeCmpS_sq {ℓ θ φ : ℝ} (hθ : θ < π) (hφ : 0 ≤ φ) (hφθ : φ < θ) :
    planeCmpS ℓ θ φ ^ 2 =
      ℓ ^ 2 + planeCmpR ℓ θ φ ^ 2 - 2 * ℓ * planeCmpR ℓ θ φ * Real.cos φ := by
  have h := (sin_sub_pos_of_lt hθ hφ hφθ).ne'
  unfold planeCmpS planeCmpR
  have hθ' : θ = (θ - φ) + φ := by ring
  field_simp
  rw [hθ']
  simp only [Real.sin_add, add_sub_cancel_right]
  have h1 := Real.sin_sq_add_cos_sq φ
  have h2 := Real.sin_sq_add_cos_sq (θ - φ)
  linear_combination (-(ℓ ^ 2 * Real.sin φ ^ 2)) * h2 + ℓ ^ 2 * Real.sin (θ - φ) ^ 2 * h1

/-- `s(φ) = ℓ sin θ cot ψ - ℓ cos θ` for `ψ = θ - φ`. -/
lemma planeCmpS_eq_cot {ℓ θ φ : ℝ} (hψ : Real.sin (θ - φ) ≠ 0) :
    planeCmpS ℓ θ φ =
      ℓ * Real.sin θ * (Real.cos (θ - φ) / Real.sin (θ - φ)) - ℓ * Real.cos θ := by
  obtain ⟨ψ, rfl⟩ : ∃ ψ, φ = θ - ψ := ⟨θ - φ, by ring⟩
  simp only [sub_sub_cancel] at hψ ⊢
  unfold planeCmpS
  simp only [sub_sub_cancel]
  rw [Real.sin_sub]
  field_simp

end Scalar

section Vec

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The relation `ℓ + s cos θ = r cos φ` (projection of `ȳ - p̄` on `x̄ - p̄`). -/
lemma planeCmp_proj {ℓ θ φ : ℝ} (hθ : θ < π) (hφ : 0 ≤ φ) (hφθ : φ < θ) :
    ℓ + planeCmpS ℓ θ φ * Real.cos θ = planeCmpR ℓ θ φ * Real.cos φ := by
  have h := (sin_sub_pos_of_lt hθ hφ hφθ).ne'
  unfold planeCmpS planeCmpR
  have hs : Real.sin (θ - φ) = Real.sin θ * Real.cos φ - Real.cos θ * Real.sin φ :=
    Real.sin_sub θ φ
  field_simp
  rw [hs]
  ring

/-- The point `ȳ(φ) = x̄ + s(φ) e` of the comparison configuration (here `a = x̄ - p̄`, `e` a unit
vector with `∠(a, e) = θ`) satisfies `|ȳ - p̄| = r(φ)` and `∠_{p̄}(x̄, ȳ) = φ`. -/
theorem planeCmp_point {a e : V} (he : ‖e‖ = 1) (ha : a ≠ 0) (hθ0 : 0 < angle a e)
    (hθ : angle a e < π) {φ : ℝ} (hφ : 0 ≤ φ) (hφθ : φ < angle a e) :
    ‖a + planeCmpS ‖a‖ (angle a e) φ • e‖ = planeCmpR ‖a‖ (angle a e) φ ∧
      angle a (a + planeCmpS ‖a‖ (angle a e) φ • e) = φ := by
  have hℓ : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hR := planeCmpR_pos hℓ hθ0 hθ hφ hφθ
  have hS2 := planeCmpS_sq (ℓ := ‖a‖) hθ hφ hφθ
  have hpr := planeCmp_proj (ℓ := ‖a‖) hθ hφ hφθ
  have hin : inner ℝ a e = ‖a‖ * Real.cos (angle a e) := by
    have := cos_angle_mul_norm_mul_norm a e
    rw [he] at this; linarith
  have hnsq : ‖a + planeCmpS ‖a‖ (angle a e) φ • e‖ ^ 2 =
      planeCmpR ‖a‖ (angle a e) φ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, hin, he, Real.norm_eq_abs, mul_one,
      sq_abs]
    nlinarith [hS2, hpr]
  have hn : ‖a + planeCmpS ‖a‖ (angle a e) φ • e‖ = planeCmpR ‖a‖ (angle a e) φ :=
    (sq_eq_sq₀ (norm_nonneg _) hR.le).1 hnsq
  refine ⟨hn, ?_⟩
  have hdef : angle a (a + planeCmpS ‖a‖ (angle a e) φ • e) = Real.arccos
      (inner ℝ a (a + planeCmpS ‖a‖ (angle a e) φ • e) /
        (‖a‖ * ‖a + planeCmpS ‖a‖ (angle a e) φ • e‖)) := rfl
  rw [hdef, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hin, hn]
  have : (‖a‖ ^ 2 + planeCmpS ‖a‖ (angle a e) φ * (‖a‖ * Real.cos (angle a e))) /
      (‖a‖ * planeCmpR ‖a‖ (angle a e) φ) = Real.cos φ := by
    field_simp
    nlinarith [hpr]
  rw [this]
  exact Real.arccos_cos hφ (by linarith)

/-- Scalar core of the trapezoid inequality (cotangent bookkeeping). -/
theorem planeCmp_scalar {l Γ d X₀ X₁ ℓ₀ ℓ₁ θ₀ θ₁ ω₀ ω₁ : ℝ} (hl₀ : 0 < l) (hl₁ : l < 1)
    (hΓpos : 0 < Γ) (hdpos : 0 < d)
    (hc0 : Real.cos θ₀ * (ℓ₀ * d) = -X₀) (hc1 : Real.cos θ₁ * (ℓ₁ * d) = -X₁)
    (hs0 : Real.sin θ₀ * (ℓ₀ * d) = l * Γ) (hs1 : Real.sin θ₁ * (ℓ₁ * d) = (1 - l) * Γ)
    (hX : (1 - l) * X₀ + l * X₁ = d ^ 2)
    (hθ0lt : θ₀ < π) (hθ1lt : θ₁ < π) (hω₀ : 0 ≤ ω₀) (hω₀θ : ω₀ < θ₀)
    (hω₁ : 0 ≤ ω₁) (hω₁θ : ω₁ < θ₁) (hsumω : ω₀ + ω₁ ≤ θ₀ + θ₁ - π) :
    (1 - l) * planeCmpS ℓ₀ θ₀ ω₀ + l * planeCmpS ℓ₁ θ₁ ω₁ ≤ d := by
  have hψ0 := sin_sub_pos_of_lt hθ0lt hω₀ hω₀θ
  have hψ1 := sin_sub_pos_of_lt hθ1lt hω₁ hω₁θ
  have hsψ : Real.sin ((θ₀ - ω₀) + (θ₁ - ω₁)) ≤ 0 := by
    have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := (θ₀ - ω₀ + (θ₁ - ω₁)) - π)
      (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at h
    linarith
  have hT : Real.cos (θ₀ - ω₀) / Real.sin (θ₀ - ω₀) + Real.cos (θ₁ - ω₁) / Real.sin (θ₁ - ω₁)
      ≤ 0 := by
    rw [div_add_div _ _ hψ0.ne' hψ1.ne']
    refine div_nonpos_of_nonpos_of_nonneg ?_ (mul_pos hψ0 hψ1).le
    rw [Real.sin_add] at hsψ; linarith
  rw [planeCmpS_eq_cot hψ0.ne', planeCmpS_eq_cot hψ1.ne']
  have eu0 : ℓ₀ * Real.sin θ₀ = l * Γ / d := by
    field_simp; linarith [hs0]
  have eu1 : ℓ₁ * Real.sin θ₁ = (1 - l) * Γ / d := by
    field_simp; linarith [hs1]
  have ec0 : ℓ₀ * Real.cos θ₀ = -X₀ / d := by
    field_simp; linarith [hc0]
  have ec1 : ℓ₁ * Real.cos θ₁ = -X₁ / d := by
    field_simp; linarith [hc1]
  rw [eu0, eu1, ec0, ec1]
  set T := Real.cos (θ₀ - ω₀) / Real.sin (θ₀ - ω₀) + Real.cos (θ₁ - ω₁) / Real.sin (θ₁ - ω₁)
    with hTdef
  have key : (1 - l) * (l * Γ / d * (Real.cos (θ₀ - ω₀) / Real.sin (θ₀ - ω₀)) - -X₀ / d) +
      l * ((1 - l) * Γ / d * (Real.cos (θ₁ - ω₁) / Real.sin (θ₁ - ω₁)) - -X₁ / d) =
      l * (1 - l) * Γ / d * T + ((1 - l) * X₀ + l * X₁) / d := by
    rw [hTdef]; ring
  rw [key, hX]
  have : d ^ 2 / d = d := by field_simp
  rw [this]
  have hm : 0 ≤ l * (1 - l) * Γ / d := by positivity
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hm hT]


/-- Vector form of `planeCmp_trapezoid`: `a_i = x_i - p`, `w = q - p`. -/
theorem planeCmp_trapezoid_aux {a₀ a₁ w : V} {l : ℝ} (hl₀ : 0 < l) (hl₁ : l < 1)
    (hw : w = (1 - l) • a₀ + l • a₁) (hℓ0 : 0 < ‖a₀‖) (hℓ1 : 0 < ‖a₁‖)
    (hγ0 : 0 < angle a₀ a₁) (hγ1 : angle a₀ a₁ < π)
    {ω₀ ω₁ : ℝ} (hω₀ : 0 ≤ ω₀) (hω₀θ : ω₀ < angle a₀ (-w))
    (hω₁ : 0 ≤ ω₁) (hω₁θ : ω₁ < angle a₁ (-w))
    (hsum : ω₀ + angle a₀ a₁ + ω₁ ≤ π) :
    (1 - l) * planeCmpS ‖a₀‖ (angle a₀ (-w)) ω₀
      + l * planeCmpS ‖a₁‖ (angle a₁ (-w)) ω₁ ≤ ‖w‖ := by
  -- scalars
  obtain ⟨k, hkd⟩ : ∃ k, k = inner ℝ a₀ a₁ := ⟨_, rfl⟩
  have hww : ‖w‖ ^ 2 = (1 - l) ^ 2 * ‖a₀‖ ^ 2 + 2 * (1 - l) * l * k + l ^ 2 * ‖a₁‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [hw]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm a₀ a₁, ← hkd, conj_trivial]
    ring
  have hg0 : inner ℝ a₀ (-w) = -((1 - l) * ‖a₀‖ ^ 2 + l * k) := by
    rw [inner_neg_right, hw, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, ← hkd]
  have hg1 : inner ℝ a₁ (-w) = -((1 - l) * k + l * ‖a₁‖ ^ 2) := by
    rw [inner_neg_right, hw, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm a₀ a₁, ← hkd]
  have hG : 0 < ‖a₀‖ ^ 2 * ‖a₁‖ ^ 2 - k ^ 2 := by
    have h := sin_angle_mul_norm_mul_norm a₀ a₁
    have hpos : 0 < Real.sin (angle a₀ a₁) * (‖a₀‖ * ‖a₁‖) :=
      mul_pos (Real.sin_pos_of_pos_of_lt_pi hγ0 hγ1) (mul_pos hℓ0 hℓ1)
    rw [h] at hpos
    have := Real.sqrt_pos.1 hpos
    simp only [real_inner_self_eq_norm_sq, ← hkd] at this
    nlinarith [this]
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = Real.sqrt (‖a₀‖ ^ 2 * ‖a₁‖ ^ 2 - k ^ 2) := ⟨_, rfl⟩
  have hΓpos : 0 < Γ := by rw [hΓ]; exact Real.sqrt_pos.2 hG
  have hΓsq : Γ ^ 2 = ‖a₀‖ ^ 2 * ‖a₁‖ ^ 2 - k ^ 2 := by rw [hΓ]; exact Real.sq_sqrt hG.le
  obtain ⟨d, hd⟩ : ∃ d, d = ‖w‖ := ⟨_, rfl⟩
  rw [← hd] at hww ⊢
  have hdpos : 0 < d := by
    have h1 : ‖a₀‖ ^ 2 * d ^ 2 = ((1 - l) * ‖a₀‖ ^ 2 + l * k) ^ 2 + l ^ 2 * Γ ^ 2 := by
      rw [hww, hΓsq]; ring
    have h3 : 0 < l ^ 2 * Γ ^ 2 := mul_pos (pow_pos hl₀ 2) (pow_pos hΓpos 2)
    have h2 : 0 < ‖a₀‖ ^ 2 * d ^ 2 := by
      rw [h1]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) h3
    have hd0 : d ≠ 0 := by
      rintro rfl
      simp at h2
    rw [hd] at hd0 ⊢
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
  have hdn : ‖-w‖ = d := by rw [norm_neg, hd]
  obtain ⟨θ₀, hθ₀⟩ : ∃ t, t = angle a₀ (-w) := ⟨_, rfl⟩
  obtain ⟨θ₁, hθ₁⟩ : ∃ t, t = angle a₁ (-w) := ⟨_, rfl⟩
  rw [← hθ₀] at hω₀θ ⊢
  rw [← hθ₁] at hω₁θ ⊢
  set X₀ := (1 - l) * ‖a₀‖ ^ 2 + l * k with hX₀
  set X₁ := (1 - l) * k + l * ‖a₁‖ ^ 2 with hX₁
  have hLag0 : ‖a₀‖ ^ 2 * d ^ 2 - X₀ ^ 2 = (l * Γ) ^ 2 := by
    rw [hww, mul_pow, hΓsq, hX₀]; ring
  have hLag1 : ‖a₁‖ ^ 2 * d ^ 2 - X₁ ^ 2 = ((1 - l) * Γ) ^ 2 := by
    rw [hww, mul_pow, hΓsq, hX₁]; ring
  have hc0 : Real.cos θ₀ * (‖a₀‖ * d) = -X₀ := by
    rw [hθ₀, ← hdn, cos_angle_mul_norm_mul_norm, hg0]
  have hc1 : Real.cos θ₁ * (‖a₁‖ * d) = -X₁ := by
    rw [hθ₁, ← hdn, cos_angle_mul_norm_mul_norm, hg1]
  have hs0 : Real.sin θ₀ * (‖a₀‖ * d) = l * Γ := by
    rw [hθ₀, ← hdn, sin_angle_mul_norm_mul_norm, hg0]
    simp only [real_inner_self_eq_norm_sq, hdn]
    have : ‖a₀‖ ^ 2 * d ^ 2 - -X₀ * -X₀ = (l * Γ) ^ 2 := by rw [← hLag0]; ring
    rw [this]
    exact Real.sqrt_sq (mul_pos hl₀ hΓpos).le
  have hs1 : Real.sin θ₁ * (‖a₁‖ * d) = (1 - l) * Γ := by
    rw [hθ₁, ← hdn, sin_angle_mul_norm_mul_norm, hg1]
    simp only [real_inner_self_eq_norm_sq, hdn]
    have : ‖a₁‖ ^ 2 * d ^ 2 - -X₁ * -X₁ = ((1 - l) * Γ) ^ 2 := by rw [← hLag1]; ring
    rw [this]
    exact Real.sqrt_sq (mul_pos (sub_pos.2 hl₁) hΓpos).le
  have hl1' : 0 < 1 - l := sub_pos.2 hl₁
  have hℓd0 : 0 < ‖a₀‖ * d := mul_pos hℓ0 hdpos
  have hℓd1 : 0 < ‖a₁‖ * d := mul_pos hℓ1 hdpos
  have hsin0 : 0 < Real.sin θ₀ := by
    by_contra h; push Not at h
    have := mul_nonneg (neg_nonneg.2 h) hℓd0.le
    rw [neg_mul, hs0] at this
    linarith [mul_pos hl₀ hΓpos]
  have hsin1 : 0 < Real.sin θ₁ := by
    by_contra h; push Not at h
    have := mul_nonneg (neg_nonneg.2 h) hℓd1.le
    rw [neg_mul, hs1] at this
    linarith [mul_pos hl1' hΓpos]
  have hθ0lt : θ₀ < π := by
    rw [hθ₀]; refine lt_of_le_of_ne (angle_le_pi _ _) ?_
    intro h; rw [← hθ₀] at h; rw [h] at hsin0; simp at hsin0
  have hθ1lt : θ₁ < π := by
    rw [hθ₁]; refine lt_of_le_of_ne (angle_le_pi _ _) ?_
    intro h; rw [← hθ₁] at h; rw [h] at hsin1; simp at hsin1
  have hθ0pos : 0 < θ₀ := by
    rw [hθ₀]; refine lt_of_le_of_ne (angle_nonneg _ _) ?_
    intro h; rw [← hθ₀] at h; rw [← h] at hsin0; simp at hsin0
  have hθ1pos : 0 < θ₁ := by
    rw [hθ₁]; refine lt_of_le_of_ne (angle_nonneg _ _) ?_
    intro h; rw [← hθ₁] at h; rw [← h] at hsin1; simp at hsin1
  have hP : 0 < ‖a₀‖ * ‖a₁‖ * d ^ 2 := by positivity
  have hss : Real.sin (θ₀ + θ₁) * (‖a₀‖ * ‖a₁‖ * d ^ 2) = -(Γ * d ^ 2) := by
    have : Real.sin (θ₀ + θ₁) * (‖a₀‖ * ‖a₁‖ * d ^ 2) =
        (Real.sin θ₀ * (‖a₀‖ * d)) * (Real.cos θ₁ * (‖a₁‖ * d))
          + (Real.cos θ₀ * (‖a₀‖ * d)) * (Real.sin θ₁ * (‖a₁‖ * d)) := by
      rw [Real.sin_add]; ring
    rw [this, hs0, hc1, hc0, hs1, hww, hX₀, hX₁]; ring
  have hsneg : Real.sin (θ₀ + θ₁) < 0 := by
    by_contra h; push Not at h
    have := mul_nonneg h hP.le
    rw [hss] at this
    linarith [mul_pos hΓpos (pow_pos hdpos 2)]
  have hsumgt : π < θ₀ + θ₁ := by
    by_contra h; push Not at h
    have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ θ₀ + θ₁) h
    linarith
  have hcc : Real.cos (θ₀ + θ₁) * (‖a₀‖ * ‖a₁‖ * d ^ 2) = k * d ^ 2 := by
    have : Real.cos (θ₀ + θ₁) * (‖a₀‖ * ‖a₁‖ * d ^ 2) =
        (Real.cos θ₀ * (‖a₀‖ * d)) * (Real.cos θ₁ * (‖a₁‖ * d))
          - (Real.sin θ₀ * (‖a₀‖ * d)) * (Real.sin θ₁ * (‖a₁‖ * d)) := by
      rw [Real.cos_add]; ring
    rw [this, hs0, hc1, hc0, hs1, hww, hX₀, hX₁]
    linear_combination (-(l * (1 - l))) * hΓsq
  have hcγ : Real.cos (angle a₀ a₁) * (‖a₀‖ * ‖a₁‖) = k := by
    rw [cos_angle_mul_norm_mul_norm, hkd]
  have hcos : Real.cos (angle a₀ a₁) = Real.cos (2 * π - (θ₀ + θ₁)) := by
    rw [Real.cos_two_pi_sub]
    refine mul_right_cancel₀ hP.ne' ?_
    rw [hcc, ← hcγ]; ring
  have hγeq : angle a₀ a₁ = 2 * π - (θ₀ + θ₁) :=
    Real.injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩
      ⟨by linarith, by linarith⟩ hcos
  have hl1' : 0 < 1 - l := sub_pos.2 hl₁
  have hXe : (1 - l) * X₀ + l * X₁ = d ^ 2 := by rw [hww, hX₀, hX₁]; ring
  refine planeCmp_scalar hl₀ hl₁ hΓpos hdpos hc0 hc1 hs0 hs1 hXe hθ0lt hθ1lt hω₀ hω₀θ
    hω₁ hω₁θ ?_
  rw [hγeq] at hsum
  linarith

/-- The trapezoid inequality of Lemma 13.7 (p. 77). For `q = (1-λ) x₀ + λ x₁`, `0 < λ < 1`, and `p`
off the line `x₀ x₁`, with `θ_i = ∠(x_i - p, p - q)` and `0 ≤ ω_i < θ_i`: if
`ω₀ + ∠_p(x₀, x₁) + ω₁ ≤ π`, then `(1-λ) s₀(ω₀) + λ s₁(ω₁) ≤ |p q|`. -/
theorem planeCmp_trapezoid {p x₀ x₁ q : V} {l : ℝ} (hl₀ : 0 < l) (hl₁ : l < 1)
    (hq : q = (1 - l) • x₀ + l • x₁) (hcol : ¬ Collinear ℝ {x₀, p, x₁})
    {ω₀ ω₁ : ℝ} (hω₀ : 0 ≤ ω₀) (hω₀θ : ω₀ < angle (x₀ - p) (p - q))
    (hω₁ : 0 ≤ ω₁) (hω₁θ : ω₁ < angle (x₁ - p) (p - q))
    (hsum : ω₀ + angle (x₀ - p) (x₁ - p) + ω₁ ≤ π) :
    (1 - l) * planeCmpS ‖x₀ - p‖ (angle (x₀ - p) (p - q)) ω₀
      + l * planeCmpS ‖x₁ - p‖ (angle (x₁ - p) (p - q)) ω₁ ≤ ‖q - p‖ := by
  have hne0 : x₀ ≠ p := ne₁₂_of_not_collinear hcol
  have hne1 : x₁ ≠ p := (ne₂₃_of_not_collinear hcol).symm
  have hγ0 := EuclideanGeometry.angle_pos_of_not_collinear hcol
  have hγ1 := EuclideanGeometry.angle_lt_pi_of_not_collinear hcol
  simp only [EuclideanGeometry.angle, vsub_eq_sub] at hγ0 hγ1
  have hw : q - p = (1 - l) • (x₀ - p) + l • (x₁ - p) := by rw [hq]; module
  have hy : p - q = -(q - p) := by abel
  rw [hy] at hω₀θ hω₁θ ⊢
  exact planeCmp_trapezoid_aux hl₀ hl₁ hw (norm_pos_iff.2 (sub_ne_zero.2 hne0))
    (norm_pos_iff.2 (sub_ne_zero.2 hne1)) hγ0 hγ1 hω₀ hω₀θ hω₁ hω₁θ hsum

end Vec

end RicciGeometry
