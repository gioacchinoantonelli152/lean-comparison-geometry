module

public import RicciGeometry.GromovHausdorff.LimitProduct
public import RicciGeometry.GromovHausdorff.Line

/-!
# Lines and splittings in `ℓ²` products

* `exists_isLine_snd`: if `γ : ℝ → V × W` (`ℓ²` product) is a line whose `W`-component is not
  constant, then `W` contains a line through `(γ 0).2`. The equality case of the `ℓ²` triangle
  inequality shows that the `W`-component has constant speed `c > 0`; the line is
  `t ↦ (γ (t / c)).2`.
* `isometryEquiv_withLp_subsingleton`: `𝔼 k × W ≃ᵢ 𝔼 k` if `W` is a point.
* `exists_isometryEquiv_withLp_euclidean`: the `𝔼 k` analogue of
  `exists_isometryEquiv_withLp_real`; the residual factor lives in the universe of `X`.
* `exists_isometryEquiv_withLp_apply_eq`: base-point normalization.
-/

@[expose] public section

noncomputable section

open Set Metric
open IntermediateCurvature

universe u v w

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### F2: equality case of the `ℓ²` triangle inequality -/

/-- Real-number core: a point `γ t` between `γ s` and `γ r` on a geodesic of an `ℓ²` product has
proportional components. Here `(x₁, y₁)`, `(x₂, y₂)`, `(a, f)` are the component distances of the
two pieces and of the whole, with `ℓ²` norms `l₁`, `l₂`, `l₁ + l₂`. -/
theorem l2_triple {x₁ y₁ x₂ y₂ a f l₁ l₂ : ℝ} (hy₁ : 0 ≤ y₁)
    (hy₂ : 0 ≤ y₂) (ha : 0 ≤ a) (hf : 0 ≤ f) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (h₁ : x₁ ^ 2 + y₁ ^ 2 = l₁ ^ 2) (h₂ : x₂ ^ 2 + y₂ ^ 2 = l₂ ^ 2)
    (h₃ : a ^ 2 + f ^ 2 = (l₁ + l₂) ^ 2) (hax : a ≤ x₁ + x₂) (hfy : f ≤ y₁ + y₂) :
    f = y₁ + y₂ ∧ y₁ * l₂ = y₂ * l₁ := by
  have ha2 : a ^ 2 ≤ (x₁ + x₂) ^ 2 := pow_le_pow_left₀ ha hax 2
  have hf2 : f ^ 2 ≤ (y₁ + y₂) ^ 2 := pow_le_pow_left₀ hf hfy 2
  have hS : (x₁ * l₂ - x₂ * l₁) ^ 2 + (y₁ * l₂ - y₂ * l₁) ^ 2 ≤ 0 := by
    have : (x₁ * l₂ - x₂ * l₁) ^ 2 + (y₁ * l₂ - y₂ * l₁) ^ 2 =
        2 * l₁ ^ 2 * l₂ ^ 2 - 2 * l₁ * l₂ * (x₁ * x₂ + y₁ * y₂) := by
      have e : (x₁ * l₂ - x₂ * l₁) ^ 2 + (y₁ * l₂ - y₂ * l₁) ^ 2 =
          (x₁ ^ 2 + y₁ ^ 2) * l₂ ^ 2 + (x₂ ^ 2 + y₂ ^ 2) * l₁ ^ 2
            - 2 * l₁ * l₂ * (x₁ * x₂ + y₁ * y₂) := by ring
      rw [e, h₁, h₂]; ring
    rw [this]
    have hc : l₁ * l₂ ≤ x₁ * x₂ + y₁ * y₂ := by nlinarith
    nlinarith [mul_pos hl₁ hl₂]
  have hx0 : (x₁ * l₂ - x₂ * l₁) ^ 2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg (y₁ * l₂ - y₂ * l₁)]) (sq_nonneg _)
  have hy0 : (y₁ * l₂ - y₂ * l₁) ^ 2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg (x₁ * l₂ - x₂ * l₁)]) (sq_nonneg _)
  have hx : x₁ * l₂ - x₂ * l₁ = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 hx0
  have hy : y₁ * l₂ = y₂ * l₁ := by
    have := pow_eq_zero_iff (two_ne_zero) |>.1 hy0
    linarith
  refine ⟨?_, hy⟩
  have hx' : x₁ * l₂ = x₂ * l₁ := by linarith
  have hsum : (x₁ + x₂) ^ 2 + (y₁ + y₂) ^ 2 = (l₁ + l₂) ^ 2 := by
    have : l₁ ^ 2 * ((x₁ + x₂) ^ 2 + (y₁ + y₂) ^ 2) = l₁ ^ 2 * (l₁ + l₂) ^ 2 := by
      have e : l₁ ^ 2 * ((x₁ + x₂) ^ 2 + (y₁ + y₂) ^ 2) =
          (x₁ * l₁ + x₂ * l₁) ^ 2 + (y₁ * l₁ + y₂ * l₁) ^ 2 := by ring
      rw [e, ← hx', ← hy]
      have e2 : (x₁ * l₁ + x₁ * l₂) ^ 2 + (y₁ * l₁ + y₁ * l₂) ^ 2 =
          (x₁ ^ 2 + y₁ ^ 2) * (l₁ + l₂) ^ 2 := by ring
      rw [e2, h₁]
    exact mul_left_cancel₀ (by positivity) this
  have : f ^ 2 = (y₁ + y₂) ^ 2 := by nlinarith
  exact (pow_left_inj₀ hf (by positivity) two_ne_zero).1 this

variable {V : Type u} {W : Type v} [PseudoMetricSpace V] [MetricSpace W]

/-- Distance in an `ℓ²` product in squared form. -/
theorem withLp_dist_sq (p q : WithLp 2 (V × W)) :
    dist p q ^ 2 = dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2 := by
  rw [WithLp.prod_dist_eq_add (p := 2) (by norm_num), ENNReal.toReal_ofNat,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num [Real.rpow_two]

section Line

variable {γ : ℝ → WithLp 2 (V × W)} (hγ : IsLine γ)
include hγ

private theorem line_sq (p q : ℝ) :
    dist (γ p).fst (γ q).fst ^ 2 + dist (γ p).snd (γ q).snd ^ 2 = (p - q) ^ 2 := by
  rw [← withLp_dist_sq, hγ, sq_abs]

private theorem line_triple {s t r : ℝ} (hst : s < t) (htr : t < r) :
    dist (γ s).snd (γ t).snd * (r - t) = dist (γ t).snd (γ r).snd * (t - s) ∧
      dist (γ s).snd (γ r).snd = dist (γ s).snd (γ t).snd + dist (γ t).snd (γ r).snd := by
  have h1 := line_sq hγ s t
  have h2 := line_sq hγ t r
  have h3 := line_sq hγ s r
  have := l2_triple (x₁ := dist (γ s).fst (γ t).fst) (y₁ := dist (γ s).snd (γ t).snd)
    (x₂ := dist (γ t).fst (γ r).fst) (y₂ := dist (γ t).snd (γ r).snd)
    (a := dist (γ s).fst (γ r).fst) (f := dist (γ s).snd (γ r).snd) (l₁ := t - s) (l₂ := r - t)
    dist_nonneg dist_nonneg dist_nonneg dist_nonneg (by linarith)
    (by linarith) (by rw [h1]; ring) (by rw [h2]; ring) (by rw [h3]; ring)
    (dist_triangle _ _ _) (dist_triangle _ _ _)
  exact ⟨by linarith [this.2], this.1⟩

private theorem line_sub {m p q M : ℝ} (hmp : m ≤ p) (hpq : p < q) (hqM : q ≤ M) :
    dist (γ p).snd (γ q).snd * (M - m) = dist (γ m).snd (γ M).snd * (q - p) := by
  have R1 : dist (γ p).snd (γ q).snd * (M - p) = dist (γ p).snd (γ M).snd * (q - p) := by
    rcases hqM.eq_or_lt with h | h
    · subst h; ring
    · obtain ⟨a, b⟩ := line_triple hγ hpq h
      rw [b]; linear_combination a
  have R2 : dist (γ p).snd (γ M).snd * (M - m) = dist (γ m).snd (γ M).snd * (M - p) := by
    rcases hmp.eq_or_lt with h | h
    · subst h; ring
    · obtain ⟨a, b⟩ := line_triple hγ h (hpq.trans_le hqM)
      rw [b]; linear_combination (-1 : ℝ) * a
  have hMp : 0 < M - p := by linarith
  refine mul_right_cancel₀ hMp.ne' ?_
  linear_combination (M - m) * R1 + (q - p) * R2

/-- **Lines in `ℓ²` products project to lines.** If `γ : ℝ → V × W` is a line
in the `ℓ²` product and its `W`-component is not constant, then `W` contains a line `σ` with
`σ 0 = (γ 0).2`. -/
theorem exists_isLine_snd (h : ∃ s t, (γ s).snd ≠ (γ t).snd) :
    ∃ σ : ℝ → W, IsLine σ ∧ σ 0 = (γ 0).snd := by
  obtain ⟨s, t, hst⟩ := h
  obtain ⟨s₀, t₀, hlt, hne⟩ : ∃ s₀ t₀, s₀ < t₀ ∧ (γ s₀).snd ≠ (γ t₀).snd := by
    rcases lt_trichotomy s t with h | h | h
    · exact ⟨s, t, h, hst⟩
    · exact absurd (by rw [h]) hst
    · exact ⟨t, s, h, hst.symm⟩
  set g : ℝ → ℝ → ℝ := fun p q ↦ dist (γ p).snd (γ q).snd with hg
  have hgpos : 0 < g s₀ t₀ := dist_pos.2 hne
  set c := g s₀ t₀ / (t₀ - s₀) with hc
  have hc0 : 0 < c := div_pos hgpos (by linarith)
  have key : ∀ p q, p < q → g p q = c * (q - p) := by
    intro p q hpq
    have hm := line_sub hγ (m := min p s₀) (M := max q t₀) (min_le_left _ _) hpq
      (le_max_left _ _)
    have hm₀ := line_sub hγ (m := min p s₀) (M := max q t₀) (min_le_right _ _) hlt
      (le_max_right _ _)
    have hMm : 0 < max q t₀ - min p s₀ := by
      have := min_le_left p s₀; have := le_max_left q t₀; linarith
    have hts : 0 < t₀ - s₀ := by linarith
    simp only [hg] at hm hm₀ ⊢
    rw [hc]
    field_simp
    refine mul_right_cancel₀ hMm.ne' ?_
    linear_combination (t₀ - s₀) * hm - (q - p) * hm₀
  have key' : ∀ p q, g p q = c * |p - q| := by
    intro p q
    rcases lt_trichotomy p q with h | h | h
    · rw [key p q h, abs_of_neg (by linarith)]; ring
    · subst h; simp [hg]
    · have : g p q = g q p := dist_comm _ _
      rw [this, key q p h, abs_of_pos (by linarith)]
  refine ⟨fun t ↦ (γ (t / c)).snd, fun p q ↦ ?_, by simp⟩
  have := key' (p / c) (q / c)
  simp only [hg] at this
  show dist (γ (p / c)).snd (γ (q / c)).snd = _
  rw [this, ← sub_div, abs_div, abs_of_pos hc0]
  field_simp

end Line

/-! ### F3: splitting bookkeeping -/

variable {X : Type v} [MetricSpace X]

/-- `𝔼 k × W ≃ᵢ 𝔼 k` when `W` is a single point. -/
def isometryEquiv_withLp_subsingleton (k : ℕ) {W : Type w} [MetricSpace W] [Subsingleton W]
    [Nonempty W] : WithLp 2 ((𝔼 k) × W) ≃ᵢ 𝔼 k where
  toFun p := p.fst
  invFun v := WithLp.toLp 2 (v, Classical.arbitrary W)
  left_inv p := by
    have : p.snd = Classical.arbitrary W := Subsingleton.elim _ _
    rw [← this]; rfl
  right_inv v := rfl
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    have h := withLp_dist_sq p q
    have h0 : dist p.snd q.snd = 0 := dist_eq_zero.2 (Subsingleton.elim _ _)
    rw [h0] at h
    have := dist_nonneg (x := p) (y := q)
    have := dist_nonneg (x := p.fst) (y := q.fst)
    nlinarith [sq_nonneg (dist p q - dist p.fst q.fst), sq_nonneg (dist p q + dist p.fst q.fst)]

/-- **The `𝔼 k` factor with the residual factor in the universe of `X`** (the
`𝔼 k` version of `exists_isometryEquiv_withLp_real`). -/
theorem exists_isometryEquiv_withLp_euclidean {k : ℕ} {W : Type w} [MetricSpace W]
    (e : X ≃ᵢ WithLp 2 ((𝔼 k) × W)) :
    ∃ (Y : Type v) (_ : MetricSpace Y), Nonempty (W ≃ᵢ Y) ∧
      Nonempty (X ≃ᵢ WithLp 2 ((𝔼 k) × Y)) := by
  set ι : W → X := fun z ↦ e.symm (WithLp.toLp 2 (0, z)) with hι
  have hιi : Isometry ι := Isometry.of_dist_eq fun z z' ↦ by
    simp only [hι, e.symm.dist_eq]
    exact dist_toLp_same_fst _ _ _
  let eW : W ≃ᵢ range ι := hιi.isometryEquivOnRange
  exact ⟨range ι, inferInstance, ⟨eW⟩,
    ⟨e.trans (IsometryEquiv.withLpProdCongr 2 (IsometryEquiv.refl _) eW)⟩⟩

/-- **Base-point normalization.** An isometry `X ≃ᵢ 𝔼 k × W` can be chosen to
send a given point `x` to `(0, (e x).2)` (translate the Euclidean factor). -/
theorem exists_isometryEquiv_withLp_apply_eq {k : ℕ} {W : Type w} [MetricSpace W]
    (e : X ≃ᵢ WithLp 2 ((𝔼 k) × W)) (x : X) :
    ∃ e' : X ≃ᵢ WithLp 2 ((𝔼 k) × W), e' x = WithLp.toLp 2 (0, (e x).snd) :=
  ⟨e.trans (IsometryEquiv.withLpProdCongr 2 (IsometryEquiv.subRight (e x).fst)
    (IsometryEquiv.refl W)), by
    simp only [IsometryEquiv.trans_apply]
    exact WithLp.ofLp_injective 2 (Prod.ext (by simp [IsometryEquiv.withLpProdCongr]) rfl)⟩

end RicciGeometry
