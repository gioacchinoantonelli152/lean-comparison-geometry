module

public import IntermediateCurvature.Analysis.ChengYauCalculus
public import IntermediateCurvature.Analysis.ChengYauCutoff
public import IntermediateCurvature.Metric.LengthSpaceRiemannian

/-!
# The Cheng–Yau gradient estimate (P6), conditional on barrier Laplacian comparison

**Input (`LaplacianComparisonBarrier n M`, a named hypothesis, to be discharged by CY5):** under
`Ric ≥ -λ`, the distance `d_p = d(p, ·)` satisfies at every `x ≠ p` (finite distance), for every
`η > 0`, the Calabi barrier form of the Laplacian comparison: there is `β`, `C²` at `x`, with
`β ≥ d_p` near `x`, `β x = d_p x`, `|∇β(x)| ≤ 1` and `Δβ(x) ≤ (n-1)/d_p(x) + √((n-1)λ) + η`.

**Main results (conditional, in `Analysis/ChengYauEstimate.lean`):**
* `chengYau_of_laplacianComparisonBarrier`: for `v > 0` harmonic and smooth on `B_R(p)`,
  `Ric ≥ -λ`, `λ ≥ 0`: `|∇v|² ≤ cyConst n (λR²) / R² · v²` on `B_{R/2}(p)`.
* `norm_rgrad_le_of_laplacianComparisonBarrier`: the downstream form — `u` harmonic and smooth on
  `B_{4r}(x)`, `|u| ≤ L r` there, `Ric ≥ -ε/r²`, `0 ≤ ε ≤ 1`: `|∇u| ≤ cyGradConst n L` on
  `B_{2r}(x)`.

The proof is the Kato-free Cheng–Yau argument: `f = log v`, `Q = |∇f|²`, `Δf = -Q`,
`ΔQ ≥ (2/n)Q² - 2⟪∇f, ∇Q⟫ - 2λQ` (`rlap_inner_rgrad_self_ge`), the cutoff
`φ = ψ(d_p / R)` (`cyCutR`), and the maximum principle (`rgrad_eq_zero_of_isLocalMax`,
`rlap_nonpos_of_isLocalMax`) for `φQ` at a maximum point on `closedBall(p, 3R/4)`; at points with
`d_p ≥ R/2` the cutoff is replaced by `ψ(β / R) ≤ φ` (Calabi's trick).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter VectorField Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

/-! ### Constants (universe-free) -/

/-- `c₁ = 4 B²`: `|∇φ|² ≤ c₁ φ / R²`. -/
def cyC1 : ℝ := 4 * cyB ^ 2

/-- `c₄ = 2B(3n + μ + 1)`: `Δφ ≥ -c₄ / R²` (`μ = λ R²`). -/
def cyC4 (n : ℕ) (μ : ℝ) : ℝ := 2 * cyB * (3 * n + μ + 1)

/-- The Cheng–Yau constant: `|∇ log v|² ≤ cyConst n (λR²) / R²` on `B_{R/2}`. -/
def cyConst (n : ℕ) (μ : ℝ) : ℝ := n * (n * cyC1 + 2 * cyC1 + cyC4 n μ + 2 * μ)

/-- The gradient constant of the downstream form. -/
def cyGradConst (n : ℕ) (L : ℝ) : ℝ := (2 * L + 1) * √(cyConst n 4) / 2

lemma cyC1_nonneg : 0 ≤ cyC1 := by unfold cyC1; positivity

lemma cyC4_nonneg (n : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) : 0 ≤ cyC4 n μ := by
  unfold cyC4; have := cyB_nonneg; positivity

lemma cyConst_nonneg (n : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) : 0 ≤ cyConst n μ := by
  unfold cyConst; have := cyC1_nonneg; have := cyC4_nonneg n hμ; positivity

lemma cyConst_mono (n : ℕ) {μ μ' : ℝ} (h : μ ≤ μ') : cyConst n μ ≤ cyConst n μ' := by
  unfold cyConst cyC4
  have := cyB_nonneg
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  gcongr

/-! ### Scalar algebra at the maximum point -/

/-- The final scalar inequality: from `(2/n)G² ≤ 2T + 2λG + (c₄ + 2c₁)G/R²` and
`T² ≤ c₁G³/R²`, `G R² ≤ n(n c₁ + 2c₁ + c₄ + 2λR²)`. -/
theorem cy_scalar {n G T c₁ c₄ lam R : ℝ} (hn : 0 < n) (hG : 0 ≤ G) (hT : 0 ≤ T) (hR : 0 < R)
    (hc₁ : 0 ≤ c₁) (hc₄ : 0 ≤ c₄) (hlam : 0 ≤ lam)
    (h1 : 2 / n * G ^ 2 ≤ 2 * T + 2 * lam * G + (c₄ + 2 * c₁) * G / R ^ 2)
    (h2 : T ^ 2 ≤ c₁ * G ^ 3 / R ^ 2) :
    G * R ^ 2 ≤ n * (n * c₁ + 2 * c₁ + c₄ + 2 * (lam * R ^ 2)) := by
  have hR2 : 0 < R ^ 2 := by positivity
  have hn0 : n ≠ 0 := hn.ne'
  have hR0 : R ≠ 0 := hR.ne'
  rcases hG.eq_or_lt with h0 | hpos
  · rw [← h0]; simp only [zero_mul]; positivity
  -- `2T ≤ G²/n + n c₁ G / R²` (AM–GM)
  have hAM : 2 * T ≤ G ^ 2 / n + n * c₁ * G / R ^ 2 := by
    have ha : 0 ≤ G ^ 2 / n + n * c₁ * G / R ^ 2 := by positivity
    have hsq : (2 * T) ^ 2 ≤ (G ^ 2 / n + n * c₁ * G / R ^ 2) ^ 2 := by
      have e : (G ^ 2 / n + n * c₁ * G / R ^ 2) ^ 2 =
          (G ^ 2 / n - n * c₁ * G / R ^ 2) ^ 2 + 4 * (c₁ * G ^ 3 / R ^ 2) := by
        field_simp
        ring
      rw [e]
      nlinarith [sq_nonneg (G ^ 2 / n - n * c₁ * G / R ^ 2)]
    exact (pow_le_pow_iff_left₀ (by positivity) ha two_ne_zero).mp hsq
  have h3 : G ^ 2 / n ≤ (n * c₁ + c₄ + 2 * c₁) * G / R ^ 2 + 2 * lam * G := by
    have e : 2 / n * G ^ 2 = G ^ 2 / n + G ^ 2 / n := by ring
    have e2 : n * c₁ * G / R ^ 2 + (c₄ + 2 * c₁) * G / R ^ 2 =
        (n * c₁ + c₄ + 2 * c₁) * G / R ^ 2 := by ring
    linarith
  -- divide by `G / n`
  have h4 : G ≤ n * ((n * c₁ + c₄ + 2 * c₁) / R ^ 2 + 2 * lam) := by
    have e : G ^ 2 / n = G * (G / n) := by ring
    have e2 : (n * c₁ + c₄ + 2 * c₁) * G / R ^ 2 + 2 * lam * G =
        n * ((n * c₁ + c₄ + 2 * c₁) / R ^ 2 + 2 * lam) * (G / n) := by
      field_simp
    rw [e, e2] at h3
    exact le_of_mul_le_mul_right h3 (by positivity)
  calc G * R ^ 2 ≤ n * ((n * c₁ + c₄ + 2 * c₁) / R ^ 2 + 2 * lam) * R ^ 2 :=
        mul_le_mul_of_nonneg_right h4 hR2.le
    _ = n * (n * c₁ + 2 * c₁ + c₄ + 2 * (lam * R ^ 2)) := by
      field_simp
      ring

/-- The vector algebra at the maximum point (in any real inner product space): from the
first- and second-order conditions for `G = φQ`, the Bochner inequality for `Q = |g|²` and the
cutoff bounds, `φQ R² ≤ n(n c₁ + 2c₁ + c₄ + 2λR²)`. -/
theorem cy_vector {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n φ Q ΔQ Δφ c₁ c₄ lam R : ℝ} {a b g : V} (hn : 0 < n) (hφ : 0 < φ) (hφ1 : φ ≤ 1)
    (hR : 0 < R) (hc₁ : 0 ≤ c₁) (hc₄ : 0 ≤ c₄) (hlam : 0 ≤ lam)
    (hQ : ⟪g, g⟫ = Q) (hgrad : φ • b + Q • a = 0)
    (hlap : φ * ΔQ + Q * Δφ + 2 * ⟪a, b⟫ ≤ 0)
    (hboch : 2 / n * Q ^ 2 - 2 * ⟪g, b⟫ - 2 * lam * Q ≤ ΔQ)
    (ha : ‖a‖ ^ 2 ≤ c₁ * φ / R ^ 2) (hΔφ : -(c₄ / R ^ 2) ≤ Δφ) :
    φ * Q * R ^ 2 ≤ n * (n * c₁ + 2 * c₁ + c₄ + 2 * (lam * R ^ 2)) := by
  have hQ0 : 0 ≤ Q := by rw [← hQ]; exact real_inner_self_nonneg
  have hR2 : 0 < R ^ 2 := by positivity
  have E1 : φ * ⟪a, b⟫ = -(Q * ‖a‖ ^ 2) := by
    have := congrArg (fun w ↦ ⟪a, w⟫) hgrad
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right,
      real_inner_self_eq_norm_sq] at this
    linarith
  have E2 : φ * ⟪g, b⟫ = -(Q * ⟪g, a⟫) := by
    have := congrArg (fun w ↦ ⟪g, w⟫) hgrad
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at this
    linarith
  have hG : 0 ≤ φ * Q := mul_nonneg hφ.le hQ0
  have hT : 0 ≤ φ * Q * |⟪g, a⟫| := mul_nonneg hG (abs_nonneg _)
  -- `φ²ΔQ ≤ -φQΔφ + 2Q|a|²`
  have k1 : φ ^ 2 * ΔQ ≤ -(φ * Q * Δφ) + 2 * (Q * ‖a‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_left hlap hφ.le
    have e : φ * (φ * ΔQ + Q * Δφ + 2 * ⟪a, b⟫) =
        φ ^ 2 * ΔQ + φ * Q * Δφ + 2 * (φ * ⟪a, b⟫) := by ring
    rw [e, E1] at this
    linarith
  -- `(2/n)G² ≤ φ²ΔQ - 2φQ⟪g,a⟫ + 2λφG`
  have k2 : 2 / n * (φ * Q) ^ 2 ≤
      φ ^ 2 * ΔQ - 2 * (φ * Q * ⟪g, a⟫) + 2 * lam * φ * (φ * Q) := by
    have := mul_le_mul_of_nonneg_left hboch (sq_nonneg φ)
    have e : φ ^ 2 * (2 / n * Q ^ 2 - 2 * ⟪g, b⟫ - 2 * lam * Q) =
        2 / n * (φ * Q) ^ 2 - 2 * φ * (φ * ⟪g, b⟫) - 2 * lam * φ * (φ * Q) := by ring
    rw [e, E2] at this
    have e2 : 2 * φ * -(Q * ⟪g, a⟫) = -(2 * (φ * Q * ⟪g, a⟫)) := by ring
    rw [e2] at this
    linarith
  have k3 : -(φ * Q * Δφ) ≤ c₄ * (φ * Q) / R ^ 2 := by
    have := mul_le_mul_of_nonneg_left hΔφ hG
    have e : φ * Q * -(c₄ / R ^ 2) = -(c₄ * (φ * Q) / R ^ 2) := by ring
    rw [e] at this
    linarith
  have k4 : 2 * (Q * ‖a‖ ^ 2) ≤ 2 * c₁ * (φ * Q) / R ^ 2 := by
    have := mul_le_mul_of_nonneg_left ha hQ0
    have e : Q * (c₁ * φ / R ^ 2) = c₁ * (φ * Q) / R ^ 2 := by ring
    rw [e] at this
    have e2 : 2 * c₁ * (φ * Q) / R ^ 2 = 2 * (c₁ * (φ * Q) / R ^ 2) := by ring
    rw [e2]
    linarith
  have k5 : -(2 * (φ * Q * ⟪g, a⟫)) ≤ 2 * (φ * Q * |⟪g, a⟫|) := by
    have h1 := mul_le_mul_of_nonneg_left (neg_abs_le ⟪g, a⟫) hG
    have e : φ * Q * -|⟪g, a⟫| = -(φ * Q * |⟪g, a⟫|) := by ring
    rw [e] at h1
    linarith
  have k6 : 2 * lam * φ * (φ * Q) ≤ 2 * lam * (φ * Q) := by
    have := mul_le_mul_of_nonneg_left hφ1 (mul_nonneg (mul_nonneg two_pos.le hlam) hG)
    have e : 2 * lam * (φ * Q) * φ = 2 * lam * φ * (φ * Q) := by ring
    rw [e, mul_one] at this
    exact this
  have h1 : 2 / n * (φ * Q) ^ 2 ≤ 2 * (φ * Q * |⟪g, a⟫|) + 2 * lam * (φ * Q) +
      (c₄ + 2 * c₁) * (φ * Q) / R ^ 2 := by
    have e : (c₄ + 2 * c₁) * (φ * Q) / R ^ 2 = c₄ * (φ * Q) / R ^ 2 + 2 * c₁ * (φ * Q) / R ^ 2 := by
      ring
    rw [e]
    linarith
  have h2 : (φ * Q * |⟪g, a⟫|) ^ 2 ≤ c₁ * (φ * Q) ^ 3 / R ^ 2 := by
    have hcs : ⟪g, a⟫ ^ 2 ≤ Q * ‖a‖ ^ 2 := by
      have := real_inner_mul_inner_self_le g a
      rw [hQ, real_inner_self_eq_norm_sq] at this
      nlinarith
    have e : (φ * Q * |⟪g, a⟫|) ^ 2 = (φ * Q) ^ 2 * ⟪g, a⟫ ^ 2 := by rw [mul_pow, sq_abs]
    rw [e]
    calc (φ * Q) ^ 2 * ⟪g, a⟫ ^ 2 ≤ (φ * Q) ^ 2 * (Q * ‖a‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ ≤ (φ * Q) ^ 2 * (Q * (c₁ * φ / R ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha hQ0) (sq_nonneg _)
      _ = c₁ * (φ * Q) ^ 3 / R ^ 2 := by ring
  exact cy_scalar hn hG hT hR hc₁ hc₄ hlam h1 h2

end IntermediateCurvature
