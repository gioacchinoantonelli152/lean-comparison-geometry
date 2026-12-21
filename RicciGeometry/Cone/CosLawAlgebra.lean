module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The real-number algebra closing the proof of Lemma 18.10

Lecture notes, proof of Lemma 18.10 (pp. 128–130), last step: the comparison quantities
`Q(z) = (d(x,z)² − d(x,p)² − d(z,p)²)/(2 d(z,p) d(x,p))` at `z₁` and `z₂` agree up to an error
controlled by the approximations obtained along a flow line (cosine laws with base points `q₁ ≈ x`
and `q₂ ≈ z₂`, the weight law, the sup bound `|h − d_p²| ≤ θ`, the alignment of `p, z₁, z₂`).

* `abs_sq_sub_sq_le` — `|x² − y²| ≤ 2B |x − y|` for `|x|, |y| ≤ B`;
* **`cone_algebra`** — the closing estimate, in the form `∀ τ > 0, ∃ η > 0` (uniform in all
  configurations with distances in the stated ranges).
-/

@[expose] public section

namespace RicciGeometry

theorem abs_sq_sub_sq_le {x y B : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |x ^ 2 - y ^ 2| ≤ 2 * B * |x - y| := by
  have e : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by ring
  rw [e, abs_mul, mul_comm]
  have : |x + y| ≤ 2 * B := (abs_add_le x y).trans (by linarith)
  exact mul_le_mul_of_nonneg_right this (abs_nonneg _)

/-- The conclusion of the closing algebra of Lemma 18.10 with tolerance `η`. Notation:
`a = d(x,p)`, `tᵢ = d(zᵢ,p)`, `Dᵢ = d(x,zᵢ)`, `A = d(z₁,z₂)`; the perturbed data `a₁ = d(p,q₁)`,
`lam = d(p,q₂)`, `ty = d(p,y)`, `H₁ = h(q₁)`, `H₂ = h(q₂)`, `Y = w(y)`, `E = e^{−2T}`,
`Pᵢ = d(qᵢ,y)`, `Uᵢ = d(qᵢ,u)` with `w(u) = lam²`. -/
def ConeAlgebraBound (ε τ η : ℝ) : Prop :=
  ∀ a t₁ t₂ D₁ D₂ A a₁ lam H₁ H₂ Y ty E P₁ P₂ U₁ U₂ : ℝ,
    ε ≤ a → a ≤ 1 → ε ≤ t₁ → t₁ ≤ 1 → ε ≤ t₂ → t₂ ≤ 1 →
    0 ≤ D₁ → D₁ ≤ 2 → 0 ≤ D₂ → D₂ ≤ 2 → 0 ≤ A → A ≤ 2 → 0 < E → E ≤ 1 →
    0 ≤ lam → 0 ≤ ty → 0 ≤ P₁ → P₁ ≤ 3 → 0 ≤ P₂ → P₂ ≤ 3 → 0 ≤ U₁ → U₁ ≤ 3 →
    0 ≤ U₂ → U₂ ≤ 3 →
    |a - a₁| ≤ η → |t₂ - lam| ≤ η → |t₁ - ty| ≤ η → |D₁ - P₁| ≤ η → |A - P₂| ≤ η →
    |H₁ - a₁ ^ 2| ≤ η → |H₂ - lam ^ 2| ≤ η → |Y - ty ^ 2| ≤ η →
    |lam ^ 2 * E ^ 2 - Y| ≤ η →
    |(U₂ ^ 2 - H₂ - lam ^ 2) * E - (P₂ ^ 2 - H₂ - Y)| ≤ η →
    |(U₁ ^ 2 - H₁ - lam ^ 2) * E - (P₁ ^ 2 - H₁ - Y)| ≤ η →
    |U₁ - D₂| ≤ U₂ + η → |t₂ - t₁ - A| ≤ η →
    |(D₁ ^ 2 - a ^ 2 - t₁ ^ 2) / (2 * t₁ * a) - (D₂ ^ 2 - a ^ 2 - t₂ ^ 2) / (2 * t₂ * a)| ≤ τ

theorem ConeAlgebraBound.mono {ε τ η η' : ℝ} (h : ConeAlgebraBound ε τ η) (hη : η' ≤ η) :
    ConeAlgebraBound ε τ η' := by
  intro a t₁ t₂ D₁ D₂ A a₁ lam H₁ H₂ Y ty E P₁ P₂ U₁ U₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13
  exact h a t₁ t₂ D₁ D₂ A a₁ lam H₁ H₂ Y ty E P₁ P₂ U₁ U₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 (r1.trans hη) (r2.trans hη)
    (r3.trans hη) (r4.trans hη) (r5.trans hη) (r6.trans hη) (r7.trans hη) (r8.trans hη)
    (r9.trans hη) (r10.trans hη) (r11.trans hη) (r12.trans (by linarith)) (r13.trans hη)

/-- Step 1 of the closing algebra: `|lam E − t₁| ≤ 6e/ε`, `E ≥ ε/4`, `|Y − t₁²| ≤ 5e`. -/
theorem cone_alg_step1 {ε e t₁ ty Y lam E t₂ : ℝ} (hε : 0 < ε) (he0 : 0 ≤ e)
    (heε : e ≤ ε ^ 2 / 100) (ht₁ : ε ≤ t₁) (ht₁1 : t₁ ≤ 1) (ht₂1 : t₂ ≤ 1) (hlam : 0 ≤ lam)
    (hE : 0 < E) (r2 : |t₂ - lam| ≤ e) (r3 : |t₁ - ty| ≤ e)
    (r8 : |Y - ty ^ 2| ≤ e) (r9 : |lam ^ 2 * E ^ 2 - Y| ≤ e) :
    |lam * E - t₁| ≤ 6 * e / ε ∧ ε / 4 ≤ E ∧ |Y - t₁ ^ 2| ≤ 5 * e := by
  have hε1 : e ≤ 1 / 100 := heε.trans (by
    have : ε ≤ 1 := ht₁.trans ht₁1
    have : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le this
    linarith)
  have b2 := abs_le.1 r2
  have b3 := abs_le.1 r3
  have hlam2 : lam ≤ 2 := by linarith
  have k1 : |ty ^ 2 - t₁ ^ 2| ≤ 4 * e := by
    have := abs_sq_sub_sq_le (x := ty) (y := t₁) (B := 2) (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [abs_sub_comm t₁ ty] at r3
    linarith
  have kY : |Y - t₁ ^ 2| ≤ 5 * e := by
    have e1 : Y - t₁ ^ 2 = (Y - ty ^ 2) + (ty ^ 2 - t₁ ^ 2) := by ring
    rw [e1]; exact (abs_add_le _ _).trans (by linarith)
  have k2 : |lam ^ 2 * E ^ 2 - t₁ ^ 2| ≤ 6 * e := by
    have e1 : lam ^ 2 * E ^ 2 - t₁ ^ 2 = (lam ^ 2 * E ^ 2 - Y) + (Y - t₁ ^ 2) := by ring
    rw [e1]; exact (abs_add_le _ _).trans (by linarith)
  have hlE : 0 ≤ lam * E := mul_nonneg hlam hE.le
  have k3 : |lam * E - t₁| ≤ 6 * e / ε := by
    rw [le_div_iff₀ hε]
    have e1 : lam ^ 2 * E ^ 2 - t₁ ^ 2 = (lam * E - t₁) * (lam * E + t₁) := by ring
    rw [e1, abs_mul, abs_of_nonneg (by linarith : 0 ≤ lam * E + t₁)] at k2
    have : |lam * E - t₁| * ε ≤ |lam * E - t₁| * (lam * E + t₁) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    linarith
  have h6e : 6 * e / ε ≤ ε / 2 := by
    rw [div_le_iff₀ hε]
    have h2 : ε / 2 * ε = ε ^ 2 / 2 := by ring
    have h3 : 0 ≤ ε ^ 2 := sq_nonneg ε
    linarith
  have k5 : ε / 4 ≤ E := by
    have h1 : ε / 2 ≤ lam * E := by linarith [(abs_le.1 k3).1]
    by_contra hlt; push Not at hlt
    have : lam * E ≤ 2 * E := mul_le_mul_of_nonneg_right hlam2 hE.le
    linarith
  exact ⟨k3, k5, kY⟩

/-- Step 2: `d(q₂, u)² ≤ 200 e/ε²`. -/
theorem cone_alg_step2 {ε e t₁ t₂ Y lam E H₂ P₂ A U₂ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (he0 : 0 ≤ e) (ht₁ : ε ≤ t₁) (ht₁1 : t₁ ≤ 1) (ht₂ : ε ≤ t₂) (ht₂1 : t₂ ≤ 1)
    (hlam : 0 ≤ lam) (hE : 0 < E) (hE1 : E ≤ 1) (hP₂ : 0 ≤ P₂)
    (hP₂3 : P₂ ≤ 3) (r2 : |t₂ - lam| ≤ e) (r5 : |A - P₂| ≤ e) (r7 : |H₂ - lam ^ 2| ≤ e)
    (r10 : |(U₂ ^ 2 - H₂ - lam ^ 2) * E - (P₂ ^ 2 - H₂ - Y)| ≤ e) (r13 : |t₂ - t₁ - A| ≤ e)
    (k3 : |lam * E - t₁| ≤ 6 * e / ε) (k5 : ε / 4 ≤ E) (kY : |Y - t₁ ^ 2| ≤ 5 * e)
    (he1 : e ≤ 1) :
    U₂ ^ 2 ≤ 200 * e / ε ^ 2 := by
  have b2 := abs_le.1 r2
  have hlam2 : lam ≤ 2 := by linarith
  have k4 : |lam ^ 2 - t₂ ^ 2| ≤ 4 * e := by
    have := abs_sq_sub_sq_le (x := lam) (y := t₂) (B := 2) (abs_le.2 ⟨by linarith, hlam2⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [abs_sub_comm t₂ lam] at r2
    linarith
  have k7 : |P₂ ^ 2 - (t₂ - t₁) ^ 2| ≤ 12 * e := by
    have h1 : |P₂ - (t₂ - t₁)| ≤ 2 * e := by
      have e1 : P₂ - (t₂ - t₁) = -(A - P₂) - (t₂ - t₁ - A) := by ring
      rw [e1]
      refine (abs_sub _ _).trans ?_
      rw [abs_neg]; linarith
    have := abs_sq_sub_sq_le (x := P₂) (y := t₂ - t₁) (B := 3) (abs_le.2 ⟨by linarith, hP₂3⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩)
    linarith
  have hEabs : ∀ z : ℝ, |z * E| ≤ |z| := fun z ↦ by
    rw [abs_mul, abs_of_pos hE]; exact mul_le_of_le_one_right (abs_nonneg _) hE1
  have k8 : |U₂ ^ 2 * E| ≤ 50 * e / ε := by
    have e1 : U₂ ^ 2 * E = ((U₂ ^ 2 - H₂ - lam ^ 2) * E - (P₂ ^ 2 - H₂ - Y)) +
        (H₂ - lam ^ 2) * E + 2 * lam * (lam * E - t₁) + 2 * t₁ * (lam - t₂) -
        (H₂ - lam ^ 2) - (lam ^ 2 - t₂ ^ 2) - (Y - t₁ ^ 2) + (P₂ ^ 2 - (t₂ - t₁) ^ 2) := by
      ring
    have a1 : |(H₂ - lam ^ 2) * E| ≤ e := (hEabs _).trans r7
    have a2 : |2 * lam * (lam * E - t₁)| ≤ 4 * (6 * e / ε) := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * lam)]
      exact mul_le_mul (by linarith) k3 (abs_nonneg _) (by norm_num)
    have a3 : |2 * t₁ * (lam - t₂)| ≤ 2 * e := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * t₁), abs_sub_comm]
      exact mul_le_mul (by linarith) r2 (abs_nonneg _) (by norm_num)
    rw [e1]
    set R5 := (U₂ ^ 2 - H₂ - lam ^ 2) * E - (P₂ ^ 2 - H₂ - Y)
    set X1 := (H₂ - lam ^ 2) * E
    set X2 := 2 * lam * (lam * E - t₁)
    set X3 := 2 * t₁ * (lam - t₂)
    set X4 := H₂ - lam ^ 2
    set X5 := lam ^ 2 - t₂ ^ 2
    set X6 := Y - t₁ ^ 2
    set X7 := P₂ ^ 2 - (t₂ - t₁) ^ 2
    have q1 := abs_add_le (R5 + X1 + X2 + X3 - X4 - X5 - X6) X7
    have q2 := abs_sub (R5 + X1 + X2 + X3 - X4 - X5) X6
    have q3 := abs_sub (R5 + X1 + X2 + X3 - X4) X5
    have q4 := abs_sub (R5 + X1 + X2 + X3) X4
    have q5 := abs_add_le (R5 + X1 + X2) X3
    have q6 := abs_add_le (R5 + X1) X2
    have q7 := abs_add_le R5 X1
    have hεe : 26 * e ≤ 26 * e / ε := by
      rw [le_div_iff₀ hε]
      have := mul_le_mul_of_nonneg_left hε1 (by linarith : (0 : ℝ) ≤ 26 * e)
      linarith
    have : 4 * (6 * e / ε) = 24 * e / ε := by ring
    have : 50 * e / ε = 26 * e / ε + 24 * e / ε := by ring
    linarith
  have h1 : U₂ ^ 2 * E ≤ 50 * e / ε := (le_abs_self _).trans k8
  have h2 : U₂ ^ 2 * (ε / 4) ≤ U₂ ^ 2 * E := mul_le_mul_of_nonneg_left k5 (sq_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  have h3 : U₂ ^ 2 * (ε / 4) ≤ 50 * e / ε := h2.trans h1
  rw [le_div_iff₀ hε] at h3
  have h4 : U₂ ^ 2 * (ε / 4) * ε * 4 = U₂ ^ 2 * ε ^ 2 := by ring
  linarith

/-- Step 3: `|t₂ X₁ − t₁ X₂| ≤ 6 U₂ + 38 e + 36 e/ε`. -/
theorem cone_alg_step3 {ε e a t₁ t₂ D₁ D₂ a₁ lam H₁ Y E P₁ U₁ U₂ : ℝ} (hε : 0 < ε)
    (ha : ε ≤ a) (ha1 : a ≤ 1) (ht₂ : ε ≤ t₂) (ht₂1 : t₂ ≤ 1)
    (hD₁ : 0 ≤ D₁) (hD₁2 : D₁ ≤ 2) (hD₂ : 0 ≤ D₂) (hD₂2 : D₂ ≤ 2) (hE : 0 < E) (hE1 : E ≤ 1)
    (hlam : 0 ≤ lam) (hP₁ : 0 ≤ P₁) (hP₁3 : P₁ ≤ 3) (hU₁ : 0 ≤ U₁) (hU₁3 : U₁ ≤ 3)
    (r1 : |a - a₁| ≤ e) (r2 : |t₂ - lam| ≤ e) (r4 : |D₁ - P₁| ≤ e) (r6 : |H₁ - a₁ ^ 2| ≤ e)
    (r11 : |(U₁ ^ 2 - H₁ - lam ^ 2) * E - (P₁ ^ 2 - H₁ - Y)| ≤ e) (r12 : |U₁ - D₂| ≤ U₂ + e)
    (k3 : |lam * E - t₁| ≤ 6 * e / ε) (kY : |Y - t₁ ^ 2| ≤ 5 * e) (he1 : e ≤ 1) :
    |t₂ * (D₁ ^ 2 - a ^ 2 - t₁ ^ 2) - t₁ * (D₂ ^ 2 - a ^ 2 - t₂ ^ 2)| ≤
      6 * U₂ + 38 * e + 36 * e / ε := by
  have b1 := abs_le.1 r1
  have b2 := abs_le.1 r2
  have hlam2 : lam ≤ 2 := by linarith
  have ha₁2 : |a₁| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have k4 : |lam ^ 2 - t₂ ^ 2| ≤ 4 * e := by
    have := abs_sq_sub_sq_le (x := lam) (y := t₂) (B := 2) (abs_le.2 ⟨by linarith, hlam2⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [abs_sub_comm t₂ lam] at r2
    linarith
  have k6 : |t₂ * E - t₁| ≤ 6 * e / ε + e := by
    have e1 : t₂ * E - t₁ = (lam * E - t₁) + (t₂ - lam) * E := by ring
    rw [e1]
    refine (abs_add_le _ _).trans (add_le_add k3 ?_)
    rw [abs_mul, abs_of_pos hE]
    exact (mul_le_of_le_one_right (abs_nonneg _) hE1).trans r2
  set X₁ := D₁ ^ 2 - a ^ 2 - t₁ ^ 2 with hX₁
  set X₂ := D₂ ^ 2 - a ^ 2 - t₂ ^ 2 with hX₂
  have hX₂b : |X₂| ≤ 6 := by
    have h1 : D₂ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hD₂ hD₂2 2
    have h2 : a ^ 2 ≤ 1 := pow_le_one₀ (by linarith) ha1
    have h3 : t₂ ^ 2 ≤ 1 := pow_le_one₀ (by linarith) ht₂1
    have h4 := sq_nonneg D₂
    have h5 := sq_nonneg a
    have h6 := sq_nonneg t₂
    rw [hX₂, abs_le]; constructor <;> linarith
  have kH : |H₁ - a ^ 2| ≤ 5 * e := by
    have := abs_sq_sub_sq_le (x := a₁) (y := a) (B := 2) ha₁2 (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [abs_sub_comm a a₁] at r1
    have e1 : H₁ - a ^ 2 = (H₁ - a₁ ^ 2) + (a₁ ^ 2 - a ^ 2) := by ring
    rw [e1]; exact (abs_add_le _ _).trans (by linarith)
  have kU : |U₁ ^ 2 - D₂ ^ 2| ≤ 6 * (U₂ + e) := by
    have := abs_sq_sub_sq_le (x := U₁) (y := D₂) (B := 3) (abs_le.2 ⟨by linarith, hU₁3⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩)
    linarith
  have kP : |P₁ ^ 2 - D₁ ^ 2| ≤ 6 * e := by
    have := abs_sq_sub_sq_le (x := P₁) (y := D₁) (B := 3) (abs_le.2 ⟨by linarith, hP₁3⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [abs_sub_comm D₁ P₁] at r4
    linarith
  have hEabs : ∀ z : ℝ, |z * E| ≤ |z| := fun z ↦ by
    rw [abs_mul, abs_of_pos hE]; exact mul_le_of_le_one_right (abs_nonneg _) hE1
  have k11 : |X₂ * E - X₁| ≤ 6 * U₂ + 32 * e := by
    have e1 : X₂ * E - X₁ = ((U₁ ^ 2 - H₁ - lam ^ 2) * E - (P₁ ^ 2 - H₁ - Y)) -
        (U₁ ^ 2 - D₂ ^ 2) * E + (H₁ - a ^ 2) * E + (lam ^ 2 - t₂ ^ 2) * E +
        (P₁ ^ 2 - D₁ ^ 2) - (H₁ - a ^ 2) - (Y - t₁ ^ 2) := by
      rw [hX₁, hX₂]; ring
    have c1 := hEabs (U₁ ^ 2 - D₂ ^ 2)
    have c2 := hEabs (H₁ - a ^ 2)
    have c3 := hEabs (lam ^ 2 - t₂ ^ 2)
    rw [e1]
    set R := (U₁ ^ 2 - H₁ - lam ^ 2) * E - (P₁ ^ 2 - H₁ - Y)
    set Z1 := (U₁ ^ 2 - D₂ ^ 2) * E
    set Z2 := (H₁ - a ^ 2) * E
    set Z3 := (lam ^ 2 - t₂ ^ 2) * E
    set Z4 := P₁ ^ 2 - D₁ ^ 2
    set Z5 := H₁ - a ^ 2
    set Z6 := Y - t₁ ^ 2
    have q1 := abs_sub (R - Z1 + Z2 + Z3 + Z4 - Z5) Z6
    have q2 := abs_sub (R - Z1 + Z2 + Z3 + Z4) Z5
    have q3 := abs_add_le (R - Z1 + Z2 + Z3) Z4
    have q4 := abs_add_le (R - Z1 + Z2) Z3
    have q5 := abs_add_le (R - Z1) Z2
    have q6 := abs_sub R Z1
    linarith
  have e1 : t₂ * X₁ - t₁ * X₂ = -(t₂ * (X₂ * E - X₁)) + X₂ * (t₂ * E - t₁) := by ring
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ t₂)]
  have m1 : t₂ * |X₂ * E - X₁| ≤ 6 * U₂ + 32 * e :=
    (mul_le_of_le_one_left (abs_nonneg _) ht₂1).trans k11
  have m2 : |X₂| * |t₂ * E - t₁| ≤ 6 * (6 * e / ε + e) :=
    mul_le_mul hX₂b k6 (abs_nonneg _) (by norm_num)
  have : 6 * (6 * e / ε + e) = 36 * e / ε + 6 * e := by ring
  linarith

/-- **The closing algebra of Lemma 18.10.** -/
theorem cone_algebra {ε τ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hτ : 0 < τ) :
    ∃ η : ℝ, 0 < η ∧ ConeAlgebraBound ε τ η := by
  set s : ℝ := min (ε ^ 2 / 100) (τ * ε ^ 4 / 200) with hs
  have hs0 : 0 < s := lt_min (by positivity) (by positivity)
  have hs1 : s ≤ ε ^ 2 / 100 := min_le_left _ _
  have hs2 : s ≤ τ * ε ^ 4 / 200 := min_le_right _ _
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
  have hs1' : s ≤ 1 / 100 := hs1.trans (by linarith)
  have hes100 : s ^ 2 ≤ s / 100 := by
    rw [sq]
    have := mul_le_mul_of_nonneg_left hs1' hs0.le
    linarith
  clear_value s
  refine ⟨s ^ 2, by positivity, ?_⟩
  intro a t₁ t₂ D₁ D₂ A a₁ lam H₁ H₂ Y ty E P₁ P₂ U₁ U₂ ha ha1 ht₁ ht₁1 ht₂ ht₂1 hD₁ hD₁2 hD₂
    hD₂2 hA hA2 hE hE1 hlam hty hP₁ hP₁3 hP₂ hP₂3 hU₁ hU₁3 hU₂ hU₂3 r1 r2 r3 r4 r5 r6 r7 r8 r9
    r10 r11 r12 r13
  set e := s ^ 2 with he
  have he0 : 0 < e := by positivity
  clear_value e
  have hes : e ≤ s := by linarith
  have heε : e ≤ ε ^ 2 / 100 := hes.trans hs1
  obtain ⟨k3, k5, kY⟩ := cone_alg_step1 hε he0.le heε ht₁ ht₁1 ht₂1 hlam hE r2 r3 r8 r9
  have k9 := cone_alg_step2 hε hε1 he0.le ht₁ ht₁1 ht₂ ht₂1 hlam hE hE1 hP₂ hP₂3 r2 r5
    r7 r10 r13 k3 k5 kY (by linarith)
  have k10 : U₂ ≤ 15 * s / ε := by
    have h1 : U₂ ^ 2 ≤ (15 * s / ε) ^ 2 := by
      refine k9.trans ?_
      rw [div_pow, he]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h2 : (15 * s) ^ 2 = 225 * s ^ 2 := by ring
      have h4 : 0 ≤ s ^ 2 := sq_nonneg s
      linarith
    exact (pow_le_pow_iff_left₀ hU₂ (by positivity) two_ne_zero).1 h1
  have k12 := cone_alg_step3 hε ha ha1 ht₂ ht₂1 hD₁ hD₁2 hD₂ hD₂2 hE hE1 hlam hP₁ hP₁3 hU₁
    hU₁3 r1 r2 r4 r6 r11 r12 k3 kY (by linarith)
  -- the quotient
  have hden : 2 * ε ^ 3 ≤ 2 * a * t₁ * t₂ := by
    have h1 : ε * ε ≤ a * t₁ := mul_le_mul ha ht₁ hε.le (by linarith)
    have h2 : ε * ε * ε ≤ a * t₁ * t₂ := mul_le_mul h1 ht₂ hε.le
      (mul_nonneg (by linarith) (by linarith))
    have h3 : ε ^ 3 = ε * ε * ε := by ring
    linarith
  have ha0 : a ≠ 0 := by linarith
  have ht₁0 : t₁ ≠ 0 := by linarith
  have ht₂0 : t₂ ≠ 0 := by linarith
  have e2 : (D₁ ^ 2 - a ^ 2 - t₁ ^ 2) / (2 * t₁ * a) - (D₂ ^ 2 - a ^ 2 - t₂ ^ 2) / (2 * t₂ * a) =
      (t₂ * (D₁ ^ 2 - a ^ 2 - t₁ ^ 2) - t₁ * (D₂ ^ 2 - a ^ 2 - t₂ ^ 2)) / (2 * a * t₁ * t₂) := by
    field_simp
  have hpos : (0 : ℝ) < 2 * a * t₁ * t₂ := by
    have : 0 < a := by linarith
    have : 0 < t₁ := by linarith
    have : 0 < t₂ := by linarith
    positivity
  rw [e2, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  have hb1 : 38 * e + 36 * e / ε ≤ s / ε := by
    rw [← sub_nonneg]
    have : s / ε - (38 * e + 36 * e / ε) = (s - 36 * e - 38 * e * ε) / ε := by
      field_simp; ring
    rw [this]
    apply div_nonneg _ hε.le
    have h2 : e * ε ≤ e := mul_le_of_le_one_right he0.le hε1
    linarith
  have hb2 : 6 * U₂ ≤ 90 * s / ε := by
    have := mul_le_mul_of_nonneg_left k10 (by norm_num : (0 : ℝ) ≤ 6)
    linarith [show 6 * (15 * s / ε) = 90 * s / ε by ring]
  have hb3 : 91 * s / ε ≤ τ * (2 * ε ^ 3) := by
    rw [div_le_iff₀ hε]
    have h0 : s * 200 ≤ τ * ε ^ 4 := (le_div_iff₀ (by norm_num)).1 hs2
    have h1 : τ * (2 * ε ^ 3) * ε = 2 * (τ * ε ^ 4) := by ring
    have h2 : 0 ≤ τ * ε ^ 4 := by positivity
    linarith
  have : s / ε + 90 * s / ε = 91 * s / ε := by ring
  calc |t₂ * (D₁ ^ 2 - a ^ 2 - t₁ ^ 2) - t₁ * (D₂ ^ 2 - a ^ 2 - t₂ ^ 2)|
      ≤ 6 * U₂ + 38 * e + 36 * e / ε := k12
    _ ≤ 91 * s / ε := by linarith
    _ ≤ τ * (2 * ε ^ 3) := hb3
    _ ≤ τ * (2 * a * t₁ * t₂) := mul_le_mul_of_nonneg_left hden hτ.le

end RicciGeometry
