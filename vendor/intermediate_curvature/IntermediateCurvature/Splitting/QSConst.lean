module

public import IntermediateCurvature.Geometry.Nets
public import IntermediateCurvature.Geometry.SegmentInequality4

/-!
# The explicit constants of the QS assembly (Q5)

All constants are closed-form real functions of `(n, k, K, R, Rg, ε)` (no universe parameter):
`R` is the GH radius, `Rg` the midpoint radius and `ε` the accuracy, all in units of the scale `t`.

* `qsL = k K`: Lipschitz constant of `u : M → ℝᵏ` and speed of the directional flows;
* `qsRn`: radius of the net; `qsW`: bound on the directions; `qsRp`: radius of the cosine-law
  averages (the cut-off equals `1` on `B_{2 qsRp}`); `qsRad5 = 4 qsRp`: radius of the harmonic
  ball;
* `qsCell`: the net/sample scale `r`; `qsGridN`: the grid size; `qsNnet`, `qsNdir`, `qsNinst`:
  bounds for the numbers of net points, directions and selection instances;
* `qsCBG`: the Bishop–Gromov comparison; `qsAlpha5`: the admissible defect.
-/

@[expose] public section

noncomputable section

namespace IntermediateCurvature

def qsL (k : ℕ) (K : ℝ) : ℝ := k * K

def qsRn (k : ℕ) (K R Rg : ℝ) : ℝ := 2 * (Rg + R) + 2 * (qsL k K + 1) ^ 2 * (R + 1)

def qsW (k : ℕ) (K R Rg : ℝ) : ℝ := k * (R + 1) + qsL k K * (qsRn k K R Rg + 1) + 1

def qsRp (k : ℕ) (K R Rg : ℝ) : ℝ := qsRn k K R Rg + 2 + 2 * qsL k K * qsW k K R Rg

def qsRad5 (k : ℕ) (K R Rg : ℝ) : ℝ := 4 * qsRp k K R Rg

def qsCell (k : ℕ) (K R Rg ε : ℝ) : ℝ := ε ^ 2 / (4000 * qsW k K R Rg * (qsL k K + 1) ^ 2)

def qsGridN (k : ℕ) (K R Rg ε : ℝ) : ℕ := ⌈R * (k + 1) / qsCell k K R Rg ε⌉₊

def qsNnet (n k : ℕ) (K R Rg ε : ℝ) : ℕ := coverNum n (qsRn k K R Rg) (qsCell k K R Rg ε / 2)

def qsNdir (n k : ℕ) (K R Rg ε : ℝ) : ℕ :=
  (2 * qsGridN k K R Rg ε + 1) ^ k + qsNnet n k K R Rg ε

def qsNinst (n k : ℕ) (K R Rg ε : ℝ) : ℕ :=
  qsNnet n k K R Rg ε ^ 2 * qsNdir n k K R Rg ε + qsNnet n k K R Rg ε ^ 2 +
    (qsNnet n k K R Rg ε * qsNdir n k K R Rg ε * k + qsNnet n k K R Rg ε)

def qsCBG (n k : ℕ) (K R Rg ε : ℝ) : ℝ :=
  bgDoublingConst n * (2 * qsRad5 k K R Rg / (qsCell k K R Rg ε / 2)) ^ n

def qsAlpha5 (n k : ℕ) (K R Rg ε : ℝ) : ℝ :=
  min (1 / (4 * qsRad5 k K R Rg ^ 2))
    (min (qsCell k K R Rg ε /
        (4 * k * qsNinst n k K R Rg ε * qsW k K R Rg * qsCBG n k K R Rg ε + 1))
      (qsCell k K R Rg ε ^ 2 / (2 * qsNinst n k K R Rg ε *
        (8 * qsRp k K R Rg ^ 2 * qsW k K R Rg * segConst (n - 1) (-1) + 2 * qsW k K R Rg ^ 2) *
          qsCBG n k K R Rg ε + 1)))

section Facts

variable {k : ℕ} {K R Rg ε : ℝ}

theorem qsL_nonneg (hK : 0 ≤ K) : 0 ≤ qsL k K := by unfold qsL; positivity

theorem qsRn_nonneg (_hK : 0 ≤ K) (hR : 0 ≤ R) (hRg : 0 ≤ Rg) : 0 ≤ qsRn k K R Rg := by
  unfold qsRn; positivity

theorem one_le_qsW (hK : 0 ≤ K) (hR : 0 ≤ R) (hRg : 0 ≤ Rg) : 1 ≤ qsW k K R Rg := by
  unfold qsW
  have := qsRn_nonneg (k := k) hK hR hRg
  have := qsL_nonneg (k := k) hK
  have : 0 ≤ (k : ℝ) * (R + 1) := by positivity
  nlinarith

theorem qsRp_pos (hK : 0 ≤ K) (hR : 0 ≤ R) (hRg : 0 ≤ Rg) : 0 < qsRp k K R Rg := by
  unfold qsRp
  have := qsRn_nonneg (k := k) hK hR hRg
  have := qsL_nonneg (k := k) hK
  have := one_le_qsW (k := k) hK hR hRg
  nlinarith

theorem two_le_qsRp (hK : 0 ≤ K) (hR : 0 ≤ R) (hRg : 0 ≤ Rg) : 2 ≤ qsRp k K R Rg := by
  unfold qsRp
  have := qsRn_nonneg (k := k) hK hR hRg
  have := qsL_nonneg (k := k) hK
  have := one_le_qsW (k := k) hK hR hRg
  nlinarith

theorem qsCell_pos (hK : 0 ≤ K) (hR : 0 ≤ R) (hRg : 0 ≤ Rg) (hε : 0 < ε) :
    0 < qsCell k K R Rg ε := by
  unfold qsCell
  have := one_le_qsW (k := k) hK hR hRg
  have := qsL_nonneg (k := k) hK
  positivity

theorem qsCell_mul (hK : 0 ≤ K) (hR : 0 ≤ R) (hRg : 0 ≤ Rg) (hε : 0 < ε) (_hε1 : ε ≤ 1) :
    qsCell k K R Rg ε * (4000 * qsW k K R Rg * (qsL k K + 1) ^ 2) = ε ^ 2 := by
  unfold qsCell
  have := one_le_qsW (k := k) hK hR hRg
  have := qsL_nonneg (k := k) hK
  field_simp

theorem qsCell_le_one (hK : 0 ≤ K) (hR : 0 ≤ R) (hRg : 0 ≤ Rg) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (qsL k K + 1) * qsCell k K R Rg ε ≤ 1 / 4000 := by
  have h := qsCell_mul (k := k) hK hR hRg hε hε1
  have hW := one_le_qsW (k := k) hK hR hRg
  have hL := qsL_nonneg (k := k) hK
  have hr := qsCell_pos (k := k) hK hR hRg hε
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have hx : 0 ≤ (qsL k K + 1) * qsCell k K R Rg ε := by positivity
  have hWL : 1 ≤ qsW k K R Rg * (qsL k K + 1) := by nlinarith
  have e : qsCell k K R Rg ε * (4000 * qsW k K R Rg * (qsL k K + 1) ^ 2) =
      4000 * ((qsL k K + 1) * qsCell k K R Rg ε) * (qsW k K R Rg * (qsL k K + 1)) := by ring
  rw [e] at h
  have := mul_le_mul_of_nonneg_left hWL (by positivity :
    0 ≤ 4000 * ((qsL k K + 1) * qsCell k K R Rg ε))
  linarith

theorem qsCBG_pos (n : ℕ) (hK : 0 ≤ K) (hR : 0 ≤ R) (hRg : 0 ≤ Rg) (hε : 0 < ε) :
    0 < qsCBG n k K R Rg ε := by
  unfold qsCBG qsRad5
  have := qsRp_pos (k := k) hK hR hRg
  have := qsCell_pos (k := k) hK hR hRg hε
  have := one_le_bgDoublingConst n
  positivity

/-- `segConst m` is antitone on `[-1, 0]`. -/
theorem segConst_le_neg_one (m : ℕ) {a : ℝ} (ha : -1 ≤ a) : segConst m a ≤ segConst m (-1) := by
  unfold segConst
  have h1 : √(-4 * a) ≤ √(-4 * -1) := Real.sqrt_le_sqrt (by linarith)
  have h2 : Real.cosh √(-4 * a) ≤ Real.cosh √(-4 * -1) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    exact h1
  have h0 : 0 ≤ 2 * Real.cosh √(-4 * a) := by have := Real.cosh_pos √(-4 * a); positivity
  gcongr

theorem coverNum_mul (n : ℕ) {R θ t : ℝ} (ht : 0 < t) (hθ : 0 < θ) :
    coverNum n (R * t) (θ * t) = coverNum n R θ := by
  unfold coverNum
  rw [show (2 * (R * t) + θ * t) / (θ * t / 2) = (2 * R + θ) / (θ / 2) by
    field_simp]

theorem coverNum_mono (n : ℕ) {R R' θ : ℝ} (hθ : 0 < θ) (hR : 0 ≤ R) (hRR' : R ≤ R') :
    coverNum n R θ ≤ coverNum n R' θ := by
  unfold coverNum
  refine Nat.floor_mono (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (by linarith) (by positivity)) n)
    (by linarith [one_le_bgDoublingConst n]))

theorem one_le_coverNum (n : ℕ) {R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ) : 1 ≤ coverNum n R θ := by
  unfold coverNum
  refine Nat.le_floor ?_
  have h1 : 1 ≤ (2 * R + θ) / (θ / 2) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h2 : 1 ≤ ((2 * R + θ) / (θ / 2)) ^ n := one_le_pow₀ h1
  have h3 := one_le_bgDoublingConst n
  push_cast
  nlinarith

end Facts

end IntermediateCurvature
