module

public import RicciGeometry.Analysis.WeakSobolevPoincare
public import RicciGeometry.Analysis.Sobolev

/-!
# The constant of Theorem 14.5

`sobPoincConst n a` is the closed formula of the constant of the local Sobolev–Poincaré inequality,
a function of `n` and `a = k R²` only, antitone in `a ≤ 0` (for `n ≥ 2`).
-/

@[expose] public section

noncomputable section

namespace RicciGeometry

/-- The constant of Theorem 14.5, a function of `n` and `a = k R²`:
with `q = n/(n-1)`, `A = (poincareConst/8) · massConst · 4ⁿ` and `W = weakSobConst`,
`2 · (2 · ((4A)^q + 32^q · W · stBound^q))^{1/q}`. -/
def sobPoincConst (n : ℕ) (a : ℝ) : ℝ :=
  2 * (2 * ((4 * (poincareConst n a / 8 * (massConst n a * 4 ^ n))) ^ hedbergExp n +
    32 ^ hedbergExp n * weakSobConst n a * stBound ^ hedbergExp n)) ^ (1 / hedbergExp n)

theorem massConst_antitoneOn (n : ℕ) {a b : ℝ} (hab : b ≤ a) :
    massConst n a ≤ massConst n b := by
  unfold massConst
  have := cosh_sqrt_mono (L := -4 * a) (L' := -4 * b) (by linarith)
  gcongr

theorem massConst'_antitoneOn (n : ℕ) {a b : ℝ} (hab : b ≤ a) :
    massConst' n a ≤ massConst' n b := by
  unfold massConst'
  have := cosh_sqrt_mono (L := -36 * a) (L' := -36 * b) (by linarith)
  gcongr

theorem one_le_hedbergExp {n : ℕ} (hn : 2 ≤ n) : 1 ≤ hedbergExp n := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold hedbergExp
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem weakSobConst_antitoneOn {n : ℕ} (hn : 2 ≤ n) {a b : ℝ} (hab : b ≤ a) (ha : a ≤ 0) :
    weakSobConst n a ≤ weakSobConst n b := by
  have hq := one_le_hedbergExp hn
  have hP := poincareConst_antitoneOn n hab ha
  have hP0 := poincareConst_pos n a
  have hm := massConst_antitoneOn n hab
  have hm0 := massConst_nonneg' n a
  have hm' := massConst'_antitoneOn n hab
  have hm'0 := massConst'_nonneg n a
  have hc := cosh_sqrt_mono (L := -64 * a) (L' := -64 * b) (by linarith)
  have hc0 := (Real.cosh_pos √(-64 * a)).le
  have hK : massConst' n a * 16 ^ n ≤ massConst' n b * 16 ^ n := by gcongr
  have hK0 : 0 ≤ massConst' n a * 16 ^ n := by positivity
  have hq0 : (0 : ℝ) ≤ hedbergExp n := by linarith
  have hPb := poincareConst_pos n b
  have hmb := massConst_nonneg' n b
  have hm'b := massConst'_nonneg n b
  have hcb := (Real.cosh_pos √(-64 * b)).le
  have hKb : 0 ≤ massConst' n b * 16 ^ n := by positivity
  unfold weakSobConst
  have h1 : 2 ^ n * Real.cosh √(-64 * a) ^ (n - 1) ≤ 2 ^ n * Real.cosh √(-64 * b) ^ (n - 1) := by
    gcongr
  have h1' : 0 ≤ 2 ^ n * Real.cosh √(-64 * a) ^ (n - 1) := by positivity
  have h2 : 9 * (massConst' n a * 16 ^ n) * poincareConst n a *
        (massConst' n a * 16 ^ n) ^ (1 - 1 / (n : ℝ)) ≤
      9 * (massConst' n b * 16 ^ n) * poincareConst n b *
        (massConst' n b * 16 ^ n) ^ (1 - 1 / (n : ℝ)) := by
    have hn1 : (0 : ℝ) ≤ 1 - 1 / (n : ℝ) := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have := Real.rpow_le_rpow hK0 hK hn1
    gcongr
  have h2' : 0 ≤ 9 * (massConst' n a * 16 ^ n) * poincareConst n a *
        (massConst' n a * 16 ^ n) ^ (1 - 1 / (n : ℝ)) := by positivity
  have h3 := Real.rpow_le_rpow h2' h2 hq0
  have h4 := Real.rpow_le_rpow hm0 hm (by linarith : 0 ≤ hedbergExp n - 1)
  gcongr

/-- `sobPoincConst n` is antitone in `a` on `a ≤ 0` (`n ≥ 2`): this settles the dependence on
`k R²` for Remark 15.2. -/
theorem sobPoincConst_antitoneOn {n : ℕ} (hn : 2 ≤ n) :
    AntitoneOn (sobPoincConst n) (Set.Iic 0) := by
  intro b hb a ha hba
  have ha' : a ≤ 0 := ha
  have hq := one_le_hedbergExp hn
  have hq0 : (0 : ℝ) < hedbergExp n := by linarith
  have hP := poincareConst_antitoneOn n hba ha'
  have hP0 := poincareConst_pos n a
  have hm := massConst_antitoneOn n hba
  have hm0 := massConst_nonneg' n a
  have hW := weakSobConst_antitoneOn hn hba ha'
  have hW0 : 0 ≤ weakSobConst n a := by
    unfold weakSobConst
    have := massConst_nonneg' n a
    have := massConst'_nonneg n a
    have := poincareConst_pos n a
    positivity
  have hst := stBound_nonneg
  have hPb := poincareConst_pos n b
  have hmb := massConst_nonneg' n b
  have hWb : 0 ≤ weakSobConst n b := hW0.trans hW
  unfold sobPoincConst
  have h1 : 4 * (poincareConst n a / 8 * (massConst n a * 4 ^ n)) ≤
      4 * (poincareConst n b / 8 * (massConst n b * 4 ^ n)) := by gcongr
  have h1' : 0 ≤ 4 * (poincareConst n a / 8 * (massConst n a * 4 ^ n)) := by positivity
  have h2 := Real.rpow_le_rpow h1' h1 hq0.le
  have h3 : 32 ^ hedbergExp n * weakSobConst n a * stBound ^ hedbergExp n ≤
      32 ^ hedbergExp n * weakSobConst n b * stBound ^ hedbergExp n := by gcongr
  have h4 : 0 ≤ 2 * ((4 * (poincareConst n a / 8 * (massConst n a * 4 ^ n))) ^ hedbergExp n +
    32 ^ hedbergExp n * weakSobConst n a * stBound ^ hedbergExp n) := by positivity
  have h5 := Real.rpow_le_rpow h4 (by linarith : _ ≤ 2 * ((4 * (poincareConst n b / 8 *
    (massConst n b * 4 ^ n))) ^ hedbergExp n +
    32 ^ hedbergExp n * weakSobConst n b * stBound ^ hedbergExp n)) (by positivity :
      (0 : ℝ) ≤ 1 / hedbergExp n)
  linarith

end RicciGeometry
