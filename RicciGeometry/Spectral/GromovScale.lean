module

public import RicciGeometry.Comparison.SeparatedNetScale

/-!
# Scale choice and constants for the Gromov estimate (proof of Theorem 5.16(1))

Bookkeeping of the proof of Theorem 5.16(1) (lecture notes, pp. 29–30). Throughout `k ≤ 0` (`k = −κ`), `a = √(−k)`, `D > 0` bounds
all distances, `j ≥ 1`, and `0 < r ≤ 2D` is the scale.

Pure real algebra (named steps):
* `gromovC1 n = min ((2ⁿ⁺⁵ 9ⁿ)⁻¹, e^{−(13n−9)})`, with `0 < gromovC1 n < 1`;
* `cosh_sqrt_neg_mul_sq_le`: `cosh √(−k x²) ≤ e^{√(−k) y}` for `0 ≤ x ≤ y`;
* `gromovC1_rpow_le`: `C₁^{1+t} ≤ (2ⁿ⁺⁵ 9ⁿ)⁻¹ e^{−(13n−9) t}` for `t ≥ 0`;
* `exp_product_identity`: `e^{4t} (2e^{4t})ⁿ⁻¹ (e^{9t})ⁿ⁻¹ = 2ⁿ⁻¹ e^{(13n−9)t}`;
* `gromov_constant_inequality`: if `r² j^{2/n} ≤ 16 D² e^{4aD}` then
  `C₁^{1+aD} j^{2/n} D⁻² · (2 segConst(n−1)(k r²) r² · 9ⁿ cosh(√(−k (9r/2)²))ⁿ⁻¹) ≤ 1`.

Scale choice (cases A/B): `exists_scale_net` produces `r` and a finset `S` with at most `j` points
covering `M` by the balls `B_r(y)` with overlap at most `9ⁿ cosh(√(−k (9r/2)²))ⁿ⁻¹` of the balls
`B_{2r}(y)` and `r² j^{2/n} ≤ 16 D² e^{4aD}`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Real

/-- The constant `C₁ = min (2^{−(n+5)} 9^{−n}) e^{−(13n−9)}` of the Gromov estimate. -/
def gromovC1 (n : ℕ) : ℝ :=
  min (((2 : ℝ) ^ (n + 5) * 9 ^ n)⁻¹) (Real.exp (-(13 * (n : ℝ) - 9)))

theorem gromovC1_pos (n : ℕ) : 0 < gromovC1 n := by
  unfold gromovC1
  exact lt_min (by positivity) (Real.exp_pos _)

theorem gromovC1_le_left (n : ℕ) : gromovC1 n ≤ ((2 : ℝ) ^ (n + 5) * 9 ^ n)⁻¹ := min_le_left _ _

theorem gromovC1_le_right (n : ℕ) : gromovC1 n ≤ Real.exp (-(13 * (n : ℝ) - 9)) :=
  min_le_right _ _

theorem gromovC1_lt_one (n : ℕ) : gromovC1 n < 1 := by
  refine (gromovC1_le_left n).trans_lt ?_
  rw [inv_lt_one₀ (by positivity)]
  have h2 : (1 : ℝ) < 2 ^ (n + 5) := one_lt_pow₀ (by norm_num) (by omega)
  have h9 : (1 : ℝ) ≤ 9 ^ n := one_le_pow₀ (by norm_num)
  nlinarith

/-- `cosh s ≤ e^s` for `s ≥ 0`. -/
theorem cosh_le_exp_of_nonneg {s : ℝ} (hs : 0 ≤ s) : Real.cosh s ≤ Real.exp s := by
  rw [Real.cosh_eq]
  have : Real.exp (-s) ≤ Real.exp s := Real.exp_le_exp.2 (by linarith)
  linarith

/-- `√(−k x²) = √(−k) x` for `k ≤ 0`, `x ≥ 0`. -/
theorem sqrt_neg_mul_sq {k x : ℝ} (hk : k ≤ 0) (hx : 0 ≤ x) : √(-k * x ^ 2) = √(-k) * x := by
  rw [Real.sqrt_mul (by linarith), Real.sqrt_sq hx]

/-- `cosh √(−k x²) ≤ e^{√(−k) y}` for `k ≤ 0` and `0 ≤ x ≤ y`. -/
theorem cosh_sqrt_neg_mul_sq_le {k x y : ℝ} (hk : k ≤ 0) (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.cosh √(-k * x ^ 2) ≤ Real.exp (√(-k) * y) := by
  rw [sqrt_neg_mul_sq hk hx]
  refine (cosh_le_exp_of_nonneg (by positivity)).trans (Real.exp_le_exp.2 ?_)
  exact mul_le_mul_of_nonneg_left hxy (Real.sqrt_nonneg _)

/-- `C₁^{1+t} ≤ (2ⁿ⁺⁵ 9ⁿ)⁻¹ e^{−(13n−9) t}` for `t ≥ 0`. -/
theorem gromovC1_rpow_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    gromovC1 n ^ (1 + t) ≤ ((2 : ℝ) ^ (n + 5) * 9 ^ n)⁻¹ * Real.exp (-(13 * (n : ℝ) - 9) * t) := by
  rw [Real.rpow_add (gromovC1_pos n), Real.rpow_one, Real.exp_mul]
  exact mul_le_mul (gromovC1_le_left n)
    (Real.rpow_le_rpow (gromovC1_pos n).le (gromovC1_le_right n) ht)
    (Real.rpow_nonneg (gromovC1_pos n).le _)
    (by positivity)

/-- `e^{4t} (2e^{4t})^{m} (e^{9t})^{m} = 2^m e^{(13(m+1)−9)t}`. -/
theorem exp_product_identity (m : ℕ) (t : ℝ) :
    Real.exp (4 * t) * (2 * Real.exp (4 * t)) ^ m * Real.exp (9 * t) ^ m =
      2 ^ m * Real.exp ((13 * ((m + 1 : ℕ) : ℝ) - 9) * t) := by
  have h1 : Real.exp (4 * t) ^ m = Real.exp (m * (4 * t)) := (Real.exp_nat_mul _ _).symm
  have h2 : Real.exp (9 * t) ^ m = Real.exp (m * (9 * t)) := (Real.exp_nat_mul _ _).symm
  calc Real.exp (4 * t) * (2 * Real.exp (4 * t)) ^ m * Real.exp (9 * t) ^ m
      = 2 ^ m * (Real.exp (4 * t) * Real.exp (m * (4 * t)) * Real.exp (m * (9 * t))) := by
        rw [mul_pow, h1, h2]; ring
    _ = 2 ^ m * Real.exp (4 * t + m * (4 * t) + m * (9 * t)) := by
        rw [Real.exp_add, Real.exp_add]
    _ = _ := by
        congr 2; push_cast; ring

/-- **Constant inequality.** For `n ≥ 1`, `k ≤ 0`, `D > 0`, `0 < r ≤ 2D`, if
`r² j^{2/n} ≤ 16 D² e^{4 √(−k) D}`, then
`C₁^{1+D√(−k)} j^{2/n} / D² · (2 segConst(n−1)(k r²) r² · 9ⁿ cosh(√(−k (9r/2)²))ⁿ⁻¹) ≤ 1`. -/
theorem gromov_constant_inequality {n : ℕ} (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0) {D r : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hrD : r ≤ 2 * D) {j : ℕ}
    (hrj : r ^ 2 * (j : ℝ) ^ ((2 : ℝ) / n) ≤ 16 * D ^ 2 * Real.exp (4 * (√(-k) * D))) :
    gromovC1 n ^ (1 + D * √(-k)) * (j : ℝ) ^ ((2 : ℝ) / n) / D ^ 2 *
      (2 * segConst (n - 1) (k * r ^ 2) * r ^ 2 *
        (9 ^ n * Real.cosh √(-k * (9 * r / 2) ^ 2) ^ (n - 1))) ≤ 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set a := √(-k) with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  set t := a * D with ht
  have ht0 : 0 ≤ t := mul_nonneg ha0 hD.le
  set U : ℝ := (j : ℝ) ^ ((2 : ℝ) / ((m + 1 : ℕ) : ℝ)) with hU
  have hU0 : 0 ≤ U := Real.rpow_nonneg (Nat.cast_nonneg _) _
  -- bounds on the two cosh factors
  have hc1 : Real.cosh √(-4 * (k * r ^ 2)) ≤ Real.exp (4 * t) := by
    have := cosh_sqrt_neg_mul_sq_le hk (x := 2 * r) (y := 4 * D) (by positivity) (by linarith)
    rw [show -k * (2 * r) ^ 2 = -4 * (k * r ^ 2) by ring] at this
    refine this.trans (le_of_eq ?_)
    congr 1; rw [ht, ha]; ring
  have hc2 : Real.cosh √(-k * (9 * r / 2) ^ 2) ≤ Real.exp (9 * t) := by
    have := cosh_sqrt_neg_mul_sq_le hk (x := 9 * r / 2) (y := 9 * D) (by positivity)
      (by linarith)
    refine this.trans (le_of_eq ?_)
    congr 1; rw [ht, ha]; ring
  have hP : 2 * segConst m (k * r ^ 2) ≤ 4 * (2 * Real.exp (4 * t)) ^ m := by
    unfold segConst
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * Real.cosh √(-4 * (k * r ^ 2)))
      (by linarith : 2 * Real.cosh √(-4 * (k * r ^ 2)) ≤ 2 * Real.exp (4 * t)) m
    calc 2 * (2 * (2 * Real.cosh √(-4 * (k * r ^ 2))) ^ m)
        = 4 * (2 * Real.cosh √(-4 * (k * r ^ 2))) ^ m := by ring
      _ ≤ _ := by gcongr
  have hK : 9 ^ (m + 1) * Real.cosh √(-k * (9 * r / 2) ^ 2) ^ m ≤
      9 ^ (m + 1) * Real.exp (9 * t) ^ m := by
    gcongr
  have hPK : 2 * segConst m (k * r ^ 2) * (9 ^ (m + 1) * Real.cosh √(-k * (9 * r / 2) ^ 2) ^ m) ≤
      4 * (2 * Real.exp (4 * t)) ^ m * (9 ^ (m + 1) * Real.exp (9 * t) ^ m) := by
    have h0 : 0 ≤ 2 * segConst m (k * r ^ 2) := by have := segConst_pos m (k * r ^ 2); positivity
    exact mul_le_mul hP hK (by positivity) (by positivity)
  have hC := gromovC1_rpow_le (m + 1) ht0
  rw [show D * a = t by rw [ht]; ring]
  have hD2 : 0 < D ^ 2 := by positivity
  have hsplit : gromovC1 (m + 1) ^ (1 + t) * U / D ^ 2 *
      (2 * segConst m (k * r ^ 2) * r ^ 2 *
        (9 ^ (m + 1) * Real.cosh √(-k * (9 * r / 2) ^ 2) ^ m)) =
      gromovC1 (m + 1) ^ (1 + t) * ((r ^ 2 * U) / D ^ 2) *
        (2 * segConst m (k * r ^ 2) *
          (9 ^ (m + 1) * Real.cosh √(-k * (9 * r / 2) ^ 2) ^ m)) := by
    field_simp
  rw [hsplit]
  have hrj' : (r ^ 2 * U) / D ^ 2 ≤ 16 * Real.exp (4 * t) := by
    rw [div_le_iff₀ hD2]
    have : 4 * (√(-k) * D) = 4 * t := by rw [ht, ha]
    rw [this] at hrj
    linarith
  have hCpos : 0 ≤ gromovC1 (m + 1) ^ (1 + t) := Real.rpow_nonneg (gromovC1_pos _).le _
  have hq0 : 0 ≤ (r ^ 2 * U) / D ^ 2 := by positivity
  have hPK0 : 0 ≤ 2 * segConst m (k * r ^ 2) *
      (9 ^ (m + 1) * Real.cosh √(-k * (9 * r / 2) ^ 2) ^ m) := by
    have := segConst_pos m (k * r ^ 2); positivity
  calc gromovC1 (m + 1) ^ (1 + t) * ((r ^ 2 * U) / D ^ 2) *
        (2 * segConst m (k * r ^ 2) *
          (9 ^ (m + 1) * Real.cosh √(-k * (9 * r / 2) ^ 2) ^ m))
      ≤ gromovC1 (m + 1) ^ (1 + t) * (16 * Real.exp (4 * t)) *
        (4 * (2 * Real.exp (4 * t)) ^ m * (9 ^ (m + 1) * Real.exp (9 * t) ^ m)) := by
        gcongr
    _ = gromovC1 (m + 1) ^ (1 + t) * (64 * 9 ^ (m + 1)) *
        (Real.exp (4 * t) * (2 * Real.exp (4 * t)) ^ m * Real.exp (9 * t) ^ m) := by
        ring
    _ = gromovC1 (m + 1) ^ (1 + t) * (64 * 9 ^ (m + 1)) *
        (2 ^ m * Real.exp ((13 * ((m + 1 : ℕ) : ℝ) - 9) * t)) := by
        rw [exp_product_identity]
    _ ≤ ((2 : ℝ) ^ (m + 1 + 5) * 9 ^ (m + 1))⁻¹ * Real.exp (-(13 * ((m + 1 : ℕ) : ℝ) - 9) * t) *
        (64 * 9 ^ (m + 1)) * (2 ^ m * Real.exp ((13 * ((m + 1 : ℕ) : ℝ) - 9) * t)) := by
        gcongr
    _ = 1 := by
        have h1 : Real.exp (-(13 * ((m + 1 : ℕ) : ℝ) - 9) * t) *
            Real.exp ((13 * ((m + 1 : ℕ) : ℝ) - 9) * t) = 1 := by
          rw [← Real.exp_add, show -(13 * ((m + 1 : ℕ) : ℝ) - 9) * t + (13 * ((m + 1 : ℕ) : ℝ) - 9) * t = 0 by ring, Real.exp_zero]
        have h2 : ((2 : ℝ) ^ (m + 1 + 5) * 9 ^ (m + 1))⁻¹ * (64 * 9 ^ (m + 1) * 2 ^ m) = 1 := by
          rw [show (2 : ℝ) ^ (m + 1 + 5) = 64 * 2 ^ m by ring]
          field_simp
        calc _ = ((2 : ℝ) ^ (m + 1 + 5) * 9 ^ (m + 1))⁻¹ * (64 * 9 ^ (m + 1) * 2 ^ m) *
              (Real.exp (-(13 * ((m + 1 : ℕ) : ℝ) - 9) * t) *
                Real.exp ((13 * ((m + 1 : ℕ) : ℝ) - 9) * t)) := by ring
          _ = 1 := by rw [h1, h2, mul_one]

end Real

section Scale

/-- The packing constant `c = cosh(√(−k (2D)²))ⁿ⁻¹` is at least `1`. -/
theorem one_le_packingCosh (n : ℕ) (k D : ℝ) :
    1 ≤ Real.cosh √(-k * (2 * D) ^ 2) ^ (n - 1) :=
  one_le_pow₀ (Real.one_le_cosh _)

/-- `c^{2/n} ≤ e^{4 √(−k) D}` for the packing constant `c`. -/
theorem packingCosh_rpow_le_exp {n : ℕ} (hn : 1 ≤ n) {k D : ℝ} (hk : k ≤ 0) (hD : 0 < D) :
    (Real.cosh √(-k * (2 * D) ^ 2) ^ (n - 1)) ^ ((2 : ℝ) / n) ≤
      Real.exp (4 * (√(-k) * D)) := by
  set a := √(-k) with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have h1 : Real.cosh √(-k * (2 * D) ^ 2) ≤ Real.exp (a * (2 * D)) :=
    cosh_sqrt_neg_mul_sq_le hk (by positivity) le_rfl
  have h2 : Real.cosh √(-k * (2 * D) ^ 2) ^ (n - 1) ≤ Real.exp (a * (2 * D)) ^ (n - 1) :=
    pow_le_pow_left₀ (Real.cosh_pos _).le h1 _
  rw [← Real.exp_nat_mul] at h2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 := Real.rpow_le_rpow (pow_nonneg (Real.cosh_pos _).le _) h2
    (by positivity : (0 : ℝ) ≤ 2 / n)
  rw [← Real.exp_mul] at h3
  refine h3.trans (Real.exp_le_exp.2 ?_)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hcast]
  have hq : ((n : ℝ) - 1) / n ≤ 1 := by
    rw [div_le_one hn0]; linarith
  have haD : 0 ≤ a * D := mul_nonneg ha0 hD.le
  calc ((n : ℝ) - 1) * (a * (2 * D)) * (2 / n) = 4 * (a * D) * (((n : ℝ) - 1) / n) := by
        field_simp; ring
    _ ≤ 4 * (a * D) * 1 := by gcongr
    _ = 4 * (a * D) := mul_one _

/-- Case A of the scale choice: the exact packing count at `r₀ = 4D (c/j)^{1/n}`. -/
theorem packingCosh_mul_pow_eq {n : ℕ} (hn : 1 ≤ n) {c D : ℝ} (hc : 0 < c) (hD : 0 < D) {j : ℕ}
    (hj : 1 ≤ j) :
    c * (4 * D / (4 * D * (c / j) ^ ((n : ℝ)⁻¹))) ^ n = j := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hw : ((c / j) ^ ((n : ℝ)⁻¹)) ^ n = c / j :=
    Real.rpow_inv_natCast_pow (by positivity) (by omega)
  have hw0 : 0 < (c / j) ^ ((n : ℝ)⁻¹) := Real.rpow_pos_of_pos (by positivity) _
  rw [show 4 * D / (4 * D * (c / j) ^ ((n : ℝ)⁻¹)) = ((c / j) ^ ((n : ℝ)⁻¹))⁻¹ by
    field_simp, inv_pow, hw]
  field_simp

/-- Case A: `r₀² j^{2/n} = 16 D² c^{2/n}` for `r₀ = 4D (c/j)^{1/n}`. -/
theorem scale_sq_mul_rpow_eq {n : ℕ} {c D : ℝ} (hc : 0 < c) {j : ℕ} (hj : 1 ≤ j) :
    (4 * D * (c / j) ^ ((n : ℝ)⁻¹)) ^ 2 * (j : ℝ) ^ ((2 : ℝ) / n) =
      16 * D ^ 2 * c ^ ((2 : ℝ) / n) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hw : ((c / j) ^ ((n : ℝ)⁻¹)) ^ 2 = c ^ ((2 : ℝ) / n) / (j : ℝ) ^ ((2 : ℝ) / n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.div_rpow hc.le hj0.le]
    congr 1
    push_cast; ring
  have hjp : 0 < (j : ℝ) ^ ((2 : ℝ) / n) := Real.rpow_pos_of_pos hj0 _
  rw [mul_pow, hw]
  field_simp
  ring

/-- Case B: if `2D < r₀ = 4D (c/j)^{1/n}` then `j^{2/n} ≤ 4 c^{2/n}`. -/
theorem rpow_le_four_mul_of_lt {n : ℕ} (hn : 1 ≤ n) {c D : ℝ} (hc : 0 < c) (hD : 0 < D) {j : ℕ}
    (hj : 1 ≤ j) (h : 2 * D < 4 * D * (c / j) ^ ((n : ℝ)⁻¹)) :
    (j : ℝ) ^ ((2 : ℝ) / n) ≤ 4 * c ^ ((2 : ℝ) / n) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hw : ((c / j) ^ ((n : ℝ)⁻¹)) ^ n = c / j :=
    Real.rpow_inv_natCast_pow (by positivity) (by omega)
  have hhalf : 1 / 2 < (c / j) ^ ((n : ℝ)⁻¹) := by nlinarith
  have h1 : (1 / 2 : ℝ) ^ n < c / j := by
    rw [← hw]; exact pow_lt_pow_left₀ hhalf (by norm_num) (by omega)
  have h2 : (j : ℝ) ≤ 2 ^ n * c := by
    rw [lt_div_iff₀ hj0, one_div, inv_pow] at h1
    have h3 : ((2 : ℝ) ^ n)⁻¹ * j < c := h1
    have h4 : (0 : ℝ) < 2 ^ n := by positivity
    rw [inv_mul_lt_iff₀ h4] at h3
    exact h3.le
  have h5 := Real.rpow_le_rpow hj0.le h2 (by positivity : (0 : ℝ) ≤ 2 / n)
  rw [Real.mul_rpow (by positivity) hc.le] at h5
  have h6 : ((2 : ℝ) ^ n) ^ ((2 : ℝ) / n) = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [show (n : ℝ) * (2 / n) = 2 by field_simp]
    norm_num
  rwa [h6] at h5

end Scale

section Net

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

open scoped Classical in
/-- **Scale choice (cases A/B).** Let `M` be complete and nonempty with `Ric ≥ (n − 1)k`, `k ≤ 0`,
all distances `≤ D`, `D > 0`, and `j ≥ 1`. There is a scale `0 < r ≤ 2D` and a finset `S` with
`#S ≤ j` such that `M = ⋃_{y ∈ S} B_r(y)`, every point lies in at most
`9ⁿ cosh(√(−k (9r/2)²))ⁿ⁻¹` of the balls `B_{2r}(y)`, `y ∈ S`, and
`r² j^{2/n} ≤ 16 D² e^{4 √(−k) D}`. -/
theorem exists_scale_net [CompleteSpace M] [Nonempty M] (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {D : ℝ} (hD : 0 < D) (hdiam : ∀ x y : M, edist x y ≤ ENNReal.ofReal D) {j : ℕ} (hj : 1 ≤ j) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 2 * D ∧ ∃ S : Finset M, S.card ≤ j ∧
      (∀ x : M, ∃ y ∈ S, x ∈ eball y (ENNReal.ofReal r)) ∧
      (∀ x : M, ((S.filter fun y ↦ x ∈ eball y (ENNReal.ofReal (2 * r))).card : ℝ) ≤
        9 ^ n * Real.cosh √(-k * (9 * r / 2) ^ 2) ^ (n - 1)) ∧
      r ^ 2 * (j : ℝ) ^ ((2 : ℝ) / n) ≤ 16 * D ^ 2 * Real.exp (4 * (√(-k) * D)) := by
  set c := Real.cosh √(-k * (2 * D) ^ 2) ^ (n - 1) with hc
  have hc0 : 0 < c := lt_of_lt_of_le one_pos (one_le_packingCosh n k D)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hcexp := packingCosh_rpow_le_exp hn hk hD
  have hw0 : 0 < (c / j) ^ ((n : ℝ)⁻¹) := Real.rpow_pos_of_pos (by positivity) _
  by_cases hA : 4 * D * (c / j) ^ ((n : ℝ)⁻¹) ≤ 2 * D
  · have hr : 0 < 4 * D * (c / j) ^ ((n : ℝ)⁻¹) := by positivity
    obtain ⟨S, h1, h2, h3⟩ := exists_separated_cover_scale hn hk hRic hμ hdiam hr hA
    refine ⟨_, hr, hA, S, ?_, h2, h3, ?_⟩
    · have := packingCosh_mul_pow_eq hn hc0 hD hj
      exact_mod_cast this ▸ h1
    · rw [scale_sq_mul_rpow_eq hc0 hj]
      gcongr
  · push Not at hA
    have h2D : (0 : ℝ) < 2 * D := by positivity
    obtain ⟨x0⟩ := ‹Nonempty M›
    refine ⟨2 * D, h2D, le_rfl, {x0}, by simpa using hj, ?_, ?_, ?_⟩
    · intro x
      refine ⟨x0, Finset.mem_singleton_self _, ?_⟩
      rw [mem_eball]
      exact (hdiam x x0).trans_lt ((ENNReal.ofReal_lt_ofReal_iff h2D).2 (by linarith))
    · intro x
      have hcard : ((({x0} : Finset M).filter fun y ↦ x ∈ eball y (ENNReal.ofReal (2 * (2 * D)))).card : ℝ) ≤ 1 := by
        have := Finset.card_le_card (Finset.filter_subset
          (fun y ↦ x ∈ eball y (ENNReal.ofReal (2 * (2 * D)))) ({x0} : Finset M))
        rw [Finset.card_singleton] at this
        exact_mod_cast this
      refine hcard.trans ?_
      have h9 : (1 : ℝ) ≤ 9 ^ n := one_le_pow₀ (by norm_num)
      have hch : (1 : ℝ) ≤ Real.cosh √(-k * (9 * (2 * D) / 2) ^ 2) ^ (n - 1) :=
        one_le_pow₀ (Real.one_le_cosh _)
      nlinarith
    · have h4 := rpow_le_four_mul_of_lt hn hc0 hD hj hA
      have hD2 : 0 ≤ D ^ 2 := by positivity
      calc (2 * D) ^ 2 * (j : ℝ) ^ ((2 : ℝ) / n) ≤ (2 * D) ^ 2 * (4 * c ^ ((2 : ℝ) / n)) := by
            gcongr
        _ ≤ (2 * D) ^ 2 * (4 * Real.exp (4 * (√(-k) * D))) := by gcongr
        _ = 16 * D ^ 2 * Real.exp (4 * (√(-k) * D)) := by ring

end Net
end RicciGeometry
