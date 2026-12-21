module

public import RicciGeometry.Spectral.GromovScale
public import IntermediateCurvature.Geometry.SegmentDomain
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Scale choice and constants for the Buser estimate (Theorem 5.16(2), conditional)

Lecture notes, Addendum 2, pp. 29–30. This file
contains the definitions and the pure real/`ℝ≥0∞` bookkeeping of the proof of Theorem 5.16(2); the
geometric part is in `RicciGeometry.Spectral.Buser`.

* `injRad n M`: the injectivity radius `inf_p inf_{|θ|=1} cutTime p θ` in `[0, ∞]`;
* `CrokeInput n`: the Croke-type small-ball volume bound `μ(B_ρ(x)) ≥ c ρⁿ` for `2ρ ≤ inj(M)`.
  It is a theorem-shaped `Prop` and appears **only as a hypothesis**: results using it are
  conditional;
* `buserScale_facts`: with `w = (m/(c j))^{1/n}` (the radius `r/2` of the packing scale `r = 2w`),
  the threshold `3 C₃ m max{κ^{n/2}, inj^{-n}} ≤ j` (in `ℝ≥0∞`) gives `9 √κ w ≤ 1` and `2 w ≤ inj`;
* `buserConst_le`: for `√(−k)·(9r/2) ≤ 1` the constants of the counting core are bounded by `buserA n`;
* `buser_final_le`: the final algebra `1 ≤ A (2w)² Λ ⇒ C₂ m^{−2/n} j^{2/n} ≤ Λ`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Defs

variable (n : ℕ) (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- The injectivity radius `inj(M) = inf_p inf_{|θ| = 1} cutTime(p, θ)` in `[0, ∞]`. -/
def injRad : ℝ≥0∞ :=
  ⨅ (p : M) (θ : 𝔼 n) (_ : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ θ = 1), cutTime p θ

end Defs

/-- **Croke-type input** (theorem-shaped, so every result using it is **conditional**):
there is `c > 0`, depending only on `n`, such that on every closed connected Riemannian
`n`-manifold `μ(B_ρ(x)) ≥ c ρⁿ` whenever `0 < ρ` and `2ρ ≤ inj(M)`. It is used only as a hypothesis. -/
def CrokeInput (n : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompactSpace M] [ConnectedSpace M]
      [MeasurableSpace M] [BorelSpace M] (μ : Measure M), IsRiemannianVolume n M μ →
      ∀ (x : M) (ρ : ℝ), 0 < ρ → ENNReal.ofReal (2 * ρ) ≤ injRad n M →
        ENNReal.ofReal (c * ρ ^ n) ≤ μ (eball x (ENNReal.ofReal ρ))

section Algebra

/-- The scale radius `w = (m/(c j))^{1/n}` (the packing scale is `r = 2 w`). -/
def buserW (n : ℕ) (c m : ℝ) (j : ℕ) : ℝ := (m / (c * j)) ^ ((n : ℝ)⁻¹)

/-- The constant `A(n)` bounding `2 segConst(n−1)(k r²) · 9ⁿ cosh(·)ⁿ⁻¹` once the arguments of
`cosh` are at most `1`. -/
def buserA (n : ℕ) : ℝ := 4 * 6 ^ (n - 1) * (9 ^ n * 3 ^ (n - 1))

theorem buserA_pos (n : ℕ) : 0 < buserA n := by unfold buserA; positivity

theorem buserW_pos {n : ℕ} {c m : ℝ} {j : ℕ} (hc : 0 < c) (hm : 0 < m) (hj : 1 ≤ j) :
    0 < buserW n c m j := by
  have : (0 : ℝ) < j := by exact_mod_cast hj
  unfold buserW; positivity

theorem buserW_pow {n : ℕ} (hn : 1 ≤ n) {c m : ℝ} {j : ℕ} (hc : 0 < c) (hm : 0 < m) (hj : 1 ≤ j) :
    buserW n c m j ^ n = m / (c * j) := by
  have : (0 : ℝ) < j := by exact_mod_cast hj
  unfold buserW
  exact Real.rpow_inv_natCast_pow (by positivity) (by omega)

theorem sqrt_pow_eq_rpow {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) : √κ ^ n = κ ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hκ]
  congr 1; ring

theorem le_natCast_of_ofReal_le {x : ℝ} {j : ℕ} (h : ENNReal.ofReal x ≤ (j : ℝ≥0∞)) : x ≤ j := by
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)] at h
  exact h

/-- **Threshold algebra.** If `3 C₃ m max{κ^{n/2}, I⁻¹ⁿ} ≤ j` in `ℝ≥0∞` with `9ⁿ ≤ c C₃`, then the
scale radius `w` satisfies `9 √κ w ≤ 1` and `2 w ≤ I`. -/
theorem buserScale_facts {n : ℕ} (hn : 1 ≤ n) {c C₃ m κ : ℝ} {I : ℝ≥0∞} {j : ℕ} (hc : 0 < c)
    (hC₃ : (9 : ℝ) ^ n ≤ c * C₃) (hm : 0 < m) (hκ : 0 ≤ κ) (hj : 1 ≤ j)
    (hth : 3 * ENNReal.ofReal C₃ * ENNReal.ofReal m *
      max (ENNReal.ofReal (κ ^ ((n : ℝ) / 2))) (I⁻¹ ^ n) ≤ (j : ℝ≥0∞)) :
    9 * √κ * buserW n c m j ≤ 1 ∧ ENNReal.ofReal (2 * buserW n c m j) ≤ I := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hC3 : 0 < C₃ := by
    by_contra h
    push Not at h
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 9) n]
  have hw0 := buserW_pos (n := n) hc hm hj
  have hwn := buserW_pow hn hc hm hj
  have hK0 : 0 ≤ κ ^ ((n : ℝ) / 2) := Real.rpow_nonneg hκ _
  have h2n : (2 : ℝ) ^ n ≤ 9 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  constructor
  · have h1 : ENNReal.ofReal (3 * C₃ * m * κ ^ ((n : ℝ) / 2)) ≤ (j : ℝ≥0∞) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
      exact le_trans (by gcongr; exact le_max_left _ _) hth
    have h1' := le_natCast_of_ofReal_le h1
    have ha0 : 0 ≤ 9 * √κ * buserW n c m j := by positivity
    have han : (9 * √κ * buserW n c m j) ^ n ≤ 1 := by
      rw [mul_pow, mul_pow, hwn, sqrt_pow_eq_rpow hκ]
      have : (9 : ℝ) ^ n * κ ^ ((n : ℝ) / 2) * (m / (c * j)) =
          (9 ^ n * κ ^ ((n : ℝ) / 2) * m) / (c * j) := by ring
      rw [this, div_le_one (by positivity)]
      have h9 : (9 : ℝ) ^ n * κ ^ ((n : ℝ) / 2) * m ≤ c * C₃ * κ ^ ((n : ℝ) / 2) * m := by gcongr
      nlinarith [mul_nonneg hK0 hm.le, mul_pos hc hC3]
    exact (pow_le_one_iff_of_nonneg ha0 (by omega)).1 han
  · rcases eq_or_ne I ⊤ with rfl | hI
    · exact le_top
    rcases eq_or_ne I 0 with rfl | hI0
    · exfalso
      have hpos : 3 * ENNReal.ofReal C₃ * ENNReal.ofReal m ≠ 0 := by
        have : 0 < ENNReal.ofReal C₃ := ENNReal.ofReal_pos.2 hC3
        have : 0 < ENNReal.ofReal m := ENNReal.ofReal_pos.2 hm
        positivity
      rw [ENNReal.inv_zero, ENNReal.top_pow (by omega), max_eq_right le_top,
        ENNReal.mul_top hpos] at hth
      exact absurd (top_le_iff.1 hth) (ENNReal.natCast_ne_top j)
    have hI' : 0 < I.toReal := ENNReal.toReal_pos hI0 hI
    have hIe : I = ENNReal.ofReal I.toReal := (ENNReal.ofReal_toReal hI).symm
    have h2 : ENNReal.ofReal (3 * C₃ * m * ((I.toReal)⁻¹) ^ n) ≤ (j : ℝ≥0∞) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos hI', ← hIe]
      exact le_trans (by gcongr; exact le_max_right _ _) hth
    have h2' := le_natCast_of_ofReal_le h2
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h2'
    rw [hIe, ENNReal.ofReal_le_ofReal_iff hI'.le]
    have hb0 : 0 ≤ 2 * buserW n c m j := by positivity
    refine (pow_le_pow_iff_left₀ hb0 hI'.le (by omega : n ≠ 0)).1 ?_
    rw [mul_pow, hwn, div_eq_mul_inv]
    have : (2 : ℝ) ^ n * (m * (c * j)⁻¹) = (2 ^ n * m) / (c * j) := by field_simp
    rw [this, div_le_iff₀ (by positivity)]
    have hIn : 0 < I.toReal ^ n := by positivity
    have h3 : (2 : ℝ) ^ n * m ≤ c * C₃ * m := by gcongr; exact h2n.trans hC₃
    nlinarith [mul_pos hc hm, mul_pos hc hIn]

/-- Bound for the constants of the counting core: if `√(−k)·(9r/2) ≤ 1`, `k ≤ 0`, `r > 0`, then
`2 segConst(n−1)(k r²) · 9ⁿ cosh(√(−k (9r/2)²))ⁿ⁻¹ ≤ A(n)`. -/
theorem buserConst_le {n : ℕ} {k r : ℝ} (hk : k ≤ 0) (hr : 0 < r) (ha : √(-k) * (9 * r / 2) ≤ 1) :
    2 * segConst (n - 1) (k * r ^ 2) * (9 ^ n * Real.cosh √(-k * (9 * r / 2) ^ 2) ^ (n - 1)) ≤
      buserA n := by
  have hs0 : 0 ≤ √(-k) := Real.sqrt_nonneg _
  have c3 : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → Real.cosh s ≤ 3 := fun {s} h0 h1 ↦
    (cosh_le_exp_of_nonneg h0).trans ((Real.exp_le_exp.2 h1).trans
      Real.exp_one_lt_three.le)
  have e1 : √(-k * (9 * r / 2) ^ 2) = √(-k) * (9 * r / 2) := sqrt_neg_mul_sq hk (by positivity)
  have e2 : √(-4 * (k * r ^ 2)) = √(-k) * (2 * r) := by
    rw [← sqrt_neg_mul_sq hk (by positivity)]; congr 1; ring
  have h1 : Real.cosh √(-k * (9 * r / 2) ^ 2) ≤ 3 := by
    rw [e1]; exact c3 (by positivity) ha
  have h2 : Real.cosh √(-4 * (k * r ^ 2)) ≤ 3 := by
    rw [e2]; refine c3 (by positivity) ?_
    nlinarith [mul_nonneg hs0 hr.le]
  unfold segConst buserA
  have hc0 := Real.cosh_pos √(-4 * (k * r ^ 2))
  have hc1 := Real.cosh_pos √(-k * (9 * r / 2) ^ 2)
  have p1 : (2 * Real.cosh √(-4 * (k * r ^ 2))) ^ (n - 1) ≤ 6 ^ (n - 1) := by
    gcongr; linarith
  have p2 : Real.cosh √(-k * (9 * r / 2) ^ 2) ^ (n - 1) ≤ 3 ^ (n - 1) := by gcongr
  calc 2 * (2 * (2 * Real.cosh √(-4 * (k * r ^ 2))) ^ (n - 1)) *
        (9 ^ n * Real.cosh √(-k * (9 * r / 2) ^ 2) ^ (n - 1))
      ≤ 2 * (2 * 6 ^ (n - 1)) * (9 ^ n * 3 ^ (n - 1)) := by gcongr
    _ = 4 * 6 ^ (n - 1) * (9 ^ n * 3 ^ (n - 1)) := by ring

/-- **Final algebra.** If `1 ≤ A (2w)² Λ` with `w = (m/(c j))^{1/n}`, then
`c^{2/n}/(4A) · m^{−2/n} j^{2/n} ≤ Λ`. -/
theorem buser_final_le {n : ℕ} {c m A Λ : ℝ} {j : ℕ} (hA : 0 < A) (hc : 0 < c)
    (hm : 0 < m) (hj : 1 ≤ j) (h : 1 ≤ A * (2 * buserW n c m j) ^ 2 * Λ) :
    c ^ ((2 : ℝ) / n) / (4 * A) * m ^ (-(2 : ℝ) / n) * (j : ℝ) ^ ((2 : ℝ) / n) ≤ Λ := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hw2 : buserW n c m j ^ 2 = m ^ ((2 : ℝ) / n) / (c ^ ((2 : ℝ) / n) * (j : ℝ) ^ ((2 : ℝ) / n)) := by
    unfold buserW
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.mul_rpow hc.le hj0.le,
      ← Real.div_rpow hm.le (by positivity)]
    congr 1
    push_cast; ring
  have hP : 0 < m ^ ((2 : ℝ) / n) := Real.rpow_pos_of_pos hm _
  have hC : 0 < c ^ ((2 : ℝ) / n) := Real.rpow_pos_of_pos hc _
  have hJ : 0 < (j : ℝ) ^ ((2 : ℝ) / n) := Real.rpow_pos_of_pos hj0 _
  have hneg : m ^ (-(2 : ℝ) / n) = (m ^ ((2 : ℝ) / n))⁻¹ := by
    rw [neg_div, Real.rpow_neg hm.le]
  set E := A * (2 * buserW n c m j) ^ 2 with hE
  have hEe : E = 4 * A * m ^ ((2 : ℝ) / n) / (c ^ ((2 : ℝ) / n) * (j : ℝ) ^ ((2 : ℝ) / n)) := by
    rw [hE, mul_pow, hw2]; field_simp; ring
  have hE0 : 0 < E := by rw [hEe]; positivity
  have key : c ^ ((2 : ℝ) / n) / (4 * A) * m ^ (-(2 : ℝ) / n) * (j : ℝ) ^ ((2 : ℝ) / n) = 1 / E := by
    rw [hneg, hEe]; field_simp
  rw [key, div_le_iff₀ hE0]
  linarith

end Algebra

end RicciGeometry
