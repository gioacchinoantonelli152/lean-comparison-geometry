module

public import RicciGeometry.Analysis.MaximalFunction

/-!
# From a pointwise maximal bound to a weak-type bound

If `f x ≤ H 𝓜F(x)^(1-1/n)` at the points where `𝓜F(x) < ∞`, then the weak-(1,1) bound for the local
maximal function (Lemma 14.7, `measure_lt_localMaximalFunction_le`) gives the weak-`n/(n-1)` bound
`t^q μ{x ∈ B_R(p) : f x > t} ≤ D² ‖F‖₁ H^q`, `q = n/(n-1)`. The points with `𝓜F = ∞` lie in every
super-level set of `𝓜F`, hence are covered by the same weak bound.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal Topology NNReal

namespace RicciGeometry

/-- The Sobolev exponent `n/(n-1)` (as a real number). -/
def hedbergExp (n : ℕ) : ℝ := n / ((n : ℝ) - 1)

theorem hedbergExp_mul {n : ℕ} (hn : 2 ≤ n) : hedbergExp n * (1 - 1 / (n : ℝ)) = 1 := by
  have h1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h2 : (n : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [hedbergExp]; field_simp

theorem hedbergExp_pos {n : ℕ} (hn : 2 ≤ n) : 0 < hedbergExp n := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [hedbergExp]; apply div_pos <;> linarith

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {R : ℝ} {D : ℝ≥0} {F f : X → ℝ} {p : X}

/-- **Weak type from the pointwise bound.** -/
theorem weak_type_of_pointwise {n : ℕ} (hn : 2 ≤ n)
    (hD : ∀ x : X, ∀ s : ℝ, 0 < s → s ≤ 4 * R →
      μ (eball x (ENNReal.ofReal (2 * s))) ≤ (D : ℝ≥0∞) * μ (eball x (ENNReal.ofReal s)))
    {H G : ℝ} (hH : 0 ≤ H) (hG0 : 0 ≤ G) (hG : ∫⁻ x, ‖F x‖ₑ ∂μ ≤ ENNReal.ofReal G)
    (hf : ∀ x ∈ eball p (ENNReal.ofReal R), localMaximalFunction μ F R x ≠ ∞ →
      f x ≤ H * (localMaximalFunction μ F R x).toReal ^ (1 - 1 / (n : ℝ))) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (t ^ hedbergExp n) *
        μ {x | x ∈ eball p (ENNReal.ofReal R) ∧ t < f x} ≤
      ENNReal.ofReal (D ^ 2 * (G * H ^ hedbergExp n)) := by
  set q := hedbergExp n with hq
  have hq0 : 0 < q := hedbergExp_pos hn
  have hqm : q * (1 - 1 / (n : ℝ)) = 1 := hedbergExp_mul hn
  set E := {x | x ∈ eball p (ENNReal.ofReal R) ∧ t < f x} with hE
  have hweak : ∀ s : ℝ, 0 < s → ENNReal.ofReal s *
      μ {x | x ∈ eball p (ENNReal.ofReal R) ∧ ENNReal.ofReal s < localMaximalFunction μ F R x} ≤
        (D : ℝ≥0∞) ^ 2 * ENNReal.ofReal G := fun s hs ↦
    (measure_lt_localMaximalFunction_le hD F p hs).trans (by gcongr)
  have hDG : ((D : ℝ≥0∞) ^ 2 * ENNReal.ofReal G) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) ENNReal.ofReal_ne_top
  rcases hH.eq_or_lt with rfl | hH'
  · -- `H = 0`: the set lies in `{𝓜 = ∞}`, which is null
    have hsub : ∀ s : ℝ, 0 < s → E ⊆ {x | x ∈ eball p (ENNReal.ofReal R) ∧
        ENNReal.ofReal s < localMaximalFunction μ F R x} := by
      intro s hs x hx
      refine ⟨hx.1, ?_⟩
      by_cases hM : localMaximalFunction μ F R x = ∞
      · rw [hM]; exact ENNReal.ofReal_lt_top
      · have := hf x hx.1 hM
        rw [zero_mul] at this
        exact absurd hx.2 (not_lt.2 (this.trans ht.le))
    have hnull : μ E = 0 := by
      by_contra hne
      have hpos : 0 < μ E := pos_iff_ne_zero.2 hne
      obtain ⟨ε, hε0, hε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hpos
      set c := ((D : ℝ≥0∞) ^ 2 * ENNReal.ofReal G).toReal
      have hεpos : (0 : ℝ) < ε := by exact_mod_cast hε0
      set s : ℝ := c / ε + 1
      have hs : 0 < s := by positivity
      have h1 := (mul_le_mul' (le_refl (ENNReal.ofReal s)) (measure_mono (hsub s hs))).trans (hweak s hs)
      have h2 : ENNReal.ofReal s * (ε : ℝ≥0∞) ≤ ENNReal.ofReal s * μ E :=
        mul_le_mul' (le_refl _) hε.le
      have h3 := h2.trans h1
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hs.le] at h3
      have h4 := (ENNReal.ofReal_le_iff_le_toReal hDG).1 h3
      have : s * ε = c + ε := by simp only [s]; field_simp
      linarith
    rw [Real.zero_rpow hq0.ne', mul_zero, mul_zero, ENNReal.ofReal_zero]
    exact le_of_eq_of_le (by rw [hnull, mul_zero]) le_rfl
  · set s : ℝ := (t / H) ^ q with hs
    have hs0 : 0 < s := Real.rpow_pos_of_pos (div_pos ht hH') _
    have hsub : E ⊆ {x | x ∈ eball p (ENNReal.ofReal R) ∧
        ENNReal.ofReal s < localMaximalFunction μ F R x} := by
      intro x hx
      refine ⟨hx.1, ?_⟩
      by_cases hM : localMaximalFunction μ F R x = ∞
      · rw [hM]; exact ENNReal.ofReal_lt_top
      · rw [ENNReal.ofReal_lt_iff_lt_toReal hs0.le hM]
        have h1 := hf x hx.1 hM
        set m := (localMaximalFunction μ F R x).toReal with hm
        have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
        have h2 : t / H < m ^ (1 - 1 / (n : ℝ)) := by
          rw [div_lt_iff₀ hH']; linarith [hx.2]
        calc s = (t / H) ^ q := rfl
          _ < (m ^ (1 - 1 / (n : ℝ))) ^ q :=
              Real.rpow_lt_rpow (div_pos ht hH').le h2 hq0
          _ = m := by
              rw [← Real.rpow_mul hm0, mul_comm, hqm, Real.rpow_one]
    have htq : t ^ q = s * H ^ q := by
      rw [hs, Real.div_rpow ht.le hH'.le]
      have : 0 < H ^ q := Real.rpow_pos_of_pos hH' _
      field_simp
    have hHq : 0 ≤ H ^ q := Real.rpow_nonneg hH'.le _
    calc ENNReal.ofReal (t ^ q) * μ E = ENNReal.ofReal (H ^ q) * (ENNReal.ofReal s * μ E) := by
          rw [htq, ENNReal.ofReal_mul hs0.le]; ring
      _ ≤ ENNReal.ofReal (H ^ q) * ((D : ℝ≥0∞) ^ 2 * ENNReal.ofReal G) :=
          mul_le_mul' (le_refl _) ((mul_le_mul' (le_refl _) (measure_mono hsub)).trans (hweak s hs0))
      _ = ENNReal.ofReal (D ^ 2 * (G * H ^ q)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hG0, ENNReal.ofReal_pow
            D.coe_nonneg, ENNReal.ofReal_coe_nnreal]
          ring

end RicciGeometry
