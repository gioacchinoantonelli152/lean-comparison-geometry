module

public import RicciGeometry.Comparison.CalabiYauAux

/-!
# Theorem 10.1(2) (Calabi–Yau): linear volume growth

Lecture notes, Theorem 10.1(2), p. 54: for `M` complete noncompact with `Ric ≥ 0` and `p ∈ M` there
is a constant `C(M, p)` with `|B_r(p)| ≥ C r` for every `r ≥ 1`.

Readings: `n ≥ 1` (as in the Bishop–Gromov entries); `M` connected (author's convention,
stated as `[ConnectedSpace M]`); `|·|` the Riemannian volume (`IsRiemannianVolume`), balls open;
the constant is `C > 0` (otherwise the statement is vacuous); noncompact is `¬ CompactSpace M`.

Proof as in the notes: for `R > 1` pick `q` with `d(p, q) = R`; then `B₁(p)` is disjoint from
`B_{R-1}(q)` and contained in `B_{R+1}(q) ⊆ B_{2R+1}(p)`; Bishop–Gromov gives
`|B_{R-1}(q)| ≥ α ⁿ |B_{R+1}(q)|` with `α = (R-1)/(R+1)` and `1 - αⁿ ≤ n (1 - α)`; hence
`(R + 1) |B₁(p)| ≤ 2 n |B_{2R+1}(p)|`.
-/

@[expose] public section

noncomputable section

open Set Filter Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff Real Topology

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M]

/-- The key estimate: `(R + 1) |B₁(p)| ≤ 2 n |B_{2R+1}(p)|` for `R > 1`, when `d(p, q) = R`. -/
theorem calabiYau_key (hn : 1 ≤ n) (hRic : RicciGE n M 0) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p q : M) {R : ℝ} (hR : 1 < R) (hq : distFn p q = R) :
    (R + 1) * ballVol μ p 1 ≤ 2 * n * ballVol μ p (2 * R + 1) := by
  have hR1 : 0 < R - 1 := by linarith
  have hR2 : 0 < R + 1 := by linarith
  -- disjoint inclusion
  have hdisj : Disjoint (eball p (ENNReal.ofReal 1)) (eball q (ENNReal.ofReal (R - 1))) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [mem_eball_ofReal_iff_distFn] at hx hx'
    have := distFn_le_add_distFn p x q
    have h2 := distFn_comm_of_connected q x
    linarith
  have hsub : eball p (ENNReal.ofReal 1) ∪ eball q (ENNReal.ofReal (R - 1)) ⊆
      eball q (ENNReal.ofReal (R + 1)) := by
    intro x hx
    rw [mem_eball_ofReal_iff_distFn]
    rcases hx with hx | hx
    · rw [mem_eball_ofReal_iff_distFn] at hx
      have := distFn_le_add_distFn q p x
      rw [distFn_comm_of_connected q p, hq] at this
      linarith [distFn_comm_of_connected p x]
    · rw [mem_eball_ofReal_iff_distFn] at hx; linarith
  have h1 : μ (eball p (ENNReal.ofReal 1)) + μ (eball q (ENNReal.ofReal (R - 1))) ≤
      μ (eball q (ENNReal.ofReal (R + 1))) := by
    rw [← measure_union hdisj isOpen_eball.measurableSet]
    exact measure_mono hsub
  have h1' : ballVol μ p 1 + ballVol μ q (R - 1) ≤ ballVol μ q (R + 1) := by
    have := ENNReal.toReal_mono (measure_eball_lt_top_of_connected hμ q (R + 1)) h1
    rwa [ENNReal.toReal_add (measure_eball_lt_top_of_connected hμ p 1)
      (measure_eball_lt_top_of_connected hμ q (R - 1))] at this
  -- ball inclusion
  have h2 : ballVol μ q (R + 1) ≤ ballVol μ p (2 * R + 1) := by
    refine ENNReal.toReal_mono (measure_eball_lt_top_of_connected hμ p _) (measure_mono ?_)
    intro x hx
    rw [mem_eball_ofReal_iff_distFn] at hx ⊢
    have := distFn_le_add_distFn p q x
    rw [hq] at this
    linarith
  -- Bishop–Gromov
  have h3 := ballVol_mul_pow_le hn hRic hμ q hR1 (show R - 1 ≤ R + 1 by linarith)
  have hA := ballVol_nonneg μ q (R + 1)
  have hb : 0 < (R + 1) ^ n := pow_pos hR2 n
  have hα : ballVol μ q (R + 1) * ((R - 1) / (R + 1)) ^ n ≤ ballVol μ q (R - 1) := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ hb]
    exact h3
  have hbern := one_sub_pow_le n (α := (R - 1) / (R + 1)) (div_nonneg hR1.le hR2.le)
    ((div_le_one hR2).2 (by linarith))
  have e : 1 - (R - 1) / (R + 1) = 2 / (R + 1) := by field_simp; ring
  rw [e] at hbern
  have h4 : ballVol μ p 1 ≤ ballVol μ q (R + 1) * (n * (2 / (R + 1))) := by
    have : ballVol μ q (R + 1) * (1 - ((R - 1) / (R + 1)) ^ n) ≤
        ballVol μ q (R + 1) * (n * (2 / (R + 1))) :=
      mul_le_mul_of_nonneg_left hbern hA
    nlinarith
  have h5 : (R + 1) * ballVol μ p 1 ≤ 2 * n * ballVol μ q (R + 1) := by
    have := mul_le_mul_of_nonneg_left h4 hR2.le
    have e2 : (R + 1) * (ballVol μ q (R + 1) * (↑n * (2 / (R + 1)))) =
        2 * n * ballVol μ q (R + 1) := by field_simp
    linarith
  have hn0 : (0 : ℝ) ≤ 2 * n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 hn0]

/-- **Theorem 10.1(2) (Calabi–Yau)**, p. 54: `M` complete, connected, noncompact, `Ric ≥ 0`
(`n ≥ 1`), `μ` its Riemannian volume, `p ∈ M`. There is `C > 0` with `μ(B_r(p)) ≥ C r` for all
`r ≥ 1`. -/
theorem exists_pos_mul_le_measure_eball_of_ricciGE_zero (hn : 1 ≤ n) (hRic : RicciGE n M 0)
    (hnc : ¬ CompactSpace M) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → ENNReal.ofReal (C * r) ≤ μ (eball p (ENNReal.ofReal r)) := by
  have hV1 : 0 < ballVol μ p 1 := ballVol_pos hμ p one_pos
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨ballVol μ p 1 / (12 * n), by positivity, fun r hr ↦ ?_⟩
  rw [← ENNReal.ofReal_toReal (measure_eball_lt_top_of_connected hμ p r)]
  refine ENNReal.ofReal_le_ofReal ?_
  change _ ≤ ballVol μ p r
  by_cases h3 : r ≤ 3
  · have h := ballVol_mono hμ p hr
    have : ballVol μ p 1 / (12 * n) * r ≤ ballVol μ p 1 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    linarith
  · push Not at h3
    set R := (r - 1) / 2 with hRdef
    have hR : 1 < R := by rw [hRdef]; linarith
    obtain ⟨q, hq⟩ := exists_distFn_eq n hnc p (show 0 ≤ R by linarith)
    have key := calabiYau_key hn hRic hμ p q hR hq
    have e : 2 * R + 1 = r := by rw [hRdef]; ring
    rw [e] at key
    have e2 : R + 1 = (r + 1) / 2 := by rw [hRdef]; ring
    rw [e2] at key
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith

end RicciGeometry
