module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.EMetricSpace.Basic

/-!
# Packing in `ℓ²` products with a compact factor

In `WithLp 2 (N × 𝔼 d)` with `N` compact, a `δ`-separated finite set whose `𝔼 d`-components lie in a
ball of radius `r` has at most `C(N, d, δ) · (1 + r)^d` points (`prod_card_le_of_separated`), and
`(2R+1)^b ≤ C (1+R)^d` for all `R ∈ ℕ` forces `b ≤ d` (`le_of_pow_le_mul_pow`).
`le_of_separated_growth` combines both for the orbit-counting argument.
-/

@[expose] public section

noncomputable section

open Set Metric Finset
open scoped ENNReal NNReal

universe v

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Two points of an `ℓ²` product whose factors are `δ/2`-close have distance `< δ`. -/
theorem edist_lt_of_factors {N : Type v} [PseudoEMetricSpace N] {d : ℕ} {δ : ℝ}
    (p q : WithLp 2 (N × 𝔼 d)) (h1 : edist p.fst q.fst < ENNReal.ofReal (δ / 2))
    (h2 : edist p.snd q.snd ≤ ENNReal.ofReal (δ / 2)) : edist p q < ENNReal.ofReal δ := by
  have hpos : 0 < ENNReal.ofReal (δ / 2) := lt_of_le_of_lt bot_le h1
  have hδ0 : 0 ≤ δ := by
    have := ENNReal.ofReal_pos.mp hpos
    linarith
  set x : ℝ≥0∞ := ENNReal.ofReal (δ / 2) with hx
  have hxtop : x ≠ ⊤ := ENNReal.ofReal_ne_top
  have hδ : ENNReal.ofReal δ = x + x := by
    rw [hx, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring
  have hlt : edist p.fst q.fst ^ 2 + edist p.snd q.snd ^ 2 < ENNReal.ofReal δ ^ 2 := by
    have h3 : edist p.fst q.fst ^ 2 < x ^ 2 := ENNReal.pow_lt_pow_left (by norm_num) h1
    have h4 : edist p.snd q.snd ^ 2 ≤ x ^ 2 := pow_le_pow_left' h2 2
    calc _ < x ^ 2 + x ^ 2 := ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (ENNReal.pow_ne_top hxtop) h4) h3 h4
      _ ≤ (x ^ 2 + x ^ 2) + (x ^ 2 + x ^ 2) := le_self_add
      _ = ENNReal.ofReal δ ^ 2 := by rw [hδ]; ring
  rw [WithLp.prod_edist_eq_add (p := 2) (by norm_num) p q, ENNReal.toReal_ofNat]
  simp only [ENNReal.rpow_two]
  calc _ < (ENNReal.ofReal δ ^ 2) ^ (1 / 2 : ℝ) := ENNReal.rpow_lt_rpow hlt (by norm_num)
    _ = ENNReal.ofReal δ := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- **Packing in `N ×_{ℓ²} ℝ^d`** (`N` compact): a finite `δ`-separated set whose `𝔼 d`-components lie
in the closed ball of radius `r` about `c` has at most `C (1 + r)^d` points, with `C` depending only on
`N`, `d`, `δ`. -/
theorem prod_card_le_of_separated (N : Type v) [EMetricSpace N] [CompactSpace N] (d : ℕ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : 𝔼 d) (r : ℝ), 0 ≤ r → ∀ S : Finset (WithLp 2 (N × 𝔼 d)),
      (∀ p ∈ S, ‖p.snd - c‖ ≤ r) →
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → ENNReal.ofReal δ ≤ edist p q) →
      (S.card : ℝ) ≤ C * (1 + r) ^ d := by
  classical
  obtain ⟨t, htfin, htcov⟩ := EMetric.totallyBounded_iff.mp
    (isCompact_univ (X := N)).totallyBounded (ENNReal.ofReal (δ / 4))
    (ENNReal.ofReal_pos.mpr (by positivity))
  set s : ℝ := δ / (2 * (d + 1)) with hs_def
  have hs : 0 < s := by positivity
  set T := htfin.toFinset with hT
  set K : ℝ := 2 / s + 2 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨((T.card : ℝ) + 1) * K ^ d, by positivity, ?_⟩
  intro c r hr S hS hsep
  have hz : ∀ p : WithLp 2 (N × 𝔼 d), ∃ z ∈ t, p.fst ∈ Metric.eball z (ENNReal.ofReal (δ / 4)) :=
    fun p => by simpa using htcov (Set.mem_univ p.fst)
  choose z hzt hzb using hz
  let f : WithLp 2 (N × 𝔼 d) → N × (Fin d → ℤ) := fun p => (z p, fun i => ⌊p.snd i / s⌋)
  let I : Finset (N × (Fin d → ℤ)) :=
    T ×ˢ Fintype.piFinset (fun i : Fin d => Finset.Icc ⌊(c i - r) / s⌋ ⌊(c i + r) / s⌋)
  have hfI : ∀ p ∈ S, f p ∈ I := by
    intro p hp
    have hcoord : ∀ i, |p.snd i - c i| ≤ r := fun i => by
      have := PiLp.norm_apply_le (p.snd - c) i
      simpa using this.trans (hS p hp)
    simp only [I, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc, f]
    refine ⟨htfin.mem_toFinset.mpr (hzt p), fun i => ⟨?_, ?_⟩⟩
    · exact Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hcoord i)).1])
        hs.le)
    · exact Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hcoord i)).2])
        hs.le)
  have hinj : Set.InjOn f (S : Set (WithLp 2 (N × 𝔼 d))) := by
    intro p hp q hq hpq
    by_contra hne
    have hsep' := hsep p hp q hq hne
    have hzz : z p = z q := congrArg Prod.fst hpq
    have hfl : ∀ i, ⌊p.snd i / s⌋ = ⌊q.snd i / s⌋ := fun i => congrFun (congrArg Prod.snd hpq) i
    have h1 : edist p.fst q.fst < ENNReal.ofReal (δ / 2) := by
      have a1 := hzb p
      have a2 := hzb q
      rw [← hzz] at a2
      rw [Metric.mem_eball] at a1 a2
      calc edist p.fst q.fst ≤ edist p.fst (z p) + edist (z p) q.fst := edist_triangle _ _ _
        _ < ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4) := by
          rw [edist_comm (z p)]
          exact ENNReal.add_lt_add a1 a2
        _ = ENNReal.ofReal (δ / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
    have hcoord : ∀ i, (p.snd i - q.snd i) ^ 2 ≤ s ^ 2 := fun i => by
      have := Int.abs_sub_lt_one_of_floor_eq_floor (hfl i)
      rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at this
      exact sq_le_sq.mpr (by rw [abs_of_pos hs]; exact this.le)
    have hds : (d : ℝ) * s ≤ δ / 2 := by
      have : s * ((d : ℝ) + 1) = δ / 2 := by rw [hs_def]; field_simp
      nlinarith
    have hs2 : s ≤ δ / 2 := by
      have : s * ((d : ℝ) + 1) = δ / 2 := by rw [hs_def]; field_simp
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      nlinarith
    have h2 : edist p.snd q.snd ≤ ENNReal.ofReal (δ / 2) := by
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [EuclideanSpace.dist_eq, Real.sqrt_le_iff]
      simp only [Real.dist_eq, sq_abs]
      refine ⟨by positivity, ?_⟩
      calc ∑ i, (p.snd i - q.snd i) ^ 2 ≤ ∑ _i : Fin d, s ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
        _ = (d * s) * s := by simp; ring
        _ ≤ (δ / 2) * (δ / 2) := mul_le_mul hds hs2 hs.le (by positivity)
        _ = (δ / 2) ^ 2 := by ring
    exact absurd (edist_lt_of_factors p q h1 h2) (not_lt.mpr hsep')
  have hcard : S.card ≤ I.card := Finset.card_le_card_of_injOn f hfI hinj
  have hI : (I.card : ℝ) ≤ T.card * (2 * r / s + 2) ^ d := by
    simp only [I, Finset.card_product, Fintype.card_piFinset, Int.card_Icc, Nat.cast_mul,
      Nat.cast_prod]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hfac : ∀ i : Fin d,
        ((⌊(c i + r) / s⌋ + 1 - ⌊(c i - r) / s⌋).toNat : ℝ) ≤ 2 * r / s + 2 := by
      intro i
      have hab : ⌊(c i - r) / s⌋ ≤ ⌊(c i + r) / s⌋ :=
        Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hs.le)
      have hnn : 0 ≤ ⌊(c i + r) / s⌋ + 1 - ⌊(c i - r) / s⌋ := by linarith
      have hcast : (((⌊(c i + r) / s⌋ + 1 - ⌊(c i - r) / s⌋).toNat : ℕ) : ℝ) =
          ((⌊(c i + r) / s⌋ : ℝ) + 1 - ⌊(c i - r) / s⌋) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]; push_cast; ring
      rw [hcast]
      have e1 := Int.floor_le ((c i + r) / s)
      have e2 := Int.lt_floor_add_one ((c i - r) / s)
      have e3 : (c i + r) / s - (c i - r) / s = 2 * r / s := by field_simp; ring
      linarith
    calc _ ≤ ∏ _i : Fin d, (2 * r / s + 2) :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hfac i)
      _ = _ := by simp
  have hKb : 2 * r / s + 2 ≤ K * (1 + r) := by
    have : K * (1 + r) = 2 / s + 2 / s * r + 2 + 2 * r := by rw [hK]; ring
    have h2 : 2 * r / s = 2 / s * r := by ring
    rw [h2, this]
    have : 0 < 2 / s := by positivity
    linarith
  calc (S.card : ℝ) ≤ I.card := by exact_mod_cast hcard
    _ ≤ T.card * (2 * r / s + 2) ^ d := hI
    _ ≤ ((T.card : ℝ) + 1) * (K * (1 + r)) ^ d := by
      refine mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hKb d) (by positivity)
        (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- If `(2R+1)^b ≤ C (1+R)^d` for all `R ∈ ℕ`, then `b ≤ d`. -/
theorem le_of_pow_le_mul_pow (b d : ℕ) (C : ℝ)
    (h : ∀ R : ℕ, ((2 * (R : ℝ) + 1)) ^ b ≤ C * (1 + R) ^ d) : b ≤ d := by
  by_contra hbd
  push Not at hbd
  obtain ⟨R, hR⟩ := exists_nat_gt C
  have h1 := h R
  have hpos : (0 : ℝ) < 1 + R := by positivity
  have h2 : ((1 : ℝ) + R) ^ b ≤ (2 * (R : ℝ) + 1) ^ b :=
    pow_le_pow_left₀ hpos.le (by linarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]) b
  have h3 : ((1 : ℝ) + R) ^ (d + 1) ≤ (1 + R) ^ b := pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]) hbd
  have h4 : ((1 : ℝ) + R) ^ d * (1 + R) ≤ C * (1 + R) ^ d := by
    rw [← pow_succ]; linarith
  have h5 : (1 + (R : ℝ)) ≤ C := by
    have := pow_pos hpos d
    nlinarith
  linarith

/-- **Growth contradiction.**  Let `F R` be finite `δ`-separated subsets of `N ×_{ℓ²} ℝ^d`
(`N` compact) with at least `(2R+1)^b` points whose `𝔼 d`-components lie within `R L` of `c`.  Then
`b ≤ d`. -/
theorem le_of_separated_growth (N : Type v) [EMetricSpace N] [CompactSpace N] (d b : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (c : 𝔼 d) (L : ℝ) (hL : 0 ≤ L) (F : ℕ → Finset (WithLp 2 (N × 𝔼 d)))
    (hcard : ∀ R : ℕ, (2 * R + 1) ^ b ≤ (F R).card)
    (hball : ∀ (R : ℕ), ∀ p ∈ F R, ‖p.snd - c‖ ≤ R * L)
    (hsep : ∀ (R : ℕ), ∀ p ∈ F R, ∀ q ∈ F R, p ≠ q → ENNReal.ofReal δ ≤ edist p q) :
    b ≤ d := by
  obtain ⟨C, hC, hpack⟩ := prod_card_le_of_separated N d hδ
  refine le_of_pow_le_mul_pow b d (C * (1 + L) ^ d) fun R ↦ ?_
  have h1 := hpack c (R * L) (by positivity) (F R) (hball R) (hsep R)
  have h2 : ((2 * (R : ℝ) + 1)) ^ b ≤ ((F R).card : ℝ) := by exact_mod_cast hcard R
  have h3 : (1 + (R : ℝ) * L) ≤ (1 + L) * (1 + R) := by
    nlinarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
  calc _ ≤ _ := h2
    _ ≤ _ := h1
    _ ≤ C * ((1 + L) * (1 + R)) ^ d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 d) hC.le
    _ = _ := by rw [mul_pow]; ring

end RicciGeometry
