module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The chain of balls (geometry)

Abstract extended-pseudometric level. For `x ∈ B_R(p)` and a unit-speed segment from `x` to `p`
(hypothesis `HedbergSegments`) we construct the centres `z_i` and the radii
`s_i = (3/4)^i s₀` of the Hedberg chain (`IsHedbergChain`):

* `d(x,p) > R/4`: `s₀ = d(x,p)`, `z_i = γ(s_i)` (so `z₀ = p`, `d(x, z_i) = s_i`,
  `d(z_i, p) = d − s_i`, `d(z_i, z_{i+1}) = s_i/4`);
* `d(x,p) ≤ R/4`: `s₀ = R/8`, `z_i = x`.

In both cases `B(z_i, s_i) ⊆ B_R(p)`, `d(z₀, p) ≤ R/4` and `R/8 ≤ s₀ < R`.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped ENNReal

namespace RicciGeometry

variable {X : Type*} [PseudoEMetricSpace X]

/-- **(seg)**: every `x ∈ B_R(p)` is joined to `p` by a unit-speed segment (the metric form of
`IsUnitSegment x p γ`). -/
def HedbergSegments (p : X) (R : ℝ) : Prop :=
  ∀ x ∈ eball p (ENNReal.ofReal R), ∃ γ : ℝ → X, γ 0 = x ∧ γ (edist x p).toReal = p ∧
    ∀ s ∈ Icc 0 (edist x p).toReal, ∀ t ∈ Icc 0 (edist x p).toReal,
      edist (γ s) (γ t) = ENNReal.ofReal |s - t|

/-- The geometric properties of the Hedberg chain `z_i`, `s_i = (3/4)^i s₀`. -/
def IsHedbergChain (p x : X) (R s₀ : ℝ) (z : ℕ → X) : Prop :=
  R / 8 ≤ s₀ ∧ s₀ < R ∧ edist (z 0) p ≤ ENNReal.ofReal (R / 4) ∧
    (∀ i, edist (z i) p ≤ ENNReal.ofReal (R - (3 / 4) ^ i * s₀)) ∧
    (∀ i, edist x (z i) ≤ ENNReal.ofReal ((3 / 4) ^ i * s₀)) ∧
    (∀ i, edist (z i) (z (i + 1)) ≤ ENNReal.ofReal ((3 / 4) ^ i * s₀ / 4))

/-- A ball around `z` of radius `b` lies in the ball around `w` of radius `c` when
`d(z,w) ≤ a` and `a + b ≤ c`. -/
theorem eball_subset_eball_of_edist_le {z w : X} {a b c : ℝ} (h : edist z w ≤ ENNReal.ofReal a)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a + b ≤ c) :
    eball z (ENNReal.ofReal b) ⊆ eball w (ENNReal.ofReal c) := by
  intro y hy
  rw [mem_eball] at hy ⊢
  calc edist y w ≤ edist y z + edist z w := edist_triangle _ _ _
    _ < ENNReal.ofReal b + ENNReal.ofReal a :=
        ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h) hy h
    _ = ENNReal.ofReal (b + a) := (ENNReal.ofReal_add hb ha).symm
    _ ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal (by linarith)

theorem exists_hedbergChain {p : X} {R : ℝ} (hR : 0 < R) (hseg : HedbergSegments p R) {x : X}
    (hx : x ∈ eball p (ENNReal.ofReal R)) : ∃ (s₀ : ℝ) (z : ℕ → X), IsHedbergChain p x R s₀ z := by
  have hxR : edist x p < ENNReal.ofReal R := hx
  have hne : edist x p ≠ ∞ := ne_top_of_lt hxR
  set D := (edist x p).toReal with hD
  have hDe : edist x p = ENNReal.ofReal D := (ENNReal.ofReal_toReal hne).symm
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hDR : D < R := by
    have := (ENNReal.toReal_lt_toReal hne ENNReal.ofReal_ne_top).2 hxR
    rwa [ENNReal.toReal_ofReal hR.le] at this
  have hpow : ∀ i : ℕ, (0 : ℝ) < (3 / 4) ^ i ∧ (3 / 4 : ℝ) ^ i ≤ 1 := fun i ↦
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  by_cases hcase : R / 4 < D
  · obtain ⟨γ, h0, hDp, hiso⟩ := hseg x hx
    have hmem : ∀ i : ℕ, (3 / 4 : ℝ) ^ i * D ∈ Icc 0 D := fun i ↦
      ⟨by have := (hpow i).1; positivity, by nlinarith [(hpow i).2]⟩
    have hD' : D ∈ Icc 0 D := ⟨hD0, le_rfl⟩
    have hzero : (0 : ℝ) ∈ Icc 0 D := ⟨le_rfl, hD0⟩
    refine ⟨D, fun i ↦ γ ((3 / 4) ^ i * D), by linarith, hDR, ?_, ?_, ?_, ?_⟩
    · simp only [pow_zero, one_mul]
      rw [hDp]; simp
    · intro i
      rw [← hDp, hiso _ (hmem i) _ hD']
      apply ENNReal.ofReal_le_ofReal
      rw [abs_of_nonpos (by nlinarith [(hpow i).2])]
      linarith
    · intro i
      rw [← h0, hiso _ hzero _ (hmem i)]
      apply ENNReal.ofReal_le_ofReal
      rw [zero_sub, abs_neg, abs_of_nonneg (hmem i).1]
    · intro i
      rw [hiso _ (hmem i) _ (hmem (i + 1))]
      apply ENNReal.ofReal_le_ofReal
      have := (hpow i).1
      rw [pow_succ, abs_of_nonneg (by nlinarith)]
      nlinarith
  · replace hcase := not_lt.1 hcase
    refine ⟨R / 8, fun _ ↦ x, le_rfl, by linarith, ?_, ?_, ?_, ?_⟩
    · rw [hDe]; exact ENNReal.ofReal_le_ofReal hcase
    · intro i
      rw [hDe]; apply ENNReal.ofReal_le_ofReal
      nlinarith [(hpow i).2]
    · intro i
      simp
    · intro i
      simp

end RicciGeometry
