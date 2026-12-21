--
module

public import ReifenbergCheegerColding.Frozen.OldLevelAtlas
public import ReifenbergCheegerColding.Frozen.LocalLevelData
public import ReifenbergCheegerColding.Frozen.GlueChartGauge
public import ReifenbergCheegerColding.Frozen.GluedLevel
public import ReifenbergCheegerColding.Frozen.GHChartPair
public import ReifenbergCheegerColding.Local.InterscaleStep
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.Linarith

@[expose] public section

open Set Metric
open scoped ENNReal ContDiff

universe u

namespace ReifenbergCheegerColding

/-- Localized interscale step of Gigli--Violo §5.5 (Lemmas 5.23--5.27 and
the proof of Lemma 5.22, PDF pp. 27--34 of the Gigli--Violo paper) and §5.6 b)--d),
carrier-free, in the original metric `d` at old scale `H` and new scale `H/2`.

Constants `C, ε₄` depend only on `n`, the colour count `N`, the closeness constant `κ` and the
glued-level constant `C₂`, and precede all data.  The old level is an arbitrary
`IsOldLevelAtlas` (a level given by `IsLocalLevelData` and `IsGluedLevel`, or the single-chart level 0); the new level is a level at
scale `H/2` (`IsLocalLevelData` and `IsGluedLevel`).  `Dc` is the centre offset: every new net
point lies within `Dc` of an old chart centre.  The explicit smallness/radius hypotheses are
numerals plus `εo, εn ≤ ε₄`; the margin `H` absorbs every `C(εo+εn)H` error term.

Output: a map `h : W_o → W_n` with, for old points whose position lies in the stated
`closedBall z₀ s` regions (`h` is arbitrary elsewhere): (ii) position movement
(Lemma 5.27); (iii) two-sided multiplicativity of `ρ` (§5.6 b); (iv) position-restricted
local injectivity (chart form of the proof of Lemma 5.22); (v) interior
surjectivity with the movement of the preimage (end of Lemma 5.26, with a repair).
Global injectivity, global surjectivity and the chart form
`h (ϕ_j x) = ψ_j (H_j x)` are not outputs. -/
theorem exists_local_interscale_step (n N : ℕ) (κ C₂ : ℝ) (hκ : 0 ≤ κ) (hC₂ : 0 < C₂) :
    ∃ C ε₄ : ℝ, 0 < C ∧ 0 < ε₄ ∧
    ∀ (Z : Type u) [MetricSpace Z] (z₀ : Z) (εo εn εp s H hd Ra Rl Dc : ℝ),
      0 ≤ εo → 0 < εn → εo ≤ ε₄ → εn ≤ ε₄ → 0 ≤ s →
      ∀ (hH : 0 < H) (hRa : 0 < Ra),
      8 * hd ≤ Ra → Dc + 21 * H ≤ Ra → Dc + 5 * H ≤ 8 * hd → Dc + 2 * H ≤ Rl * H →
      εp * Ra ≤ 200 * εo * H →
      ∀ (To : Set Z) (Go : SimpleGraph To)
        (βo : (j : To) → Metric.ball (j : Z) Ra →
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra)
        (αo : (j : To) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra →
          Metric.ball (j : Z) Ra)
        (Ao : {A : (a b : To) → Go.Adj a b →
            (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) //
          ∀ (a b : To) (hab : Go.Adj a b), A b a hab.symm = (A a b hab).symm})
        (Fo : {F : (a b : To) → Go.Adj a b →
            (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
          ∀ (a b : To) (hab : Go.Adj a b), F b a hab.symm = (F a b hab).symm})
        (Wo : Type u)
        (po : (j : To) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd) → Wo)
        (fo : Wo → Z) (ρo : Wo → Wo → ℝ),
      ((∃ a b : To, Go.Adj a b) → 8 * hd ≤ 44 * H) →
      IsOldLevelAtlas n z₀ κ C₂ εo εp s H hd Ra Rl hRa To Go βo αo Ao Fo po fo ρo →
      ∀ (Tn : Set Z) (Gn : SimpleGraph Tn) (cn : Tn → Fin N)
        (βn : (j : Tn) → Metric.ball (j : Z) (200 * (H / 2)) →
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * (H / 2)))
        (αn : (j : Tn) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * (H / 2)) →
          Metric.ball (j : Z) (200 * (H / 2)))
        (An : {A : (a b : Tn) → Gn.Adj a b →
            (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) //
          ∀ (a b : Tn) (hab : Gn.Adj a b), A b a hab.symm = (A a b hab).symm})
        (Fn : {F : (a b : Tn) → Gn.Adj a b →
            (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
          ∀ (a b : Tn) (hab : Gn.Adj a b), F b a hab.symm = (F a b hab).symm})
        (Wn : Type u)
        (pn : (j : Tn) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * (H / 2)) → Wn)
        (fn : Wn → Z) (ρn : Wn → Wn → ℝ),
      IsLocalLevelData n z₀ κ εn s (H / 2) (half_pos hH) Tn Gn cn βn αn An Fn →
      IsGluedLevel n z₀ κ C₂ εn s (H / 2) Tn Gn cn αn Fn pn fn ρn →
      (∀ j : Tn, ∃ k : To, dist (j : Z) (k : Z) ≤ Dc) →
      ∃ h : Wo → Wn,
        (∀ w : Wo, fo w ∈ Metric.closedBall z₀ s →
          dist (fn (h w)) (fo w) ≤ C * (εo + εn) * H) ∧
        (∀ w₁ w₂ : Wo, fo w₁ ∈ Metric.closedBall z₀ (s - H) →
          fo w₂ ∈ Metric.closedBall z₀ (s - H) →
          (1 + C * (εo + εn))⁻¹ * ρo w₁ w₂ ≤ ρn (h w₁) (h w₂) ∧
          ρn (h w₁) (h w₂) ≤ (1 + C * (εo + εn)) * ρo w₁ w₂) ∧
        (∀ w₁ w₂ : Wo, fo w₁ ∈ Metric.closedBall z₀ (s - H) →
          fo w₂ ∈ Metric.closedBall z₀ s → h w₁ = h w₂ → w₁ = w₂) ∧
        (∀ w' : Wn, fn w' ∈ Metric.closedBall z₀ s →
          ∃ w : Wo, h w = w' ∧ dist (fo w) (fn w') ≤ C * (εo + εn) * H) :=
--
by exact ReifenbergCheegerColding.local_interscale_step_proof n N κ C₂ hκ hC₂
--
--
end ReifenbergCheegerColding
--
