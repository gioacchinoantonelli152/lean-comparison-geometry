--
module

public import ReifenbergCheegerColding.Frozen.LocalLevelData
public import ReifenbergCheegerColding.Frozen.GlueChartGauge
public import ReifenbergCheegerColding.Frozen.GluedLevel
public import ReifenbergCheegerColding.Local.LevelGluedSet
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

/-- **A2.** Carrier-free glued level set and chart gauge: Gigli--Violo §5.2.6 (the glued
set `W` of (5.27)--(5.28)), §5.3 Lemmas 5.16--5.19 (position map, chart independence,
chart localization), §5.4 (5.35) and Lemma 5.21 (pseudo-distance), and §5.6 c)
(`sources/GigliViolo.pdf` PDF pp. 21--27), in the original metric `d` at scale `h`
(no dilation), with the carrier replaced by an arbitrary type `W` (no topology,
manifold structure, connectedness or Riemannian metric is constructed or assumed).

Constants `C₂, ε₂` depend only on `n` and on the closeness/tie constant `κ`, and precede
`Z, z₀, ε, s, h` and the level data. For every `ε ≤ ε₂` and every level data
(`IsLocalLevelData`: the output of the sealed A1 together with Theorem 7.5) there is a type
`W : Type u` with charts `p`, position map `f` and pseudo-distance `ρ` satisfying
`IsGluedLevel`. -/
theorem exists_local_level_glued_set (n : ℕ) (κ : ℝ) (hκ : 0 ≤ κ) :
    ∃ C₂ ε₂ : ℝ, 0 < C₂ ∧ 0 < ε₂ ∧ (C₂ + 5600) * ε₂ ≤ 1 / 100 ∧
    ∀ (Z : Type u) [MetricSpace Z] (z₀ : Z) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      ∀ (s h : ℝ) (hh : 0 < h) (N : ℕ) (T : Set Z) (G : SimpleGraph T) (c : T → Fin N)
        (β : (j : T) → Metric.ball (j : Z) (200 * h) →
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h))
        (α : (j : T) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h) →
          Metric.ball (j : Z) (200 * h))
        (A : {A : (a b : T) → G.Adj a b →
            (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) //
          ∀ (a b : T) (hab : G.Adj a b), A b a hab.symm = (A a b hab).symm})
        (F : {F : (a b : T) → G.Adj a b →
            (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
          ∀ (a b : T) (hab : G.Adj a b), F b a hab.symm = (F a b hab).symm}),
        IsLocalLevelData n z₀ κ ε s h hh T G c β α A F →
        ∃ (W : Type u)
          (p : (j : T) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h) → W)
          (f : W → Z) (ρ : W → W → ℝ),
          IsGluedLevel n z₀ κ C₂ ε s h T G c α F p f ρ :=
--
by exact ReifenbergCheegerColding.local_level_glued_set_proof n κ hκ
--
--
end ReifenbergCheegerColding
--
