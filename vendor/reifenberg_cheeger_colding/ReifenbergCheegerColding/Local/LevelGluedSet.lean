module

public import ReifenbergCheegerColding.Frozen.LocalLevelData
public import ReifenbergCheegerColding.Frozen.GlueChartGauge
public import ReifenbergCheegerColding.Frozen.GluedLevel
public import ReifenbergCheegerColding.Local.GluedCarrier
public import ReifenbergCheegerColding.Local.GluedPositionGauge
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.Linarith

/-! Provider for the approved carrier-free glued level set (anchor A2,
`local_level_glued_set_v1`, Gigli–Violo §§5.2.6–5.4). -/

@[expose] public section

open Set Metric
open scoped ENNReal ContDiff

universe u

namespace ReifenbergCheegerColding

/-- Provider for `local_level_glued_set_v1`, assembled with
`C₂ := 4κ + 10400` and `ε₂ := 1/(100 (C₂ + 5600))`. -/
theorem local_level_glued_set_proof (n : ℕ) (κ : ℝ) (hκ : 0 ≤ κ) :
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
          IsGluedLevel n z₀ κ C₂ ε s h T G c α F p f ρ := by
  refine ⟨4 * κ + 10400, 1 / (100 * (4 * κ + 10400 + 5600)), by positivity, by positivity, ?_, ?_⟩
  · have h1 : 0 < 4 * κ + 10400 + 5600 := by positivity
    rw [show (4 * κ + 10400 + 5600) * (1 / (100 * (4 * κ + 10400 + 5600))) = 1 / 100 by
      field_simp]
  intro Z _ z₀ ε hε hεle s h hh N T G c β α A F hP
  have h1 : 0 < 4 * κ + 10400 + 5600 := by positivity
  have hsmall : (4 * κ + 10400 + 5600) * ε ≤ 1 / 100 := by
    calc (4 * κ + 10400 + 5600) * ε ≤ (4 * κ + 10400 + 5600) * (1 / (100 * (4 * κ + 10400 + 5600))) :=
          mul_le_mul_of_nonneg_left hεle h1.le
      _ = 1 / 100 := by field_simp
  obtain ⟨W, p, h1', h2, h3, h4, h10⟩ := exists_glued_carrier n z₀ κ ε s h hh hκ hε T G c β α A F hP
  obtain ⟨f, ρ, h5, h6, h7, h8, h9, h11, h12, h13⟩ :=
    exists_glued_position_gauge n z₀ κ ε s h hh hκ hε hsmall T G c β α A F hP p h2 h3
  exact ⟨W, p, f, ρ, h1', h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

end ReifenbergCheegerColding
