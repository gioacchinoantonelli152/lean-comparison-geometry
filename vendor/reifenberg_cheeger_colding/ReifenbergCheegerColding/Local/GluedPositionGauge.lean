module

public import ReifenbergCheegerColding.Frozen.LocalLevelData
public import ReifenbergCheegerColding.Frozen.GlueChartGauge
public import ReifenbergCheegerColding.Frozen.GluedLevel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.Linarith

/-! Position map, chart gauge and pseudo-distance on any carrier with
charts satisfying clauses (2)–(3), giving clauses (5)–(9) and (11)–(13) of `IsGluedLevel`
(Gigli–Violo Lemmas 5.16–5.21, (5.35), §5.6 c)). -/

@[expose] public section

open Set Metric
open scoped ENNReal ContDiff

universe u

namespace ReifenbergCheegerColding

private theorem glueChartGauge_le (n : ℕ) {Z : Type*} (T : Set Z) {W : Type*} (h : ℝ)
    (p : (j : T) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h) → W)
    {w₁ w₂ : W} {j : T} {u₁ u₂ : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h)}
    (h1 : p j u₁ = w₁) (h2 : p j u₂ = w₂) :
    glueChartGauge n T h p w₁ w₂ ≤
      ENNReal.ofReal ‖(u₁ : EuclideanSpace ℝ (Fin n)) - (u₂ : EuclideanSpace ℝ (Fin n))‖ := by
  unfold glueChartGauge
  exact iInf_le_of_le j (iInf_le_of_le u₁ (iInf_le_of_le u₂
    (iInf_le_of_le h1 (iInf_le_of_le h2 le_rfl))))

private theorem glueChartGauge_ge (n : ℕ) {Z : Type*} (T : Set Z) {W : Type*} (h : ℝ)
    (p : (j : T) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h) → W)
    (w₁ w₂ : W) (d : ℝ≥0∞)
    (hd : ∀ (j : T) (u₁ u₂ : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h)),
      p j u₁ = w₁ → p j u₂ = w₂ →
        d ≤ ENNReal.ofReal ‖(u₁ : EuclideanSpace ℝ (Fin n)) - (u₂ : EuclideanSpace ℝ (Fin n))‖) :
    d ≤ glueChartGauge n T h p w₁ w₂ := by
  unfold glueChartGauge
  exact le_iInf fun j => le_iInf fun u₁ => le_iInf fun u₂ => le_iInf fun h1 =>
    le_iInf fun h2 => hd j u₁ u₂ h1 h2

private theorem glueChartGauge_toReal_close (n : ℕ) {Z : Type*} (T : Set Z) {W : Type*} (h : ℝ)
    (p : (j : T) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h) → W)
    (w₁ w₂ : W) (D c : ℝ)
    (hD : ∀ (j : T) (u₁ u₂ : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h)),
      p j u₁ = w₁ → p j u₂ = w₂ →
        |D - ‖(u₁ : EuclideanSpace ℝ (Fin n)) - (u₂ : EuclideanSpace ℝ (Fin n))‖| ≤ c)
    (hfin : glueChartGauge n T h p w₁ w₂ ≠ ⊤) :
    |(glueChartGauge n T h p w₁ w₂).toReal - D| ≤ c := by
  have hlt : glueChartGauge n T h p w₁ w₂ < ⊤ := lt_top_iff_ne_top.2 hfin
  have hex : ∃ (j : T) (u₁ u₂ : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h)),
      p j u₁ = w₁ ∧ p j u₂ = w₂ := by
    unfold glueChartGauge at hlt
    simp only [iInf_lt_iff] at hlt
    obtain ⟨j, u₁, u₂, h1, h2, _⟩ := hlt
    exact ⟨j, u₁, u₂, h1, h2⟩
  obtain ⟨j, u₁, u₂, h1, h2⟩ := hex
  have hle := glueChartGauge_le n T h p h1 h2
  have hupper : (glueChartGauge n T h p w₁ w₂).toReal ≤
      ‖(u₁ : EuclideanSpace ℝ (Fin n)) - (u₂ : EuclideanSpace ℝ (Fin n))‖ := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at this
  have hlower : D - c ≤ (glueChartGauge n T h p w₁ w₂).toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin]
    refine glueChartGauge_ge n T h p w₁ w₂ _ ?_
    intro k v₁ v₂ g1 g2
    refine ENNReal.ofReal_le_ofReal ?_
    have := (abs_le.1 (hD k v₁ v₂ g1 g2)).2
    linarith
  have := (abs_le.1 (hD j u₁ u₂ h1 h2)).1
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Positions, gauge and pseudo-distance on any carrier with charts
satisfying clauses (2)–(3): with `C₂ := 4 * κ + 10400` and `(C₂ + 5600) * ε ≤ 1 / 100`
there are `f` and `ρ` satisfying clauses (5)–(9) and (11)–(13) of `IsGluedLevel`. -/
theorem exists_glued_position_gauge (n : ℕ) {Z : Type u} [MetricSpace Z] (z₀ : Z)
    (κ ε s h : ℝ) (hh : 0 < h) (hκ : 0 ≤ κ) (hε : 0 ≤ ε)
    (hsmall : (4 * κ + 10400 + 5600) * ε ≤ 1 / 100) {N : ℕ}
    (T : Set Z) (G : SimpleGraph T) (c : T → Fin N)
    (β : (j : T) → Metric.ball (j : Z) (200 * h) →
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h))
    (α : (j : T) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h) →
      Metric.ball (j : Z) (200 * h))
    (A : {A : (a b : T) → G.Adj a b →
        (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : T) (hab : G.Adj a b), A b a hab.symm = (A a b hab).symm})
    (F : {F : (a b : T) → G.Adj a b →
        (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : T) (hab : G.Adj a b), F b a hab.symm = (F a b hab).symm})
    (hP : IsLocalLevelData n z₀ κ ε s h hh T G c β α A F)
    {W : Type u}
    (p : (j : T) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h) → W)
    (hcover : ∀ w : W, ∃ (j : T) (u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h)),
      p j u = w)
    (hiff : ∀ (j k : T) (u v : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h)),
      p j u = p k v ↔ (j = k ∧ u = v) ∨
        ∃ hkj : G.Adj k j,
          F.val k j hkj (u : EuclideanSpace ℝ (Fin n)) = (v : EuclideanSpace ℝ (Fin n))) :
    ∃ (f : W → Z) (ρ : W → W → ℝ),
      (∀ (j : T) (u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h))
        (u' : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h)),
        (u' : EuclideanSpace ℝ (Fin n)) = (u : EuclideanSpace ℝ (Fin n)) →
          dist (f (p j u)) (α j u' : Z) ≤ (4 * κ + 10400) * ε * h) ∧
      (∀ (j : T) (u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h)),
        dist (f (p j u)) (j : Z) < 9 * h) ∧
      (∀ (j : T) (w : W) (r : ℝ), r < 6 → dist (f w) (j : Z) < r * h →
        ∃ u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h),
          p j u = w ∧ ‖(u : EuclideanSpace ℝ (Fin n))‖ < (r + (4 * κ + 10400) * ε) * h) ∧
      (∀ w : W, f w ∈ Metric.closedBall z₀ s →
        ∃ (j : T) (u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h)),
          p j u = w ∧ ‖(u : EuclideanSpace ℝ (Fin n))‖ < (1 + (4 * κ + 10400) * ε) * h) ∧
      (∀ (j : T) (u v : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h)),
        |dist (f (p j u)) (f (p j v)) -
          ‖(u : EuclideanSpace ℝ (Fin n)) - (v : EuclideanSpace ℝ (Fin n))‖| ≤
            (4 * κ + 10400) * ε * h) ∧
      (∀ w₁ w₂ : W,
        (glueChartGauge n T h p w₁ w₂ ≤ ENNReal.ofReal (2 * h) →
          ρ w₁ w₂ = (glueChartGauge n T h p w₁ w₂).toReal) ∧
        (ENNReal.ofReal (2 * h) < glueChartGauge n T h p w₁ w₂ →
          ρ w₁ w₂ = dist (f w₁) (f w₂))) ∧
      (∀ w₁ w₂ : W, |ρ w₁ w₂ - dist (f w₁) (f w₂)| ≤ (4 * κ + 10400) * ε * h) ∧
      (∀ w₁ w₂ : W, f w₁ ∈ Metric.closedBall z₀ s →
        (ρ w₁ w₂ ≤ h ∨ glueChartGauge n T h p w₁ w₂ ≤ ENNReal.ofReal h) →
          glueChartGauge n T h p w₁ w₂ = ENNReal.ofReal (ρ w₁ w₂)) := by
  classical
  unfold IsLocalLevelData at hP
  obtain ⟨-, -, hdens, hadj, -, hchart, htie, -, hclose, -⟩ := hP
  have hX : 0 ≤ κ * ε * h := by positivity
  have hY : 0 ≤ ε * h := by positivity
  have hs' : (4 * κ + 10400) * ε * h + 5600 * ε * h ≤ h / 100 := by
    have := mul_le_mul_of_nonneg_right hsmall hh.le
    linarith
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h) :=
    Metric.ball_subset_ball (by linarith only [hh])
  have tie : ∀ (j k : T) (hjk : G.Adj j k)
      (v : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h)),
      ∃ y : Metric.ball (j : Z) (200 * h),
        (y : Z) = (α k (Set.inclusion hsub v) : Z) ∧
        ‖F.val j k hjk (v : EuclideanSpace ℝ (Fin n)) -
          (β j y : EuclideanSpace ℝ (Fin n))‖ ≤ 2 * (κ * ε * h) := by
    intro j k hjk v
    have hv : (v : EuclideanSpace ℝ (Fin n)) ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (45 * h) :=
      Metric.ball_subset_ball (by linarith only [hh]) v.2
    obtain ⟨y, hy, hd⟩ := htie j k hjk ⟨v, hv⟩
    refine ⟨y, hy, ?_⟩
    have h1 := (hclose j k hjk (v : EuclideanSpace ℝ (Fin n))).1
    have h3 := dist_triangle (F.val j k hjk (v : EuclideanSpace ℝ (Fin n)))
      (A.val j k hjk (v : EuclideanSpace ℝ (Fin n))) (β j y : EuclideanSpace ℝ (Fin n))
    have hd' : dist (A.val j k hjk (v : EuclideanSpace ℝ (Fin n)))
        (β j y : EuclideanSpace ℝ (Fin n)) ≤ κ * ε * h := hd
    have h1' : dist (F.val j k hjk (v : EuclideanSpace ℝ (Fin n)))
        (A.val j k hjk (v : EuclideanSpace ℝ (Fin n))) ≤ κ * ε * h := by
      rw [dist_eq_norm]; exact h1
    rw [← dist_eq_norm]
    linarith
  have F1 : ∀ (j : T) (y y' : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h)),
      |dist (α j y : Z) (α j y' : Z) - ‖(y : EuclideanSpace ℝ (Fin n)) - y'‖| ≤
        2400 * (ε * h) := by
    intro j y y'
    obtain ⟨-, -, hαd, -⟩ := hchart j
    have := hαd y y'
    simp only [Subtype.dist_eq, dist_eq_norm] at this
    linarith
  have F2 : ∀ (j : T) (x : Metric.ball (j : Z) (200 * h)),
      dist (α j (β j x) : Z) (x : Z) ≤ 1600 * (ε * h) := by
    intro j x
    obtain ⟨-, -, -, -, -, hαβ, -⟩ := hchart j
    have := hαβ x
    simp only [Subtype.dist_eq] at this
    linarith
  have F3 : ∀ (j : T) (y : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h)),
      ‖(β j (α j y) : EuclideanSpace ℝ (Fin n)) - (y : EuclideanSpace ℝ (Fin n))‖ ≤
        800 * (ε * h) := by
    intro j y
    obtain ⟨-, -, -, -, hβα, -⟩ := hchart j
    have := hβα y
    simp only [Subtype.dist_eq, dist_eq_norm] at this
    linarith
  have F4 : ∀ (j : T) (y : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h)),
      dist (α j y : Z) (j : Z) ≤ ‖(y : EuclideanSpace ℝ (Fin n))‖ + 5600 * (ε * h) := by
    intro j y
    obtain ⟨-, -, -, -, -, -, -, -, hαr, -⟩ := hchart j
    have := hαr y
    linarith
  have F5 : ∀ (j : T) (x : Metric.ball (j : Z) (200 * h)),
      ‖(β j x : EuclideanSpace ℝ (Fin n))‖ ≤ dist (x : Z) (j : Z) + 2400 * (ε * h) := by
    intro j x
    obtain ⟨-, -, -, -, -, -, -, -, -, hβr⟩ := hchart j
    have := hβr x
    linarith
  choose jw uw hwc using hcover
  obtain ⟨f, hf⟩ : ∃ f : W → Z,
      ∀ w, f w = (α (jw w) (Set.inclusion hsub (uw w)) : Z) := ⟨_, fun _ => rfl⟩
  have c5 : ∀ (j : T) (u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h)),
      dist (f (p j u)) (α j (Set.inclusion hsub u) : Z) ≤ 2 * (κ * ε * h) + 4000 * (ε * h) := by
    intro j u
    have key : ∀ (k : T) (v : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h)),
        p k v = p j u →
        dist (α k (Set.inclusion hsub v) : Z) (α j (Set.inclusion hsub u) : Z) ≤
          2 * (κ * ε * h) + 4000 * (ε * h) := by
      intro k v hk
      rcases (hiff k j v u).1 hk with ⟨rfl, rfl⟩ | ⟨hjk, hF⟩
      · rw [dist_self]; linarith
      · obtain ⟨y, hy, hn⟩ := tie j k hjk v
        have e1 := F1 j (Set.inclusion hsub u) (β j y)
        have e2 := F2 j y
        have e3 : ‖((Set.inclusion hsub u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h)) :
            EuclideanSpace ℝ (Fin n)) - (β j y : EuclideanSpace ℝ (Fin n))‖ ≤
              2 * (κ * ε * h) := by
          have : ((Set.inclusion hsub u : Metric.ball (0 : EuclideanSpace ℝ (Fin n))
              (200 * h)) : EuclideanSpace ℝ (Fin n)) =
              F.val j k hjk (v : EuclideanSpace ℝ (Fin n)) := by rw [hF]
          rw [this]; exact hn
        have e4 := dist_triangle (α j (Set.inclusion hsub u) : Z) (α j (β j y) : Z) (y : Z)
        rw [← hy, dist_comm]
        have e5 := (abs_le.1 e1).2
        linarith
    rw [hf]
    exact key (jw (p j u)) (uw (p j u)) (hwc _)
  have c9 : ∀ (j : T) (u v : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h)),
      |dist (f (p j u)) (f (p j v)) -
        ‖(u : EuclideanSpace ℝ (Fin n)) - (v : EuclideanSpace ℝ (Fin n))‖| ≤
          (4 * κ + 10400) * ε * h := by
    intro j u v
    have a1 := c5 j u
    have a2 := c5 j v
    have b := F1 j (Set.inclusion hsub u) (Set.inclusion hsub v)
    have hn : ‖((Set.inclusion hsub u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h)) :
        EuclideanSpace ℝ (Fin n)) - ((Set.inclusion hsub v : Metric.ball
          (0 : EuclideanSpace ℝ (Fin n)) (200 * h)) : EuclideanSpace ℝ (Fin n))‖ =
        ‖(u : EuclideanSpace ℝ (Fin n)) - (v : EuclideanSpace ℝ (Fin n))‖ := rfl
    rw [hn] at b
    have b' := abs_le.1 b
    have t1 := dist_triangle4 (f (p j u)) (α j (Set.inclusion hsub u) : Z)
      (α j (Set.inclusion hsub v) : Z) (f (p j v))
    have t2 := dist_triangle4 (α j (Set.inclusion hsub u) : Z) (f (p j u)) (f (p j v))
      (α j (Set.inclusion hsub v) : Z)
    have d1 := dist_comm (α j (Set.inclusion hsub v) : Z) (f (p j v))
    have d0 := dist_comm (α j (Set.inclusion hsub u) : Z) (f (p j u))
    rw [abs_le]
    constructor <;> linarith [b'.1, b'.2]
  have c6 : ∀ (j : T) (u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h)),
      dist (f (p j u)) (j : Z) < 9 * h := by
    intro j u
    have a1 := c5 j u
    have a2 : dist (α j (Set.inclusion hsub u) : Z) (j : Z) ≤
        ‖(u : EuclideanSpace ℝ (Fin n))‖ + 5600 * (ε * h) := F4 j (Set.inclusion hsub u)
    have hu : ‖(u : EuclideanSpace ℝ (Fin n))‖ < 8 * h := by
      have := u.2
      rwa [mem_ball_zero_iff] at this
    have := dist_triangle (f (p j u)) (α j (Set.inclusion hsub u) : Z) (j : Z)
    linarith
  have c7 : ∀ (j : T) (w : W) (r : ℝ), r < 6 → dist (f w) (j : Z) < r * h →
      ∃ u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h),
        p j u = w ∧ ‖(u : EuclideanSpace ℝ (Fin n))‖ < (r + (4 * κ + 10400) * ε) * h := by
    intro j w r hr hd
    have hrh : r * h < 6 * h := by nlinarith
    have main : ∀ (k : T) (v : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h)),
        p k v = w → f w = (α k (Set.inclusion hsub v) : Z) →
        ∃ u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h),
          p j u = w ∧ ‖(u : EuclideanSpace ℝ (Fin n))‖ < (r + (4 * κ + 10400) * ε) * h := by
      intro k v hkv hfk
      by_cases hkj : k = j
      · subst hkj
        refine ⟨v, hkv, ?_⟩
        have a1 : ‖(β k (α k (Set.inclusion hsub v)) : EuclideanSpace ℝ (Fin n)) -
            (v : EuclideanSpace ℝ (Fin n))‖ ≤ 800 * (ε * h) := F3 k (Set.inclusion hsub v)
        have a2 := F5 k (α k (Set.inclusion hsub v))
        rw [hfk] at hd
        have a3 := norm_sub_norm_le (v : EuclideanSpace ℝ (Fin n))
          (β k (α k (Set.inclusion hsub v)) : EuclideanSpace ℝ (Fin n))
        rw [norm_sub_rev] at a3
        linarith
      · have hkw : dist (f w) (k : Z) < 9 * h := by rw [← hkv]; exact c6 k v
        have hjk : G.Adj j k := (hadj j k).2 ⟨fun e => hkj e.symm, by
          have := dist_triangle (j : Z) (f w) (k : Z)
          rw [dist_comm (j : Z) (f w)] at this
          linarith⟩
        obtain ⟨y, hy, hn⟩ := tie j k hjk v
        have a2 := F5 j y
        have hyd : dist (y : Z) (j : Z) < r * h := by rw [hy, ← hfk]; exact hd
        have a3 := norm_sub_norm_le (F.val j k hjk (v : EuclideanSpace ℝ (Fin n)))
          (β j y : EuclideanSpace ℝ (Fin n))
        have hu : ‖F.val j k hjk (v : EuclideanSpace ℝ (Fin n))‖ <
            (r + (4 * κ + 10400) * ε) * h := by linarith
        have hmem : F.val j k hjk (v : EuclideanSpace ℝ (Fin n)) ∈
            Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h) :=
          mem_ball_zero_iff.2 (by linarith)
        refine ⟨⟨F.val j k hjk (v : EuclideanSpace ℝ (Fin n)), hmem⟩, ?_, hu⟩
        rw [← hkv]
        apply (hiff j k _ v).2
        right
        refine ⟨hjk.symm, ?_⟩
        show F.val k j hjk.symm (F.val j k hjk (v : EuclideanSpace ℝ (Fin n))) = v
        rw [F.property j k hjk]
        exact Equiv.symm_apply_apply _ _
    exact main (jw w) (uw w) (hwc w) (hf w)
  have c8 : ∀ w : W, f w ∈ Metric.closedBall z₀ s →
      ∃ (j : T) (u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h)),
        p j u = w ∧ ‖(u : EuclideanSpace ℝ (Fin n))‖ < (1 + (4 * κ + 10400) * ε) * h := by
    intro w hw'
    obtain ⟨y, hyT, hy⟩ := hdens (f w) hw'
    obtain ⟨u, hu1, hu2⟩ := c7 ⟨y, hyT⟩ w 1 (by norm_num) (by show dist (f w) y < 1 * h; linarith)
    exact ⟨⟨y, hyT⟩, u, hu1, hu2⟩
  obtain ⟨ρ, hρ1, hρ2⟩ : ∃ ρ : W → W → ℝ,
      (∀ w₁ w₂, glueChartGauge n T h p w₁ w₂ ≤ ENNReal.ofReal (2 * h) →
        ρ w₁ w₂ = (glueChartGauge n T h p w₁ w₂).toReal) ∧
      (∀ w₁ w₂, ENNReal.ofReal (2 * h) < glueChartGauge n T h p w₁ w₂ →
        ρ w₁ w₂ = dist (f w₁) (f w₂)) :=
    ⟨fun w₁ w₂ => if glueChartGauge n T h p w₁ w₂ ≤ ENNReal.ofReal (2 * h) then
        (glueChartGauge n T h p w₁ w₂).toReal else dist (f w₁) (f w₂),
      fun w₁ w₂ hle => by simp only [hle, ↓reduceIte], fun w₁ w₂ hlt => by simp only [not_le.2 hlt, ↓reduceIte]⟩
  have c12 : ∀ w₁ w₂ : W, |ρ w₁ w₂ - dist (f w₁) (f w₂)| ≤ (4 * κ + 10400) * ε * h := by
    intro w₁ w₂
    by_cases hle : glueChartGauge n T h p w₁ w₂ ≤ ENNReal.ofReal (2 * h)
    · rw [hρ1 w₁ w₂ hle]
      refine glueChartGauge_toReal_close n T h p w₁ w₂ _ _ ?_
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)
      intro j u₁ u₂ h1 h2
      have := c9 j u₁ u₂
      rw [h1, h2] at this
      exact this
    · rw [hρ2 w₁ w₂ (not_le.1 hle), sub_self, abs_zero]
      positivity
  have c13 : ∀ w₁ w₂ : W, f w₁ ∈ Metric.closedBall z₀ s →
      (ρ w₁ w₂ ≤ h ∨ glueChartGauge n T h p w₁ w₂ ≤ ENNReal.ofReal h) →
        glueChartGauge n T h p w₁ w₂ = ENNReal.ofReal (ρ w₁ w₂) := by
    intro w₁ w₂ hmem hor
    by_cases hle : glueChartGauge n T h p w₁ w₂ ≤ ENNReal.ofReal (2 * h)
    · rw [hρ1 w₁ w₂ hle, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)]
    · exfalso
      have hlt := not_le.1 hle
      have hρ := hρ2 w₁ w₂ hlt
      have hD : dist (f w₁) (f w₂) ≤ h := by
        rcases hor with hor | hor
        · rwa [hρ] at hor
        · exact absurd (hor.trans (ENNReal.ofReal_le_ofReal (by linarith))) hle
      obtain ⟨y, hyT, hy⟩ := hdens (f w₁) hmem
      obtain ⟨u₁, hu₁, -⟩ := c7 ⟨y, hyT⟩ w₁ 1 (by norm_num)
        (by show dist (f w₁) y < 1 * h; linarith)
      have hd2 : dist (f w₂) y < 2 * h := by
        have := dist_triangle (f w₂) (f w₁) y
        rw [dist_comm (f w₂) (f w₁)] at this
        linarith
      obtain ⟨u₂, hu₂, -⟩ := c7 ⟨y, hyT⟩ w₂ 2 (by norm_num)
        (by show dist (f w₂) y < 2 * h; linarith)
      have h9 := c9 ⟨y, hyT⟩ u₁ u₂
      rw [hu₁, hu₂] at h9
      have hg := glueChartGauge_le n T h p hu₁ hu₂
      have hn : ‖(u₁ : EuclideanSpace ℝ (Fin n)) - (u₂ : EuclideanSpace ℝ (Fin n))‖ ≤ 2 * h := by
        have := (abs_le.1 h9).1
        linarith
      exact hle (hg.trans (ENNReal.ofReal_le_ofReal hn))
  refine ⟨f, ρ, ?_, c6, c7, c8, c9, fun w₁ w₂ => ⟨hρ1 w₁ w₂, hρ2 w₁ w₂⟩, c12, c13⟩
  intro j u u' hu
  have : u' = Set.inclusion hsub u := Subtype.ext hu
  subst this
  have := c5 j u
  linarith

end ReifenbergCheegerColding
