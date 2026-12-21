module

public import ReifenbergCheegerColding.Frozen.GHChartPair
public import ReifenbergCheegerColding.Frozen.GHEDist
public import ReifenbergCheegerColding.Local.ColoredNet
public import ReifenbergCheegerColding.Local.GHApproximateCocycle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Provider for `exists_local_chart_edge_family`
(corrected Gigli–Violo Lemma 5.11 producer). -/

@[expose] public section

open Set Metric
open scoped ENNReal ContDiff

universe u

namespace ReifenbergCheegerColding


/-- The one new estimate (source Lemma 5.11, corrected): the two-step transition
carrying `B_{8h}` into `B_{9h}` forces the centres to be close. -/
private theorem hB_core {Z : Type*} [MetricSpace Z] (n : ℕ) {h ε C : ℝ} (hh : 0 < h)
    (hεs : ε ≤ 1 / 800000) (hCε : (2 * C + 14400) * ε ≤ 1)
    {c₁ c₂ c₃ : Z} (h12 : dist c₁ c₂ < 30 * h)
    (α₁ : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h) → Metric.ball c₁ (200 * h))
    (β₂ : Metric.ball c₂ (200 * h) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h))
    (α₂ : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h) → Metric.ball c₂ (200 * h))
    (β₃ : Metric.ball c₃ (200 * h) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h))
    (α₃ : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h) → Metric.ball c₃ (200 * h))
    (hα₁ : ∀ y, dist (α₁ y : Z) c₁ ≤ ‖(y : EuclideanSpace ℝ (Fin n))‖ + 28 * ε * (200 * h))
    (hβ₂ : ∀ x, ‖(β₂ x : EuclideanSpace ℝ (Fin n))‖ ≤ dist (x : Z) c₂ + 12 * ε * (200 * h))
    (hα₃ : ∀ y, dist (α₃ y : Z) c₃ ≤ ‖(y : EuclideanSpace ℝ (Fin n))‖ + 28 * ε * (200 * h))
    (hαβ₂ : ∀ x, dist (α₂ (β₂ x)) x ≤ 8 * ε * (200 * h))
    (hαβ₃ : ∀ x, dist (α₃ (β₃ x)) x ≤ 8 * ε * (200 * h))
    (A₂₁ A₃₂ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
    (t₂₁ : ∀ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (45 * h),
      ∃ y : Metric.ball c₂ (200 * h),
        (y : Z) = α₁ (Set.inclusion (Metric.ball_subset_ball (by linarith only [hh])) x) ∧
        dist (A₂₁ (x : EuclideanSpace ℝ (Fin n))) (β₂ y : EuclideanSpace ℝ (Fin n)) ≤ C * ε * h)
    (t₃₂ : ∀ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (45 * h),
      ∃ y : Metric.ball c₃ (200 * h),
        (y : Z) = α₂ (Set.inclusion (Metric.ball_subset_ball (by linarith only [hh])) x) ∧
        dist (A₃₂ (x : EuclideanSpace ℝ (Fin n))) (β₃ y : EuclideanSpace ℝ (Fin n)) ≤ C * ε * h)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ < 8 * h) (hz : ‖A₃₂ (A₂₁ x)‖ < 9 * h) :
    dist c₁ c₃ < 30 * h := by
  have hεh : ε * h ≤ h / 800000 := by
    have := mul_le_mul_of_nonneg_right hεs hh.le
    linarith
  have hCεh : (2 * C + 14400) * ε * h ≤ h := by
    have := mul_le_mul_of_nonneg_right hCε hh.le
    linarith
  have hx45 : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (45 * h) := by
    rw [mem_ball_zero_iff]; linarith
  obtain ⟨p, hp, ht1⟩ := t₂₁ ⟨x, hx45⟩
  have hp1 : dist (p : Z) c₁ ≤ ‖x‖ + 28 * ε * (200 * h) := by
    rw [hp]; exact hα₁ _
  have hp3 : dist (p : Z) c₂ ≤ dist (p : Z) c₁ + dist c₁ c₂ := dist_triangle _ _ _
  have hq : ‖(β₂ p : EuclideanSpace ℝ (Fin n))‖ ≤ dist (p : Z) c₂ + 12 * ε * (200 * h) := hβ₂ p
  have hq45 : (β₂ p : EuclideanSpace ℝ (Fin n)) ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (45 * h) := by
    rw [mem_ball_zero_iff]; linarith
  obtain ⟨y, hy, ht2⟩ := t₃₂ ⟨(β₂ p : EuclideanSpace ℝ (Fin n)), hq45⟩
  have hy' : (y : Z) = (α₂ (β₂ p) : Z) := hy
  have e2 : dist (α₂ (β₂ p) : Z) (p : Z) ≤ 8 * ε * (200 * h) := hαβ₂ p
  have ht1' : dist (A₂₁ x) (β₂ p : EuclideanSpace ℝ (Fin n)) ≤ C * ε * h := ht1
  have ht2' : dist (A₃₂ (β₂ p : EuclideanSpace ℝ (Fin n))) (β₃ y : EuclideanSpace ℝ (Fin n))
      ≤ C * ε * h := ht2
  have hiso : dist (A₃₂ (β₂ p : EuclideanSpace ℝ (Fin n))) (A₃₂ (A₂₁ x)) =
      dist (A₂₁ x) (β₂ p : EuclideanSpace ℝ (Fin n)) := by
    rw [A₃₂.dist_eq, dist_comm]
  have h4 := dist_triangle4 (β₃ y : EuclideanSpace ℝ (Fin n))
    (A₃₂ (β₂ p : EuclideanSpace ℝ (Fin n))) (A₃₂ (A₂₁ x)) 0
  rw [dist_zero_right, dist_zero_right, dist_comm (β₃ y : EuclideanSpace ℝ (Fin n))] at h4
  have hw1 : dist (α₃ (β₃ y) : Z) c₃ ≤ ‖(β₃ y : EuclideanSpace ℝ (Fin n))‖ + 28 * ε * (200 * h) :=
    hα₃ _
  have hw2 : dist (α₃ (β₃ y) : Z) (y : Z) ≤ 8 * ε * (200 * h) := hαβ₃ y
  have t1 := dist_triangle4 c₁ (p : Z) (y : Z) c₃
  have t2 := dist_triangle (y : Z) (α₃ (β₃ y) : Z) c₃
  have c1 : dist c₁ (p : Z) = dist (p : Z) c₁ := dist_comm _ _
  have c2 : dist (p : Z) (y : Z) = dist (y : Z) (p : Z) := dist_comm _ _
  have c3 : dist (y : Z) (α₃ (β₃ y) : Z) = dist (α₃ (β₃ y) : Z) (y : Z) := dist_comm _ _
  rw [hy'] at c2
  rw [hy'] at c3 t2 hw2
  rw [hy'] at t1
  linarith

/-- Provider of `exists_local_chart_edge_family` (identical statement). -/
theorem local_chart_edge_family_proof (n : ℕ) :
    ∃ (N : ℕ) (C ε₁ : ℝ), 3 ≤ N ∧ 0 < C ∧ 0 < ε₁ ∧ ε₁ ≤ 1 / 800000 ∧
    ∀ (Z : Type u) [MetricSpace Z] (z₀ : Z) (ε : ℝ), 0 < ε → ε ≤ ε₁ →
      (∀ z ∈ Metric.ball z₀ 1, ∀ r : ℝ, 0 < r → r < 1 →
        ghEDist (Metric.ball z r)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ≤ ENNReal.ofReal (ε * r)) →
      ∀ (s h : ℝ) (hh : 0 < h), 0 ≤ s → s < 1 → 200 * h < 1 →
      ∃ (T : Set Z) (G : SimpleGraph T) (c : T → Fin N)
        (β : (j : T) → Metric.ball (j : Z) (200 * h) →
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h))
        (α : (j : T) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h) →
          Metric.ball (j : Z) (200 * h))
        (A : {A : (a b : T) → G.Adj a b →
            (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) //
          ∀ (a b : T) (hab : G.Adj a b), A b a hab.symm = (A a b hab).symm}),
        T ⊆ Metric.closedBall z₀ s ∧ T.Finite ∧
        T.Pairwise (fun x y => h ≤ dist x y) ∧
        (∀ x ∈ Metric.closedBall z₀ s, ∃ y ∈ T, dist x y < h) ∧
        (∀ a b : T, G.Adj a b ↔ a ≠ b ∧ dist (a : Z) (b : Z) < 30 * h) ∧
        (∀ x y : T, x ≠ y → c x = c y → 200 * h ≤ dist (x : Z) (y : Z)) ∧
        (∀ a b : T, G.Adj a b → c a ≠ c b) ∧
        (∀ a : T, Set.InjOn c (G.neighborSet a)) ∧
        (∀ j : T, IsGHChartPair n (j : Z) ε (200 * h) (mul_pos (by norm_num) hh)
          (β j) (α j)) ∧
        (∀ (a b : T) (hab : G.Adj a b)
          (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (45 * h)),
          ∃ y : Metric.ball (a : Z) (200 * h),
            (y : Z) = (α b (Set.inclusion
              (Metric.ball_subset_ball (by linarith only [hh])) x) : Z) ∧
            dist (A.val a b hab (x : EuclideanSpace ℝ (Fin n)))
              (β a y : EuclideanSpace ℝ (Fin n)) ≤ C * ε * h) ∧
        (∀ (j₁ j₂ j₃ : T) (h₂₁ : G.Adj j₂ j₁) (h₃₂ : G.Adj j₃ j₂), j₁ ≠ j₃ →
          ((A.val j₃ j₂ h₃₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ''
            ((A.val j₂ j₁ h₂₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ''
              Metric.ball 0 (8 * h)) ∩ Metric.ball 0 (9 * h)).Nonempty → G.Adj j₃ j₁) ∧
        (∀ (j₁ j₂ j₃ : T) (h₂₁ : G.Adj j₂ j₁) (h₃₂ : G.Adj j₃ j₂) (h₃₁ : G.Adj j₃ j₁)
          (x : EuclideanSpace ℝ (Fin n)), x ∈ Metric.ball 0 (10 * h) →
          ‖A.val j₃ j₂ h₃₂ (A.val j₂ j₁ h₂₁ x) - A.val j₃ j₁ h₃₁ x‖ ≤ C * ε * h) := by
  classical
  obtain ⟨N₀, hN₀⟩ := exists_uniform_colored_net_of_local_flatness.{u} n
  obtain ⟨C, hCpos, hfam⟩ := exists_common_charts_approximate_cocycle_of_gh_bounds n
  refine ⟨max N₀ 3, 3 * C + 2400,
    min (1 / 800000) (1 / (2 * (3 * C + 2400) + 14400)), le_max_right _ _,
    by positivity, by positivity, min_le_left _ _, ?_⟩
  intro Z _ z₀ ε hε hεle hflat s h hh hs0 hs1 h200
  have hε800 : ε ≤ 1 / 800000 := hεle.trans (min_le_left _ _)
  have hε2 : ε ≤ 1 / (2 * (3 * C + 2400) + 14400) := hεle.trans (min_le_right _ _)
  have hε16 : ε ≤ 1 / 16 := hε800.trans (by norm_num)
  have hCε : (2 * C + 14400) * ε ≤ 1 := by
    have hpos : 0 < 2 * (3 * C + 2400) + 14400 := by positivity
    have h1 := (le_div_iff₀ hpos).mp hε2
    have h2 : (2 * C + 14400) * ε ≤ (2 * (3 * C + 2400) + 14400) * ε :=
      mul_le_mul_of_nonneg_right (by linarith) hε.le
    linarith
  obtain ⟨T, hTR, hTfin, hsep, hcov, c, hc⟩ :=
    hN₀ Z z₀ ε hε hε16 hflat s h 1 hs0 hs1 hh h200 (by norm_num) le_rfl
  have hsep' : T.Pairwise (fun x y => h ≤ dist x y) := by simpa only [one_mul] using hsep
  have hcov' : ∀ x ∈ Metric.closedBall z₀ s, ∃ y ∈ T, dist x y < h := by
    simpa only [one_mul] using hcov
  have hz : ∀ j : T, (j : Z) ∈ Metric.ball z₀ 1 := fun j =>
    Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp (hTR j.2)) hs1)
  have hgh : ∀ j : T, ghEDist (Metric.ball ((j : T) : Z) (200 * h))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h)) ≤
        ENNReal.ofReal (ε * (200 * h)) := fun j =>
    hflat j (hz j) (200 * h) (by linarith) h200
  obtain ⟨β, α, hcharts, I, hI, hrecip, _, hcoc⟩ :=
    hfam (J := T) (Z := Z) (fun j : T => (j : Z)) h ε hh hε hε800 hgh
  let G : SimpleGraph T := SimpleGraph.fromRel (fun a b : T => dist (a : Z) (b : Z) < 30 * h)
  have hG : ∀ a b : T, G.Adj a b ↔ a ≠ b ∧ dist (a : Z) (b : Z) < 30 * h := by
    intro a b
    simp only [G, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨hne, hd | hd⟩
      · exact ⟨hne, hd⟩
      · exact ⟨hne, by rwa [dist_comm]⟩
    · rintro ⟨hne, hd⟩
      exact ⟨hne, Or.inl hd⟩
  have key : ∀ a b : T, G.Adj a b → dist (a : Z) (b : Z) < 30 * h :=
    fun a b hab => ((hG a b).1 hab).2
  have hsepc : ∀ x y : T, x ≠ y → (fun t => Fin.castLE (le_max_left N₀ 3) (c t)) x =
      (fun t => Fin.castLE (le_max_left N₀ 3) (c t)) y → 200 * h ≤ dist (x : Z) (y : Z) := by
    intro x y hxy heq
    exact hc x y hxy (Fin.ext (by have := congrArg Fin.val heq; exact this))
  refine ⟨T, G, fun t => Fin.castLE (le_max_left N₀ 3) (c t), β, α,
    ⟨fun a b hab => I a b (key a b hab), fun a b hab => hrecip a b (key a b hab)⟩,
    hTR, hTfin, hsep', hcov', hG, hsepc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab heq
    have := hsepc a b ((hG a b).1 hab).1 heq
    have := key a b hab
    linarith
  · intro a b hb d hd heq
    by_contra hbd
    have h1 := hsepc b d hbd heq
    have h2 := key a b hb
    have h3 := key a d hd
    have h4 : dist (b : Z) (d : Z) ≤ dist (b : Z) (a : Z) + dist (a : Z) (d : Z) :=
      dist_triangle _ _ _
    rw [dist_comm (b : Z) (a : Z)] at h4
    linarith
  · intro j
    exact hcharts j
  · intro a b hab x
    obtain ⟨y, hy, hd⟩ := hI a b (key a b hab) x
    refine ⟨y, hy, hd.trans ?_⟩
    have : 0 ≤ (2 * C + 2400) * ε * h := by positivity
    linarith
  · intro j₁ j₂ j₃ h₂₁ h₃₂ hne hnon
    obtain ⟨v, ⟨w, ⟨x, hx, hxw⟩, hwv⟩, hv⟩ := hnon
    subst hxw
    subst hwv
    have hx8 : ‖x‖ < 8 * h := mem_ball_zero_iff.mp hx
    have hz9 := mem_ball_zero_iff.mp hv
    have k21 := key j₂ j₁ h₂₁
    have k32 := key j₃ j₂ h₃₂
    rw [dist_comm] at k21
    have hd := hB_core (Z := Z) n hh hε800 hCε k21
      (α j₁) (β j₂) (α j₂) (β j₃) (α j₃)
      (hcharts j₁).2.2.2.2.2.2.2.2.1 (hcharts j₂).2.2.2.2.2.2.2.2.2
      (hcharts j₃).2.2.2.2.2.2.2.2.1
      (hcharts j₂).2.2.2.2.2.1 (hcharts j₃).2.2.2.2.2.1
      (I j₂ j₁ (key j₂ j₁ h₂₁)) (I j₃ j₂ (key j₃ j₂ h₃₂))
      (hI j₂ j₁ (key j₂ j₁ h₂₁)) (hI j₃ j₂ (key j₃ j₂ h₃₂)) x hx8 hz9
    exact (hG j₃ j₁).2 ⟨hne.symm, by rw [dist_comm]; exact hd⟩
  · intro j₁ j₂ j₃ h₂₁ h₃₂ h₃₁ x hx
    have hx12 : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (12 * h) := by
      rw [mem_ball_zero_iff]
      have := mem_ball_zero_iff.mp hx
      linarith
    have := hcoc j₁ j₂ j₃ (key j₂ j₁ h₂₁) (key j₃ j₂ h₃₂) (key j₃ j₁ h₃₁) ⟨x, hx12⟩
    rw [← dist_eq_norm]
    exact this

end ReifenbergCheegerColding
