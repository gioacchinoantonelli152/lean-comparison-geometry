module

public import RicciGeometry.Comparison.LimitVolumeBoundsCover
public import RicciGeometry.Cone.TangentConeExistsCover
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Euclidean nets and the `ℓ²`-product distance (preliminaries)

* `exists_euclid_net` — the closed ball of radius `2` of `𝔼 k` has a `δ`-separated `δ`-net `S` with
  `1 ≤ |S| δ^k` and `|S| (δ/2)^k ≤ 3^k`;
* `dist_withLp_le` — `dist x y ≤ dist x.1 y.1 + dist x.2 y.2` in `WithLp 2 (A × B)`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Real Topology

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The `ℓ²` product distance is at most the sum of the component distances. -/
theorem dist_withLp_le {A B : Type*} [MetricSpace A] [MetricSpace B] (x y : WithLp 2 (A × B)) :
    dist x y ≤ dist x.fst y.fst + dist x.snd y.snd := by
  have h1 : 0 ≤ dist x.fst y.fst := dist_nonneg
  have h2 : 0 ≤ dist x.snd y.snd := dist_nonneg
  have hs : √(dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2) ≤ dist x.fst y.fst + dist x.snd y.snd :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  refine le_trans (le_of_eq ?_) hs
  rw [WithLp.prod_dist_eq_add (by simp) x y, Real.sqrt_eq_rpow]
  norm_num

/-- A finite `ε`-separated subset of `A` of maximal cardinality is an `ε`-cover of `A`, provided
the cardinalities of such sets are bounded; this variant also returns the separation. -/
theorem exists_finset_separated_cover' {Y : Type*} [MetricSpace Y] (A : Set Y) {ε : ℝ}
    (hε : 0 ≤ ε) (K : ℝ)
    (hK : ∀ F : Finset Y, ↑F ⊆ A → (∀ y ∈ F, ∀ y' ∈ F, y ≠ y' → ε < dist y y') →
      (F.card : ℝ) ≤ K) :
    ∃ S : Finset Y, ↑S ⊆ A ∧ (∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → ε < dist y y') ∧
      A ⊆ ⋃ y ∈ S, closedBall y ε := by
  classical
  let P : Finset Y → Prop := fun F ↦ ↑F ⊆ A ∧ ∀ y ∈ F, ∀ y' ∈ F, y ≠ y' → ε < dist y y'
  let N : Set ℕ := {k | ∃ F, P F ∧ F.card = k}
  have hN0 : N.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
  have hNb : BddAbove N := by
    refine ⟨⌈K⌉₊, ?_⟩
    rintro k ⟨F, hF, rfl⟩
    exact_mod_cast (hK F hF.1 hF.2).trans (Nat.le_ceil K)
  obtain ⟨F, hF, hcard⟩ := Nat.sSup_mem hN0 hNb
  have hmax : ∀ G, P G → G.card ≤ F.card := fun G hG ↦ hcard ▸ le_csSup hNb ⟨G, hG, rfl⟩
  refine ⟨F, hF.1, hF.2, fun y hy ↦ ?_⟩
  by_contra hcon
  have hfar : ∀ w ∈ F, ε < dist y w := fun w hw ↦ by
    by_contra h
    exact hcon (mem_iUnion₂.2 ⟨w, hw, by rw [mem_closedBall]; linarith [not_lt.1 h]⟩)
  have hyF : y ∉ F := fun h ↦ by have := hfar y h; rw [dist_self] at this; linarith
  have hP : P (insert y F) := by
    refine ⟨?_, ?_⟩
    · rw [Finset.coe_insert]; exact insert_subset hy hF.1
    · intro u hu v hv huv
      rw [Finset.mem_insert] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · exact absurd rfl huv
      · exact hfar v hv
      · rw [dist_comm]; exact hfar u hu
      · exact hF.2 u hu v hv huv
  have := hmax _ hP
  rw [Finset.card_insert_of_notMem hyF] at this
  omega

/-- **Euclidean nets.** For `0 < δ ≤ 2` the closed ball of radius `2` around `c` in `𝔼 k` contains
a finite `δ`-separated set `S` that is a `δ`-net, with `1 ≤ |S| δ^k` (volume) and
`|S| (δ/2)^k ≤ 3^k` (packing). -/
theorem exists_euclid_net (k : ℕ) (c : 𝔼 k) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2) :
    ∃ S : Finset (𝔼 k), ↑S ⊆ closedBall c 2 ∧ (∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → δ < dist y y') ∧
      closedBall c 2 ⊆ ⋃ s ∈ S, closedBall s δ ∧
      1 ≤ (S.card : ℝ) * δ ^ k ∧ (S.card : ℝ) * (δ / 2) ^ k ≤ 3 ^ k := by
  set μ : Measure (𝔼 k) := volume
  set m0 : ℝ := (μ (ball (0 : 𝔼 k) 1)).toReal with hm0
  have hμpos : 0 < μ (ball (0 : 𝔼 k) 1) := measure_ball_pos μ _ one_pos
  have hμtop : μ (ball (0 : 𝔼 k) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hm0pos : 0 < m0 := ENNReal.toReal_pos hμpos.ne' hμtop
  have hfr : Module.finrank ℝ (𝔼 k) = k := finrank_euclideanSpace_fin
  have hball : ∀ (a : 𝔼 k) (t : ℝ), 0 < t → μ (ball a t) = ENNReal.ofReal (m0 * t ^ k) := by
    intro a t ht
    have := Measure.addHaar_ball_mul_of_pos μ a ht 1
    rw [mul_one, hfr] at this
    rw [this, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hμtop]
    ring
  have hcb : ∀ (a : 𝔼 k) (t : ℝ), 0 ≤ t → μ (closedBall a t) = ENNReal.ofReal (m0 * t ^ k) := by
    intro a t ht
    rw [Measure.addHaar_closedBall μ a ht, hfr, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal hμtop]
    ring
  have hup : ∀ F : Finset (𝔼 k), ↑F ⊆ closedBall c 2 →
      (∀ y ∈ F, ∀ y' ∈ F, y ≠ y' → δ < dist y y') → (F.card : ℝ) ≤ 3 ^ k / (δ / 2) ^ k := by
    intro F hF hsep
    have key := card_le_of_separated_scaled μ c (n := k) (R := 2) (c := m0) (U := m0 * 3 ^ k)
      (s := δ / 2) (ρ := 1) (by positivity)
      (by rw [hball c _ (by norm_num)]; norm_num)
      (fun a _ t ht _ ↦ by rw [hball a t ht])
      F hF (by positivity) (by linarith)
      (fun a ha b hb hab ↦ by linarith [hsep a ha b hb hab])
    rw [le_div_iff₀ (by positivity)]
    nlinarith [key, hm0pos, pow_pos (half_pos hδ) k]
  obtain ⟨S, hS, hsep, hcov⟩ := exists_finset_separated_cover' (closedBall c 2) hδ.le _ hup
  refine ⟨S, hS, hsep, hcov, ?_, ?_⟩
  · have h1 : μ (closedBall c 2) ≤ ∑ s ∈ S, μ (closedBall s δ) :=
      (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
    rw [hcb c 2 (by norm_num), Finset.sum_congr rfl fun s _ ↦ hcb s δ hδ.le, Finset.sum_const,
      nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    by_contra hlt
    push Not at hlt
    nlinarith [mul_lt_mul_of_pos_left hlt hm0pos]
  · have := hup S hS hsep
    rwa [le_div_iff₀ (by positivity)] at this

end RicciGeometry
