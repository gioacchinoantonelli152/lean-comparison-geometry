module

public import RicciGeometry.Measure.SmallBalls
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Filling the Euclidean ball `B_{1/2}(0)` by finitely many disjoint small balls

Proof route, step 5 (globalization): for every
`ε > 0` and `ρ_max > 0` there are finitely many points `c_i ∈ ℝⁿ` and radii `0 < ρ_i ≤ ρ_max`
with `|c_i| + ρ_i < 1/2`, pairwise **strictly separated** closed balls
(`ρ_i + ρ_j < |c_i − c_j|`), and total volume `∑ ω_n ρ_iⁿ > ω_n 2^{−n} − ε`.

Route: the Besicovitch–Vitali covering theorem (`Besicovitch.exists_disjoint_closedBall_covering_ae`)
covers `B_{1/2}(0)` up to a null set by countably many disjoint closed balls inside it; a finite
subfamily carries all but `ε` of the volume.

* **`exists_finite_disjoint_balls`**.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The Lebesgue measure of a closed Euclidean ball: `Lⁿ(B̄_r(x)) = ω_n rⁿ` (`n ≥ 1`, `r ≥ 0`). -/
theorem volume_closedBall_eq_unitBallVolume_of_nonneg {n : ℕ} (hn : 0 < n) (x : 𝔼 n) {r : ℝ}
    (hr : 0 ≤ r) : volume (closedBall x r) = ENNReal.ofReal (unitBallVolume n * r ^ n) := by
  have : Nontrivial (𝔼 n) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; exact hn)
  rw [Measure.addHaar_closedBall_eq_addHaar_ball, volume_ball_eq_unitBallVolume hn x hr]

/-- **Finite almost-filling of `B_{1/2}(0)` by separated small balls.** -/
theorem exists_finite_disjoint_balls (m : ℕ) {ε ρmax : ℝ} (hε : 0 < ε) (hρ : 0 < ρmax) :
    ∃ (k : ℕ) (c : Fin k → 𝔼 (m + 1)) (ρ : Fin k → ℝ),
      (∀ i, 0 < ρ i ∧ ρ i ≤ ρmax ∧ ‖c i‖ + ρ i < 1 / 2) ∧
      (∀ i j, i ≠ j → ρ i + ρ j < dist (c i) (c j)) ∧
      unitBallVolume (m + 1) * (1 / 2) ^ (m + 1) - ε <
        ∑ i, unitBallVolume (m + 1) * ρ i ^ (m + 1) := by
  classical
  set n := m + 1 with hn
  have hn0 : 0 < n := Nat.succ_pos m
  set s : Set (𝔼 n) := ball 0 (1 / 2) with hs
  set R : (𝔼 n) → ℝ := fun x ↦ min ρmax ((1 / 2 - ‖x‖) / 2) with hR
  have hRpos : ∀ x ∈ s, 0 < R x := by
    intro x hx
    have : ‖x‖ < 1 / 2 := by simpa [hs] using hx
    exact lt_min hρ (by linarith)
  obtain ⟨t, r, htc, hts, hr, hnull, hdisj⟩ :=
    Besicovitch.exists_disjoint_closedBall_covering_ae (volume : Measure (𝔼 n))
      (fun _ ↦ Ioi 0) s
      (fun x _ δ hδ ↦ ⟨δ / 2, mem_Ioi.2 (half_pos hδ), half_pos hδ, half_lt_self hδ⟩) R hRpos
  set U := ⋃ x ∈ t, closedBall x (r x) with hU
  have hω : 0 < unitBallVolume (n : ℝ) := unitBallVolume_pos (Nat.cast_nonneg _)
  have hω' : 0 < unitBallVolume (n : ℝ) * (1 / 2) ^ n := by positivity
  have hvs : volume s = ENNReal.ofReal (unitBallVolume (n : ℝ) * (1 / 2) ^ n) :=
    volume_ball_eq_unitBallVolume hn0 0 (by norm_num)
  have hle : volume s ≤ ∑' x : t, volume (closedBall (x : 𝔼 n) (r x)) := by
    calc volume s ≤ volume ((s \ U) ∪ U) := measure_mono (by intro x hx; by_cases h : x ∈ U <;> simp [hx, h])
      _ ≤ volume (s \ U) + volume U := measure_union_le _ _
      _ = volume U := by rw [hnull, zero_add]
      _ ≤ _ := measure_biUnion_le volume htc _
  have hlt : ENNReal.ofReal (unitBallVolume (n : ℝ) * (1 / 2) ^ n - ε) <
      ∑' x : t, volume (closedBall (x : 𝔼 n) (r x)) := by
    refine lt_of_lt_of_le ?_ hle
    rw [hvs]
    exact (ENNReal.ofReal_lt_ofReal_iff hω').2 (by linarith)
  rw [tsum_eq_iSup_sum, lt_iSup_iff] at hlt
  obtain ⟨F, hF⟩ := hlt
  have hrpos : ∀ x : t, 0 < r x := fun x ↦ (hr x x.2).2.1
  have hvolF : ∑ x ∈ F, volume (closedBall (x : 𝔼 n) (r x)) =
      ENNReal.ofReal (∑ x ∈ F, unitBallVolume (n : ℝ) * r x ^ n) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦ by have := hrpos x; positivity]
    exact Finset.sum_congr rfl fun x _ ↦
      volume_closedBall_eq_unitBallVolume_of_nonneg hn0 _ (hrpos x).le
  rw [hvolF, ENNReal.ofReal_lt_ofReal_iff'] at hF
  set e := F.equivFin with he
  refine ⟨F.card, fun i ↦ (e.symm i).1, fun i ↦ r (e.symm i).1, ?_, ?_, ?_⟩
  · intro i
    set x : t := (e.symm i).1
    have hx := hr x x.2
    have hxs : ‖(x : 𝔼 n)‖ < 1 / 2 := by simpa [hs] using hts x.2
    refine ⟨hx.2.1, hx.2.2.le.trans (min_le_left _ _), ?_⟩
    have : r x < (1 / 2 - ‖(x : 𝔼 n)‖) / 2 := hx.2.2.trans_le (min_le_right _ _)
    linarith
  · intro i j hij
    have hne : (e.symm i).1 ≠ (e.symm j).1 := by
      intro h
      exact hij (e.symm.injective (Subtype.ext h))
    have hne' : ((e.symm i).1 : 𝔼 n) ≠ ((e.symm j).1 : 𝔼 n) := fun h ↦
      hne (Subtype.ext h)
    have hd := hdisj (e.symm i).1.2 (e.symm j).1.2 hne'
    exact (disjoint_closedBall_closedBall_iff (hrpos _).le (hrpos _).le).1 hd
  · have hsum : ∑ i : Fin F.card, unitBallVolume (n : ℝ) * r (e.symm i).1 ^ n =
        ∑ x ∈ F, unitBallVolume (n : ℝ) * r x ^ n := by
      rw [e.symm.sum_comp (fun y : F ↦ unitBallVolume (n : ℝ) * r y.1 ^ n)]
      exact Finset.sum_coe_sort F (fun x ↦ unitBallVolume (n : ℝ) * r x ^ n)
    have hc : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have h := hsum ▸ hF.1
    simpa only [hn, hc] using h

end RicciGeometry
