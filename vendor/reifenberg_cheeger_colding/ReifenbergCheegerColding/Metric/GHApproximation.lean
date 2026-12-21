module

public import ReifenbergCheegerColding.Frozen.GHSourceFormula

import Mathlib.Tactic.Linarith

@[expose] public section

open Set Metric
open scoped ENNReal

universe u v w

namespace ReifenbergCheegerColding

/-- A strict GH bound yields a strict twice-radius approximation, including
empty carriers. This positive-slack statement corrects the unsupported strict
endpoint in source Theorem 4.14; it does not assume an approximating map. -/
theorem exists_approximation_of_ghEDist_lt
    {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {r : ℝ} (hr : 0 < r) (h : ghEDist X Y < ENNReal.ofReal r) :
    ∃ f : X → Y,
      (∀ x x', |dist (f x) (f x') - dist x x'| < 2 * r) ∧
      (∀ y, ∃ x, dist (f x) y < 2 * r) := by
  classical
  rw [ghEDist_source_formula] at h
  obtain ⟨d, hd, hdlt⟩ := sInf_lt_iff.mp h
  obtain ⟨Z, m, a, b, ha, hb, rfl⟩ := hd
  let _ := m
  have hab : Metric.hausdorffEDist (range a) (range b) < ENNReal.ofReal r := by
    rw [hausdorffEDist_eq_iInf_strict_dist]
    exact hdlt
  have hxy : ∀ x, ∃ y, dist (a x) (b y) < r := by
    intro x
    obtain ⟨z, ⟨y, rfl⟩, hz⟩ :=
      Metric.exists_edist_lt_of_hausdorffEDist_lt (mem_range_self x) hab
    exact ⟨y, (ENNReal.ofReal_lt_ofReal_iff hr).mp (by
      simpa only [edist_dist] using hz)⟩
  choose f hf using hxy
  refine ⟨f, ?_, ?_⟩
  · intro x x'
    have hfx := hf x
    have hfx' := hf x'
    have hforward := dist_triangle4 (b (f x)) (a x) (a x') (b (f x'))
    have hbackward := dist_triangle4 (a x) (b (f x)) (b (f x')) (a x')
    rw [hb.dist_eq, ha.dist_eq, dist_comm (b (f x)) (a x)] at hforward
    rw [hb.dist_eq, ha.dist_eq, dist_comm (b (f x')) (a x')] at hbackward
    rw [abs_lt]
    constructor <;> linarith only [hfx, hfx', hforward, hbackward]
  · intro y
    have hba : Metric.hausdorffEDist (range b) (range a) < ENNReal.ofReal r := by
      simpa only [Metric.hausdorffEDist_comm] using hab
    obtain ⟨z, ⟨x, rfl⟩, hz⟩ :=
      Metric.exists_edist_lt_of_hausdorffEDist_lt (mem_range_self y) hba
    have hxy' : dist (b y) (a x) < r :=
      (ENNReal.ofReal_lt_ofReal_iff hr).mp (by simpa only [edist_dist] using hz)
    refine ⟨x, ?_⟩
    have htriangle := dist_triangle (b (f x)) (a x) (b y)
    rw [hb.dist_eq, dist_comm (b (f x)) (a x), dist_comm (a x) (b y)] at htriangle
    linarith only [hf x, hxy', htriangle]

/-- The non-strict source hypothesis is usable with any explicit positive
slack in the approximation radius. No assertion is made at the strict endpoint. -/
theorem exists_approximation_of_ghEDist_le
    {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {δ r : ℝ} (hr : 0 < r) (hδr : δ < r)
    (h : ghEDist X Y ≤ ENNReal.ofReal δ) :
    ∃ f : X → Y,
      (∀ x x', |dist (f x) (f x') - dist x x'| < 2 * r) ∧
      (∀ y, ∃ x, dist (f x) y < 2 * r) := by
  exact exists_approximation_of_ghEDist_lt hr
    (h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hδr))

end ReifenbergCheegerColding
