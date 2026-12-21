module

public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

open Set Metric
open scoped ENNReal

universe u v w

namespace ReifenbergCheegerColding

/-- Mathlib's Hausdorff extended distance is the infimum of strictly positive
real radii whose strict neighborhoods contain the other set. This includes
empty and unbounded sets with the natural extended-value semantics. -/
theorem hausdorffEDist_eq_iInf_strict_neighborhoods
    {X : Type u} [PseudoEMetricSpace X] (A B : Set X) :
    Metric.hausdorffEDist A B =
      ⨅ (r : ℝ), ⨅ (_ : 0 < r),
        ⨅ (_ : (∀ a ∈ A, Metric.infEDist a B < ENNReal.ofReal r) ∧
          (∀ b ∈ B, Metric.infEDist b A < ENNReal.ofReal r)),
          ENNReal.ofReal r := by
  apply le_antisymm
  · refine le_iInf fun r => le_iInf fun _hr => le_iInf fun h => ?_
    exact Metric.hausdorffEDist_le_of_infEDist
      (fun a ha => (h.1 a ha).le) (fun b hb => (h.2 b hb).le)
  · refine le_of_forall_gt fun d hd => ?_
    obtain ⟨r, _hr_nonneg, hdr, hrd⟩ := ENNReal.lt_iff_exists_real_btwn.mp hd
    have hr : 0 < r :=
      ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hdr)
    have hA : ∀ a ∈ A, Metric.infEDist a B < ENNReal.ofReal r :=
      fun a ha => (Metric.infEDist_le_hausdorffEDist_of_mem ha).trans_lt hdr
    have hB : ∀ b ∈ B, Metric.infEDist b A < ENNReal.ofReal r := by
      intro b hb
      have hBA : Metric.hausdorffEDist B A < ENNReal.ofReal r := by
        simpa only [Metric.hausdorffEDist_comm] using hdr
      exact (Metric.infEDist_le_hausdorffEDist_of_mem hb).trans_lt hBA
    exact (iInf_le_of_le r (iInf_le_of_le hr (iInf_le _ ⟨hA, hB⟩))).trans_lt hrd

/-- Strict extended distance to a set is the source's existence-of-a-nearby-
point condition, with no attainment assumption. -/
theorem infEDist_lt_ofReal_iff_exists_dist_lt
    {X : Type u} [PseudoMetricSpace X] (a : X) (B : Set X)
    {r : ℝ} (hr : 0 < r) :
    Metric.infEDist a B < ENNReal.ofReal r ↔ ∃ b ∈ B, dist a b < r := by
  rw [Metric.infEDist_lt_iff]
  simp only [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr]

/-- Equivalent witness form of the strict-neighborhood infimum. -/
theorem hausdorffEDist_eq_iInf_strict_dist
    {X : Type u} [PseudoMetricSpace X] (A B : Set X) :
    Metric.hausdorffEDist A B =
      ⨅ (r : ℝ), ⨅ (_ : 0 < r),
        ⨅ (_ : (∀ a ∈ A, ∃ b ∈ B, dist a b < r) ∧
          (∀ b ∈ B, ∃ a ∈ A, dist b a < r)),
          ENNReal.ofReal r := by
  rw [hausdorffEDist_eq_iInf_strict_neighborhoods]
  apply iInf_congr
  intro r
  apply iInf_congr
  intro hr
  simp only [infEDist_lt_ofReal_iff_exists_dist_lt _ _ hr]

end ReifenbergCheegerColding
