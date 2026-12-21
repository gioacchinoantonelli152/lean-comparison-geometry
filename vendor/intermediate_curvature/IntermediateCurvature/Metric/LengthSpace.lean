module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Connected.Clopen

/-!
# Length spaces

Mathlib (at the pinned revision) has no notion of a length space. We define it in the most
direct way, through the metric length of curves: for curves `γ : ℝ → X` we use Mathlib's total
variation `eVariationOn γ (Icc 0 1)`, which is the supremum of `∑ edist (γ tᵢ₊₁) (γ tᵢ)` over
partitions, i.e. the classical (metric) length of `γ|[0,1]`.

* `IsLengthSpace X` : for all `x y`, `edist x y` is the infimum of the lengths of the continuous
  curves `[0,1] → X` from `x` to `y` (the infimum of the empty family is `⊤`).
* `IsLengthSpace.of_forall_exists_lt` : it suffices to produce, for every `r > edist x y`, a curve
  of length `< r` (the inequality `edist x y ≤ length` always holds,
  `edist_le_iInf_eVariationOn`).
* `IsLengthSpace.exists_dist_eq_le` : in a length (pseudo)metric space, for `0 ≤ a ≤ d(x,y)` and
  `ε > 0` there is `z` with `d(x,z) = a` and `d(z,y) ≤ d(x,y) - a + ε`; in particular approximate
  midpoints exist (`IsLengthSpace.exists_approx_midpoint`).
* `edist_ne_top_of_connectedSpace` : in a connected pseudo-emetric space all extended distances
  are finite.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section

namespace IntermediateCurvature

variable {X : Type*}

section EMetric

variable [PseudoEMetricSpace X]

/-- A pseudo-emetric space is a **length space** if the extended distance between any two points
is the infimum of the (metric) lengths `eVariationOn γ (Icc 0 1)` of the continuous curves
`γ : [0,1] → X` from `x` to `y`. -/
def IsLengthSpace (X : Type*) [PseudoEMetricSpace X] : Prop :=
  ∀ x y : X, edist x y = ⨅ (γ : ℝ → X) (_ : ContinuousOn γ (Icc 0 1)) (_ : γ 0 = x)
    (_ : γ 1 = y), eVariationOn γ (Icc 0 1)

/-- The extended distance is always bounded by the length of any curve joining the points. -/
theorem edist_le_iInf_eVariationOn (x y : X) :
    edist x y ≤ ⨅ (γ : ℝ → X) (_ : ContinuousOn γ (Icc 0 1)) (_ : γ 0 = x)
      (_ : γ 1 = y), eVariationOn γ (Icc 0 1) := by
  refine le_iInf fun γ => le_iInf fun _ => le_iInf fun h0 => le_iInf fun h1 => ?_
  rw [← h0, ← h1]
  exact eVariationOn.edist_le γ (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)

/-- Criterion for a length space: curves of length arbitrarily close to the distance exist. -/
theorem IsLengthSpace.of_forall_exists_lt
    (h : ∀ x y : X, ∀ r, edist x y < r → ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧
      γ 1 = y ∧ eVariationOn γ (Icc 0 1) < r) : IsLengthSpace X := by
  intro x y
  refine le_antisymm (edist_le_iInf_eVariationOn x y) ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨γ, hc, h0, h1, hv⟩ := h x y _ hlt
  have hle : (⨅ (γ : ℝ → X) (_ : ContinuousOn γ (Icc 0 1)) (_ : γ 0 = x) (_ : γ 1 = y),
      eVariationOn γ (Icc 0 1)) ≤ eVariationOn γ (Icc 0 1) := by
    refine iInf_le_of_le γ ?_
    refine iInf_le_of_le hc ?_
    refine iInf_le_of_le h0 ?_
    exact iInf_le _ h1
  exact lt_irrefl _ (hle.trans_lt hv)

/-- In a length space, for every `r > edist x y` there is a curve from `x` to `y` of length
`< r`. -/
theorem IsLengthSpace.exists_lt (h : IsLengthSpace X) {x y : X} {r : ℝ≥0∞}
    (hr : edist x y < r) : ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
      eVariationOn γ (Icc 0 1) < r := by
  rw [h x y] at hr
  simp only [iInf_lt_iff] at hr
  obtain ⟨γ, hc, h0, h1, hv⟩ := hr
  exact ⟨γ, hc, h0, h1, hv⟩

/-- In a connected pseudo-emetric space all extended distances are finite: the set of points at
finite distance from `x` is clopen. -/
theorem edist_ne_top_of_connectedSpace [ConnectedSpace X] (x y : X) : edist x y ≠ ⊤ := by
  let S : Set X := {z | edist x z ≠ ⊤}
  have hopen : IsOpen S := by
    refine isOpen_iff_mem_nhds.2 fun z hz => Filter.mem_of_superset (eball_mem_nhds z one_pos) ?_
    intro w hw
    have hw' : edist w z < 1 := hw
    have : edist x w ≤ edist x z + edist z w := edist_triangle _ _ _
    simp only [S, mem_ofPred_eq] at hz ⊢
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hz, ?_⟩) this
    rw [edist_comm]; exact ne_top_of_lt hw'
  have hclosed : IsClosed S := by
    refine isClosed_of_closure_subset fun z hz => ?_
    obtain ⟨w, hwS, hzw⟩ := EMetric.mem_closure_iff.1 hz 1 one_pos
    have : edist x z ≤ edist x w + edist w z := edist_triangle _ _ _
    simp only [S, mem_ofPred_eq] at hwS ⊢
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hwS, ?_⟩) this
    rw [edist_comm]; exact ne_top_of_lt hzw
  have hx : x ∈ S := by simp [S]
  rcases isClopen_iff.1 ⟨hclosed, hopen⟩ with hS | hS
  · simp [hS] at hx
  · have : y ∈ S := hS ▸ mem_univ y
    exact this

end EMetric

section Metric

variable [PseudoMetricSpace X]

/-- In a length (pseudo)metric space, for `0 ≤ a ≤ d(x,y)` and `ε > 0` there is a point `z` with
`d(x,z) = a` and `d(z,y) ≤ d(x,y) - a + ε` (intermediate value theorem along an almost minimizing
curve). -/
theorem IsLengthSpace.exists_dist_eq_le (h : IsLengthSpace X) (x y : X) {a ε : ℝ} (ha : 0 ≤ a)
    (hay : a ≤ dist x y) (hε : 0 < ε) :
    ∃ z, dist x z = a ∧ dist z y ≤ dist x y - a + ε := by
  have hpos : 0 < dist x y + ε := add_pos_of_nonneg_of_pos dist_nonneg hε
  obtain ⟨γ, hc, h0, h1, hv⟩ := h.exists_lt (x := x) (y := y)
    (r := ENNReal.ofReal (dist x y + ε))
    (by rw [edist_dist]; exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 (by linarith))
  have hf : ContinuousOn (fun t => dist x (γ t)) (Icc 0 1) :=
    (continuous_const.dist continuous_id).comp_continuousOn hc
  obtain ⟨t, ht, hta⟩ := intermediate_value_Icc zero_le_one hf
    (show a ∈ Icc (dist x (γ 0)) (dist x (γ 1)) by
      rw [h0, h1, dist_self]; exact ⟨ha, hay⟩)
  refine ⟨γ t, hta, ?_⟩
  have hA : edist (γ 0) (γ t) ≤ eVariationOn γ (Icc 0 t) :=
    eVariationOn.edist_le γ (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1)
  have hB : edist (γ t) (γ 1) ≤ eVariationOn γ (Icc t 1) :=
    eVariationOn.edist_le γ (left_mem_Icc.2 ht.2) (right_mem_Icc.2 ht.2)
  have hsum : eVariationOn γ (Icc 0 t) + eVariationOn γ (Icc t 1) = eVariationOn γ (Icc 0 1) := by
    simpa using eVariationOn.Icc_add_Icc γ (s := univ) ht.1 ht.2 (mem_univ t)
  have key : edist (γ 0) (γ t) + edist (γ t) (γ 1) < ENNReal.ofReal (dist x y + ε) :=
    (add_le_add hA hB).trans_lt (hsum ▸ hv)
  rw [h0, h1, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
    ENNReal.ofReal_lt_ofReal_iff hpos] at key
  simp only at hta
  rw [hta] at key
  linarith

/-- Approximate midpoints in a length (pseudo)metric space. -/
theorem IsLengthSpace.exists_approx_midpoint (h : IsLengthSpace X) (x y : X) {ε : ℝ}
    (hε : 0 < ε) : ∃ z, dist x z = dist x y / 2 ∧ dist z y ≤ dist x y / 2 + ε := by
  obtain ⟨z, hz, hzy⟩ := h.exists_dist_eq_le x y (a := dist x y / 2) (by positivity)
    (by linarith [dist_nonneg (x := x) (y := y)]) hε
  exact ⟨z, hz, by linarith⟩

end Metric

end IntermediateCurvature
