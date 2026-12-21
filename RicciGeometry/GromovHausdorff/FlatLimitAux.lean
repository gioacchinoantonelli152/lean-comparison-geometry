module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Isometric on a set; Arzelà–Ascoli for almost isometries

* `IsIsometryOn f S`;
* `exists_isIsometryOn_of_tendsto_dist` (core of `exists_isIsometryOn_of_pointedGHCloseConverges`): if maps `g j : E → Y` into a proper space
  satisfy `d(g j x, g j y) → d(x, y)` on a subset `S` of a second countable space and
  `g j o → b`, then a subsequence converges pointwise on `S` to an isometric embedding of `S`
  sending `o` to `b` (countable dense subset, compact product, diagonal subsequence, Cauchy).
* `retract ρ`: radial retraction onto `closedBall 0 ρ`.

`IsIsometryOn f S`: `f` preserves distances between points of `S` (an isometric embedding of the
subset `S`, with `f` a total function whose values off `S` do not matter).
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped Topology ENNReal

namespace RicciGeometry

/-- `f` is an isometric embedding of `S`: `d(f x, f y) = d(x, y)` for `x, y ∈ S`. -/
def IsIsometryOn {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : X → Y)
    (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) = dist x y

theorem isometry_iff_isIsometryOn_univ {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} : Isometry f ↔ IsIsometryOn f Set.univ :=
  ⟨fun h x _ y _ ↦ h.dist_eq x y, fun h ↦ Isometry.of_dist_eq fun x y ↦ h x trivial y trivial⟩

theorem IsIsometryOn.mono {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y}
    {S T : Set X} (h : IsIsometryOn f S) (hTS : T ⊆ S) : IsIsometryOn f T :=
  fun x hx y hy ↦ h x (hTS hx) y (hTS hy)

/-- **Arzelà–Ascoli for almost isometries** (core of E1). -/
theorem exists_isIsometryOn_of_tendsto_dist {E Y : Type*} [PseudoMetricSpace E]
    [SecondCountableTopology E] [MetricSpace Y] [ProperSpace Y] {S : Set E} {o : E} (ho : o ∈ S)
    {b : Y} {g : ℕ → E → Y} (hb : Tendsto (fun j ↦ g j o) atTop (𝓝 b))
    (hg : ∀ x ∈ S, ∀ y ∈ S, Tendsto (fun j ↦ dist (g j x) (g j y)) atTop (𝓝 (dist x y))) :
    ∃ h : E → Y, h o = b ∧ IsIsometryOn h S := by
  classical
  haveI : Nonempty S := ⟨⟨o, ho⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq S
  set d : ℕ → E := fun n ↦ (u n : E) with hd
  have hdS : ∀ n, d n ∈ S := fun n ↦ (u n).2
  have hdense : ∀ x ∈ S, ∀ ε > 0, ∃ n, dist x (d n) < ε := by
    intro x hx ε hε
    obtain ⟨n, hn⟩ := hu.exists_dist_lt (⟨x, hx⟩ : S) hε
    exact ⟨n, hn⟩
  -- boundedness
  have hbd : ∀ n, ∀ᶠ j in atTop, dist (g j (d n)) b ≤ dist (d n) o + 2 := by
    intro n
    have h1 := hg (d n) (hdS n) o ho
    have h2 : ∀ᶠ j in atTop, dist (g j (d n)) (g j o) < dist (d n) o + 1 :=
      h1.eventually (gt_mem_nhds (by linarith))
    have h3 : ∀ᶠ j in atTop, dist (g j o) b < 1 :=
      (tendsto_iff_dist_tendsto_zero.1 hb).eventually (gt_mem_nhds one_pos)
    filter_upwards [h2, h3] with j hj2 hj3
    linarith [dist_triangle (g j (d n)) (g j o) b]
  let C : ℕ → ℝ := fun n ↦ dist (d n) o + 2
  let s : ℕ → ∀ n : ℕ, Y := fun j n ↦ if dist (g j (d n)) b ≤ C n then g j (d n) else b
  have hK : IsCompact (Set.pi (univ : Set ℕ) fun n ↦ closedBall b (C n)) :=
    isCompact_univ_pi fun n ↦ isCompact_closedBall b (C n)
  have hsK : ∀ j, s j ∈ Set.pi (univ : Set ℕ) fun n ↦ closedBall b (C n) := by
    intro j n _
    simp only [s]
    split_ifs with h
    · exact h
    · exact mem_closedBall_self (by positivity)
  obtain ⟨x₀, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hsK
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hconv : ∀ n, Tendsto (fun j ↦ g (φ j) (d n)) atTop (𝓝 (x₀ n)) := by
    intro n
    have h1 : Tendsto (fun j ↦ s (φ j) n) atTop (𝓝 (x₀ n)) := tendsto_pi_nhds.1 hlim n
    refine h1.congr' ?_
    filter_upwards [hφt.eventually (hbd n)] with j hj
    simp only [s]
    rw [if_pos hj]
  have hcauchy : ∀ x ∈ S, CauchySeq (fun j ↦ g (φ j) x) := by
    intro x hx
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨n, hn⟩ := hdense x hx (ε / 4) (by linarith)
    have h1 : ∀ᶠ j in atTop, dist (g (φ j) x) (g (φ j) (d n)) < ε / 4 :=
      (hφt.eventually ((hg x hx (d n) (hdS n)).eventually (gt_mem_nhds hn)))
    obtain ⟨N1, hN1⟩ := Metric.cauchySeq_iff'.1 (hconv n).cauchySeq (ε / 4) (by linarith)
    obtain ⟨N0, hN0⟩ := eventually_atTop.1 h1
    refine ⟨max N0 N1, fun j hj ↦ ?_⟩
    have a1 := hN0 j (le_trans (le_max_left _ _) hj)
    have a2 := hN0 (max N0 N1) (le_max_left _ _)
    have a3 := hN1 j (le_trans (le_max_right _ _) hj)
    have a4 := hN1 (max N0 N1) (le_max_right _ _)
    have := dist_triangle4 (g (φ j) x) (g (φ j) (d n)) (g (φ (max N0 N1)) (d n))
      (g (φ (max N0 N1)) x)
    rw [dist_comm (g (φ (max N0 N1)) (d n)) (g (φ (max N0 N1)) x)] at this
    have hh := dist_triangle (g (φ j) (d n)) (g (φ N1) (d n)) (g (φ (max N0 N1)) (d n))
    rw [dist_comm (g (φ N1) (d n))] at hh
    linarith
  haveI : Nonempty Y := ⟨b⟩
  choose! h hh using fun x (hx : x ∈ S) ↦ cauchySeq_tendsto_of_complete (hcauchy x hx)
  refine ⟨h, tendsto_nhds_unique (hh o ho) (hb.comp hφt), fun x hx y hy ↦ ?_⟩
  exact tendsto_nhds_unique ((hh x hx).dist (hh y hy))
    ((hg x hx y hy).comp hφt)

end RicciGeometry
