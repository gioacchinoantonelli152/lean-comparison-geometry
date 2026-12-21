module

public import RicciGeometry.GromovHausdorff.Ray
public import IntermediateCurvature.Metric.GHApprox
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.ClusterPt

/-!
# Rays in noncompact proper geodesic spaces and the cocompact-line lemma

Both statements are proved by one Tychonoff cluster-point argument:
`exists_cluster_approx` produces a cluster point in a product of compact sets, and
`cluster_dist_eq` transfers eventually-constant distances to the cluster point.

* `exists_isRay_of_not_compactSpace` — a proper noncompact geodesic space has a ray from any point
  (the notes' exercise in the proof of Theorem 12.15).
* `exists_isLine_of_isRay_cocompact` — a ray whose `G`-translates return to a compact set `K`
  admits a line which is a pointwise limit of translates of shifts of the ray.
-/

@[expose] public section

noncomputable section

open scoped NNReal
open Filter Topology Set Metric

namespace RicciGeometry

/-- Cluster point in a product of compact sets, with the "frequently close on finite sets"
approximation property. -/
theorem exists_cluster_approx {ι X : Type*} [MetricSpace X] (C : ι → Set X)
    (hC : ∀ i, IsCompact (C i)) (f : ℕ → ι → X) (hf : ∀ j i, f j i ∈ C i) :
    ∃ η : ι → X, (∀ i, η i ∈ C i) ∧ ∀ (S : Finset ι) (ε : ℝ), 0 < ε → ∀ J : ℕ,
      ∃ j : ℕ, J ≤ j ∧ ∀ i ∈ S, dist (η i) (f j i) < ε := by
  have hcomp : IsCompact (Set.univ.pi C) := isCompact_univ_pi hC
  obtain ⟨η, hη, hcl⟩ := hcomp.exists_mapClusterPt (f := (atTop : Filter ℕ)) (u := f)
    (le_principal_iff.2 (Filter.mem_map.2 (Filter.Eventually.of_forall fun j ↦ by
      simpa using fun i ↦ hf j i)))
  refine ⟨η, fun i ↦ by simpa using hη i, fun S ε hε J ↦ ?_⟩
  have hmem : {g : ι → X | ∀ i ∈ S, dist (η i) (g i) < ε} ∈ 𝓝 η := by
    have : {g : ι → X | ∀ i ∈ S, dist (η i) (g i) < ε} = ⋂ i ∈ S, (fun g : ι → X ↦ g i) ⁻¹'
        ball (η i) ε := by
      ext g; simp [dist_comm]
    rw [this]
    refine (Filter.biInter_finset_mem S).2 fun i _ ↦ ?_
    exact (continuous_apply i).continuousAt.preimage_mem_nhds (ball_mem_nhds _ hε)
  obtain ⟨j, hj1, hj2⟩ := ((mapClusterPt_iff_frequently.1 hcl) _ hmem).and_eventually
    (eventually_ge_atTop J) |>.exists
  exact ⟨j, hj2, hj1⟩

/-- Distances at a cluster point: if `dist (f j s) (f j t) = c` for large `j`, the same holds at
the cluster point `η`. -/
theorem cluster_dist_eq {ι X : Type*} [MetricSpace X] {η : ι → X} {f : ℕ → ι → X}
    (hη : ∀ (S : Finset ι) (ε : ℝ), 0 < ε → ∀ J : ℕ,
      ∃ j : ℕ, J ≤ j ∧ ∀ i ∈ S, dist (η i) (f j i) < ε) [DecidableEq ι] (s t : ι) (c : ℝ)
    (h : ∃ J : ℕ, ∀ j, J ≤ j → dist (f j s) (f j t) = c) : dist (η s) (η t) = c := by
  obtain ⟨J, hJ⟩ := h
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨j, hj, hd⟩ := hη {s, t} (ε / 2) (half_pos hε) J
  have h1 := hd s (by simp)
  have h2 := hd t (by simp)
  have h3 := hJ j hj
  rw [Real.dist_eq, abs_le]
  have a1 := dist_triangle4 (η s) (f j s) (f j t) (η t)
  have a2 := dist_triangle4 (f j s) (η s) (η t) (f j t)
  have e1 := dist_comm (η s) (f j s)
  have e2 := dist_comm (η t) (f j t)
  constructor <;> linarith

section Ray

open IntermediateCurvature

/-- A proper noncompact geodesic space has a ray starting at any point. -/
theorem exists_isRay_of_not_compactSpace {X : Type*} [MetricSpace X] [ProperSpace X]
    (hX : IsGeodesicSpace X) (hnc : ¬ CompactSpace X) (x₀ : X) :
    ∃ γ : ℝ≥0 → X, γ 0 = x₀ ∧ IsRay γ := by
  classical
  have hfar : ∀ k : ℕ, ∃ x : X, (k : ℝ) ≤ dist x₀ x := by
    by_contra h
    push Not at h
    obtain ⟨k, hk⟩ := h
    apply hnc
    refine ⟨Metric.isCompact_of_isClosed_isBounded isClosed_univ ?_⟩
    exact (Metric.isBounded_iff_subset_closedBall x₀).2 ⟨k, fun x _ ↦ mem_closedBall.2 (by rw [dist_comm]; exact (hk x).le)⟩
  choose x hx using hfar
  choose σ hσ0 hσ1 hσ2 using fun k ↦ hX x₀ (x k)
  set f : ℕ → ℝ≥0 → X := fun k s ↦ σ k (min (s : ℝ) (dist x₀ (x k))) with hfdef
  have hmin : ∀ k (s : ℝ≥0), min (s : ℝ) (dist x₀ (x k)) ∈ Icc 0 (dist x₀ (x k)) := fun k s ↦
    ⟨le_min s.2 dist_nonneg, min_le_right _ _⟩
  have hfx : ∀ k (s : ℝ≥0), dist (f k s) x₀ ≤ s := by
    intro k s
    have := hσ2 k _ (hmin k s) 0 ⟨le_rfl, dist_nonneg⟩
    rw [hσ0] at this
    simp only [hfdef]
    rw [this, sub_zero, abs_of_nonneg (hmin k s).1]
    exact min_le_left _ _
  obtain ⟨η, hηC, hη⟩ := exists_cluster_approx (fun s : ℝ≥0 ↦ closedBall x₀ (s : ℝ))
    (fun s ↦ isCompact_closedBall _ _) f (fun k s ↦ by simpa [dist_comm] using hfx k s)
  have hη0 : η 0 = x₀ := by simpa using hηC 0
  refine ⟨η, hη0, fun s t ↦ ?_⟩
  refine cluster_dist_eq hη s t _ ⟨⌈max (s : ℝ) t⌉₊, fun j hj ↦ ?_⟩
  have hs : (s : ℝ) ≤ dist x₀ (x j) :=
    (le_trans (le_trans (le_max_left _ _) (Nat.le_ceil _)) (by exact_mod_cast hj)).trans (hx j)
  have ht : (t : ℝ) ≤ dist x₀ (x j) :=
    (le_trans (le_trans (le_max_right _ _) (Nat.le_ceil _)) (by exact_mod_cast hj)).trans (hx j)
  simp only [hfdef, min_eq_left hs, min_eq_left ht]
  exact hσ2 j _ ⟨s.2, hs⟩ _ ⟨t.2, ht⟩

end Ray

section Line

/-- **Cocompact-line lemma.** -/
theorem exists_isLine_of_isRay_cocompact {X : Type*} [MetricSpace X] [ProperSpace X] {K : Set X}
    (hK : IsCompact K) (G : Set (X ≃ᵢ X)) (hG : ∀ x, ∃ g ∈ G, g x ∈ K) {γ : ℝ≥0 → X}
    (hγ : IsRay γ) :
    ∃ η : ℝ → X, IsLine η ∧ ∀ (F : Finset ℝ) (ε : ℝ), 0 < ε → ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ ∃ g ∈ G,
      ∀ s ∈ F, dist (η s) (g (γ (Real.toNNReal (s + j)))) < ε := by
  classical
  choose g hgG hgK using fun j : ℕ ↦ hG (γ j)
  set f : ℕ → ℝ → X := fun j s ↦ g j (γ (Real.toNNReal (s + j))) with hfdef
  have hfK : ∀ j s, f j s ∈ cthickening |s| K := by
    intro j s
    refine Metric.mem_cthickening_of_dist_le _ _ _ K (hgK j) ?_
    simp only [hfdef]
    rw [(g j).dist_eq, hγ, Real.coe_toNNReal', NNReal.coe_natCast]
    rcases le_total 0 (s + j) with h | h
    · rw [max_eq_left h]; simp
    · rw [max_eq_right h]
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      rw [zero_sub, abs_neg, abs_of_nonneg this]
      linarith [neg_abs_le s]
  obtain ⟨η, -, hη⟩ := exists_cluster_approx (fun s : ℝ ↦ cthickening |s| K)
    (fun s ↦ hK.cthickening) f hfK
  refine ⟨η, fun s t ↦ ?_, fun F ε hε J ↦ ?_⟩
  · refine cluster_dist_eq hη s t _ ⟨⌈|s| + |t|⌉₊, fun j hj ↦ ?_⟩
    have hj' : |s| + |t| ≤ j := (Nat.le_ceil _).trans (by exact_mod_cast hj)
    have h1 : 0 ≤ s + j := by linarith [neg_abs_le s, abs_nonneg t]
    have h2 : 0 ≤ t + j := by linarith [neg_abs_le t, abs_nonneg s]
    simp only [hfdef]
    rw [(g j).dist_eq, hγ, Real.coe_toNNReal _ h1, Real.coe_toNNReal _ h2]
    congr 1; ring
  · obtain ⟨j, hj, hd⟩ := hη F ε hε J
    exact ⟨j, hj, g j, hgG j, hd⟩

end Line

end RicciGeometry
