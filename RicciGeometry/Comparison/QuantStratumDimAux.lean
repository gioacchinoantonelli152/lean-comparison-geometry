module

public import RicciGeometry.Cone.TangentConeExists
public import RicciGeometry.Comparison.NCRicciLimit

/-!
# Auxiliary lemmas for the Federer step

* `exists_blowup_subseq`: a tangent cone along **given** radii `s_j ≤ 1`, `s_j → 0` (the proof of
  `exists_isTangentCone`, with the radii `1/(j+1)` replaced by arbitrary radii);
* `IsNCRicciLimit.exists_blowup_subseq`: the same for noncollapsed Ricci limits;
* `exists_isCompact_forall_subset`: a sequence of compact sets eventually in every thickening
  of a compact set lies in one compact set (the realization `Z` of Definition 9.6 is not proper).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped Topology

universe u w

namespace RicciGeometry

open IntermediateCurvature

/-- **Tangent cone along given radii.** -/
theorem exists_blowup_subseq {X : Type w} [MetricSpace X] [ProperSpace X] [MeasurableSpace X]
    [BorelSpace X] (hX : IsGeodesicSpace X) {n : ℕ} (hn : 1 ≤ n) {ν : Measure X} {x : X}
    (hν : IsBGMeasure n ν x) (x' : X) {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (hs1 : ∀ j, s j ≤ 1) :
    ∃ (C : Type w) (_ : MetricSpace C) (_ : ProperSpace C) (o : C), IsGeodesicSpace C ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ PointedGHConverges (fun j ↦ toRescaled (s (φ j)) x') o := by
  classical
  have hN : ∀ R θ : ℝ, ∃ N : ℕ, 0 < R → 0 < θ → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∃ S : Finset X, closedBall x' (R * r) ⊆ ⋃ y ∈ S, closedBall y (θ * r) ∧ S.card ≤ N := by
    intro R θ
    by_cases h : 0 < R ∧ 0 < θ
    · obtain ⟨N, hN⟩ := exists_cover_count hn hν x' h.1 h.2
      exact ⟨N, fun _ _ ↦ hN⟩
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose N hN using hN
  have hcov : ∀ i (R θ : ℝ), 0 < R → 0 < θ →
      ∃ t : Finset (Rescaled (s i) X), t.card ≤ N R θ ∧
        closedBall (toRescaled (s i) x') R ⊆ ⋃ w ∈ t, closedBall w θ := by
    intro i R θ hR hθ
    obtain ⟨S, hc, hcard⟩ := hN R θ hR hθ (s i) (hs i) (hs1 i)
    refine ⟨S.image (toRescaled (s i)), Finset.card_image_le.trans hcard, fun y hy ↦ ?_⟩
    have hy' : ofRescaled y ∈ closedBall x' (R * s i) := by
      rw [mem_closedBall]
      rw [mem_closedBall, dist_rescaled (hs i), ofRescaled_toRescaled,
        inv_mul_le_iff₀ (hs i)] at hy
      linarith
    obtain ⟨c, hc', hyc⟩ := mem_iUnion₂.1 (hc hy')
    refine mem_iUnion₂.2 ⟨toRescaled (s i) c, Finset.mem_image_of_mem _ hc', ?_⟩
    rw [mem_closedBall, dist_rescaled (hs i), ofRescaled_toRescaled, inv_mul_le_iff₀ (hs i)]
    rw [mem_closedBall] at hyc
    linarith
  obtain ⟨φ, Y, _, y, hφ, hYp, hYg, hconv⟩ := gromovPrecompactness.{w}
    (fun i ↦ Rescaled (s i) X) (fun i ↦ toRescaled (s i) x') (fun R θ ↦ N R θ)
    (fun i ↦ inferInstance) (fun i ↦ isGeodesicSpace_rescaled hX) hcov
  exact ⟨Y, inferInstance, hYp, y, hYg, φ, hφ, pointedGHConverges_of_pointedConverges hconv⟩

namespace IsNCRicciLimit

/-- Tangent cones of a noncollapsed Ricci limit along given radii `s_j ≤ 1`, `s_j → 0`. -/
theorem exists_blowup_subseq {n : ℕ} {X : Type w} [MetricSpace X] [ProperSpace X] {x : X}
    (hn : 1 ≤ n) (h : IsNCRicciLimit.{u, w} n X x) (x' : X) {s : ℕ → ℝ} (hs : ∀ j, 0 < s j)
    (hs1 : ∀ j, s j ≤ 1) :
    ∃ (C : Type w) (_ : MetricSpace C) (_ : ProperSpace C) (o : C), IsGeodesicSpace C ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ PointedGHConverges (fun j ↦ toRescaled (s (φ j)) x') o := by
  obtain ⟨_, _, ν, hν⟩ := h.exists_isBGMeasure hn
  exact RicciGeometry.exists_blowup_subseq h.isGeodesicSpace hn hν x' hs hs1

end IsNCRicciLimit

/-- A sequence of compact sets that is eventually inside every thickening of a compact set `T`
lies inside a single compact set (in a complete metric space). -/
theorem exists_isCompact_forall_subset {Z : Type*} [MetricSpace Z] [CompleteSpace Z] {T : Set Z}
    (hT : IsCompact T) {B : ℕ → Set Z} (hB : ∀ j, IsCompact (B j))
    (h : ∀ ε > 0, ∀ᶠ j in atTop, B j ⊆ cthickening ε T) :
    ∃ L : Set Z, IsCompact L ∧ ∀ j, B j ⊆ L := by
  have htb : TotallyBounded (T ∪ ⋃ j, B j) := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨t0, ht0, hT0⟩ := Metric.totallyBounded_iff.1 hT.totallyBounded (ε / 2) (half_pos hε)
    have hB' : ∀ j, ∃ t : Set Z, t.Finite ∧ B j ⊆ ⋃ y ∈ t, ball y ε := fun j ↦
      Metric.totallyBounded_iff.1 (hB j).totallyBounded ε hε
    choose tB htB hBc using hB'
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (h (ε / 4) (by positivity))
    refine ⟨t0 ∪ ⋃ j ∈ Set.Iio J, tB j,
      ht0.union (Set.Finite.biUnion (Set.finite_Iio J) fun j _ ↦ htB j), ?_⟩
    intro z hz
    rcases hz with hz | hz
    · obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hT0 hz)
      exact mem_iUnion₂.2 ⟨y, Or.inl hy, mem_ball.2 (lt_trans (mem_ball.1 hzy) (by linarith))⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
      by_cases hjJ : j < J
      · obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hBc j hj)
        exact mem_iUnion₂.2 ⟨y, Or.inr (mem_iUnion₂.2 ⟨j, hjJ, hy⟩), hzy⟩
      · have := hJ j (not_lt.1 hjJ) hj
        rw [hT.cthickening_eq_biUnion_closedBall (by positivity)] at this
        obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 this
        obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.1 (hT0 hp)
        refine mem_iUnion₂.2 ⟨y, Or.inl hy, ?_⟩
        rw [mem_ball]
        have h1 := mem_closedBall.1 hzp
        have h2 := mem_ball.1 hpy
        linarith [dist_triangle z p y]
  refine ⟨closure (T ∪ ⋃ j, B j), htb.closure.isCompact_of_isClosed isClosed_closure,
    fun j ↦ subset_closure.trans' ?_⟩
  exact fun z hz ↦ Or.inr (mem_iUnion.2 ⟨j, hz⟩)

end RicciGeometry
