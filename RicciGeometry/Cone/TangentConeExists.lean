module

public import RicciGeometry.Cone.TangentCone
public import RicciGeometry.Cone.TangentConeExistsCover
public import RicciGeometry.GromovHausdorff.LimitGeodesic

/-!
# Existence of tangent cones for a space with a Bishop–Gromov measure

`exists_isTangentCone`: if `X` is a proper geodesic space carrying an `IsBGMeasure n ν x`
(`n ≥ 1`), then at every point `x'` there is a tangent cone `(C, o)` (Definition 9.6 limit of
`(X, r_{φ j}⁻¹ d, x')`, `r_j = 1/(j+1)`), with `C` a proper geodesic space in the universe of `X`.
The proof is Gromov precompactness applied to the rescalings, whose covering numbers are bounded
independently of the scale by `exists_cover_count`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped Topology

universe w

namespace RicciGeometry

open IntermediateCurvature

/-- **Existence of a tangent cone** (noncollapsed limit spaces, `IsBGMeasure` package). -/
theorem exists_isTangentCone {X : Type w} [MetricSpace X] [ProperSpace X] [MeasurableSpace X]
    [BorelSpace X] (hX : IsGeodesicSpace X) {n : ℕ} (hn : 1 ≤ n) {ν : Measure X} {x : X}
    (hν : IsBGMeasure n ν x) (x' : X) :
    ∃ (C : Type w) (_ : MetricSpace C) (_ : ProperSpace C) (o : C),
      IsGeodesicSpace C ∧ IsTangentCone X x' C o := by
  classical
  set s : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1) with hs_def
  have hs : ∀ j, 0 < s j := fun j ↦ by positivity
  have hs1 : ∀ j, s j ≤ 1 := fun j ↦ by
    rw [hs_def]
    exact (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  have hs0 : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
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
  exact ⟨Y, inferInstance, hYp, y, hYg, s, hs, hs0, φ, hφ,
    pointedGHConverges_of_pointedConverges hconv⟩

end RicciGeometry
