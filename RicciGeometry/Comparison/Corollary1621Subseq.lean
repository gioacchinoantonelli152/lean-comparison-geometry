module

public import RicciGeometry.Comparison.Corollary1621Regular
public import RicciGeometry.GromovHausdorff.MeasuredCompactness

/-!
# Every subsequence has a sub-subsequence converging to `Ψ_# Hⁿ`

* `eventually_preimage_ball_diff_cthickening_eq_empty` — from the second clause of Definition 9.6:
  for large `i`, the `i`-th space meets `B_R(Ψ x)` only within `ε` of `Ψ(B̄_{R+1}(x))`; this is the
  concentration hypothesis of `MeasuredCompactness.exists_subseq_vague_limit` with the compact sets
  `K R = Ψ(B̄_{R+1}(x))`;
* `exists_subseq_tendsto_integral_of_singular_null` — if the singular set of the limit is `Hⁿ`-null,
  every subsequence `ns` of the push-forwards of `Hⁿ` on the pointed components has a further
  subsequence converging vaguely (continuous test functions with bounded support) to `Ψ_# Hⁿ`:
  the vague limit `μ` satisfies `μ.comap Ψ = Hⁿ`
  (`comap_eq_hausdorffMeasureNotes_of_singular_null`) and `μ = (μ.comap Ψ).map Ψ`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter TopologicalSpace
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u v w

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **Concentration near `Ψ(B̄_{R+1}(x))`** (second clause of Definition 9.6). -/
theorem eventually_preimage_ball_diff_cthickening_eq_empty {A : ℕ → Type u}
    [∀ i, MetricSpace (A i)] {X : Type v} [MetricSpace X] [ProperSpace X] {Z : Type w}
    [MetricSpace Z] {a : ∀ i, A i} {x : X} {Ψi : ∀ i, A i → Z} {Ψ : X → Z}
    (hΨi : ∀ i, Isometry (Ψi i)) (hΨ : Isometry Ψ)
    (hclause : ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
        dist (Ψi i (a i)) (Ψ x) ≤ ε ∧
        Ψi i '' closedBall (a i) R ⊆ cthickening ε (Ψ '' closedBall x (R + ε)) ∧
        Ψ '' closedBall x R ⊆ cthickening ε (Ψi i '' closedBall (a i) (R + ε)))
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, Ψi i ⁻¹' (ball (Ψ x) R \ cthickening ε (Ψ '' closedBall x (R + 1))) = ∅ := by
  set ε' : ℝ := min ε (1 / 2) with hε'def
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' ≤ 1 / 2 := min_le_right _ _
  set R₁ : ℝ := max R 0 + 1 with hR₁
  obtain ⟨i₀, hi₀⟩ := hclause ε' hε' R₁ (by positivity)
  refine eventually_atTop.2 ⟨i₀, fun i hi ↦ ?_⟩
  obtain ⟨h1, h2, -⟩ := hi₀ i hi
  refine eq_empty_iff_forall_notMem.2 fun b hb ↦ ?_
  obtain ⟨hbR, hbε⟩ := hb
  refine hbε ?_
  rw [mem_ball] at hbR
  have hbase : dist b (a i) < R + ε' := by
    rw [← (hΨi i).dist_eq]
    have := dist_triangle (Ψi i b) (Ψ x) (Ψi i (a i))
    rw [dist_comm (Ψ x)] at this
    linarith
  have hmem : Ψi i b ∈ cthickening ε' (Ψ '' closedBall x (R₁ + ε')) :=
    h2 ⟨b, by rw [mem_closedBall]; linarith [le_max_left R 0], rfl⟩
  rw [((isCompact_closedBall _ _).image hΨ.continuous).cthickening_eq_biUnion_closedBall
    hε'.le] at hmem
  obtain ⟨_, ⟨y, -, rfl⟩, hy⟩ := mem_iUnion₂.1 hmem
  have hy' := mem_closedBall.1 hy
  refine mem_cthickening_of_dist_le _ (Ψ y) _ _ ⟨y, ?_, rfl⟩ (hy'.trans (min_le_left _ _))
  rw [mem_closedBall, ← hΨ.dist_eq]
  have := dist_triangle (Ψ y) (Ψi i b) (Ψ x)
  have := dist_comm (Ψ y) (Ψi i b)
  linarith

section Main

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  {p : ∀ i, M i} [∀ i, MeasurableSpace (PointedComponent n (p i))]
  [∀ i, BorelSpace (PointedComponent n (p i))]
  {X : Type v} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] {x : X}
  {Z : Type w} [MetricSpace Z] [CompleteSpace Z] [SeparableSpace Z] [MeasurableSpace Z]
  [BorelSpace Z] {Ψi : ∀ i, PointedComponent n (p i) → Z} {Ψ : X → Z}

/-- **Subsequential convergence to `Ψ_# Hⁿ`** when the singular set is `Hⁿ`-null. -/
theorem exists_subseq_tendsto_integral_of_singular_null (hn : 1 ≤ n)
    (hRic : ∀ i, RicciGE n (M i) (-1))
    (hconv : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x)
    (hnull : (hausdorffMeasureNotes (n : ℝ) : Measure X)
      {x' : X | ¬ IsTangentCone X x' (𝔼 n) 0} = 0)
    (hΨi : ∀ i, Isometry (Ψi i)) (hΨ : Isometry Ψ)
    (hclause : ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
        dist (Ψi i (PointedComponent.base n (p i))) (Ψ x) ≤ ε ∧
        Ψi i '' closedBall (PointedComponent.base n (p i)) R ⊆
          cthickening ε (Ψ '' closedBall x (R + ε)) ∧
        Ψ '' closedBall x R ⊆
          cthickening ε (Ψi i '' closedBall (PointedComponent.base n (p i)) (R + ε)))
    (ns : ℕ → ℕ) (hns : StrictMono ns) :
    ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∀ φ : Z → ℝ, Continuous φ →
      Bornology.IsBounded (Function.support φ) →
      Tendsto (fun j ↦ ∫ z, φ z ∂((hausdorffMeasureNotes (n : ℝ) :
          Measure (PointedComponent n (p (ns (ms j))))).map (Ψi (ns (ms j)))))
        atTop (𝓝 (∫ z, φ z ∂((hausdorffMeasureNotes (n : ℝ) : Measure X).map Ψ))) := by
  have hK : ∀ R : ℝ, IsCompact (Ψ '' closedBall x (R + 1)) :=
    fun R ↦ (isCompact_closedBall _ _).image hΨ.continuous
  have hbound : ∀ R : ℝ, ∃ C : ℝ≥0, ∀ i, ((hausdorffMeasureNotes (n : ℝ) :
      Measure (PointedComponent n (p (ns i)))).map (Ψi (ns i))) (ball (Ψ x) R) ≤ C := by
    intro R
    obtain ⟨C, hC, hCb⟩ := limit_ball_bounded hn hRic hΨi (le_max_right R 0)
    refine ⟨C.toNNReal, fun i ↦ ?_⟩
    rw [ENNReal.coe_toNNReal hC]
    exact (measure_mono (ball_subset_ball (le_max_left R 0))).trans (hCb (ns i) (Ψ x))
  have hconc : ∀ R : ℝ, ∀ ε > 0, ∀ᶠ i in atTop, ((hausdorffMeasureNotes (n : ℝ) :
      Measure (PointedComponent n (p (ns i)))).map (Ψi (ns i)))
        (ball (Ψ x) R \ cthickening ε (Ψ '' closedBall x (R + 1))) = 0 := by
    intro R ε hε
    filter_upwards [hns.tendsto_atTop.eventually
      (eventually_preimage_ball_diff_cthickening_eq_empty hΨi hΨ hclause R hε)] with i hi
    rw [Measure.map_apply (hΨi (ns i)).continuous.measurable
      (isOpen_ball.measurableSet.diff isClosed_cthickening.measurableSet), hi, measure_empty]
  obtain ⟨ms, hms, μ, hμ, hcon, hint, hopen, hclosed⟩ :=
    MeasuredCompactness.exists_subseq_vague_limit
      (fun i ↦ (hausdorffMeasureNotes (n : ℝ) :
        Measure (PointedComponent n (p (ns i)))).map (Ψi (ns i)))
      (Ψ x) (fun R ↦ Ψ '' closedBall x (R + 1)) hK hbound hconc
  have := hμ
  have hcR : μ (range Ψ)ᶜ = 0 :=
    measure_compl_range_eq_zero_of_concentrated μ (Ψ x) _ (fun R ↦ image_subset_range _ _) hcon
  have heq := comap_eq_hausdorffMeasureNotes_of_singular_null hn hRic hconv hΨi hΨ hclause
    (ms := fun j ↦ ns (ms j)) (hns.comp hms) hopen hclosed hcR hnull
  have hμeq : (hausdorffMeasureNotes (n : ℝ) : Measure X).map Ψ = μ := by
    rw [← heq, map_comap_eq_of_isometry hΨ μ hcR]
  refine ⟨ms, hms, fun φ hφ hb ↦ ?_⟩
  rw [hμeq]
  exact hint φ hφ hb

end Main

end RicciGeometry
