module

public import RicciGeometry.Comparison.Corollary1621Lower
public import RicciGeometry.Comparison.Corollary1621Upper
public import RicciGeometry.Measure.DensityComparisonUpper

/-!
# Vague limits agree with `Hⁿ` on the regular set

* `comap_eq_hausdorffMeasureNotes_of_regular` — **unconditional**: for every locally finite vague
  limit `μ` on a realization space `Z` of the push-forwards of `Hⁿ` on the pointed components along a
  subsequence (open- and closed-set inequalities) carried by `range Ψ`, the pull-back
  `ν_X = μ.comap Ψ` agrees with `Hⁿ` (as outer measures) on every set of points of `X` with a
  Euclidean tangent cone;
* `comap_eq_hausdorffMeasureNotes_of_singular_null` — if moreover the singular set
  `{x' | ¬ IsTangentCone X x' (𝔼 n) 0}` is `Hⁿ`-null, then `ν_X = Hⁿ` (the singular set is also
  `ν_X`-null by the crude bound `ν_X ≤ 2ⁿ·2·Hⁿ`, `measure_le_two_pow_mul_hausdorffMeasureNotes`).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u v w

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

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
  {Z : Type w} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  {Ψi : ∀ i, PointedComponent n (p i) → Z} {Ψ : X → Z}

/-- **Vague limits agree with `Hⁿ` on the regular set (unconditional).** For a locally finite
`μ` on the realization space `Z` with the open- and closed-set inequalities of a vague limit of the
push-forwards of `Hⁿ` on the pointed components along a subsequence `ms`, carried by `range Ψ`:
`μ.comap Ψ A = Hⁿ(A)` for every set `A` of points with a Euclidean tangent cone. -/
theorem comap_eq_hausdorffMeasureNotes_of_regular (hn : 1 ≤ n)
    (hRic : ∀ i, RicciGE n (M i) (-1))
    (hconv : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x)
    (hΨi : ∀ i, Isometry (Ψi i)) (hΨ : Isometry Ψ)
    (hclause : ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
        dist (Ψi i (PointedComponent.base n (p i))) (Ψ x) ≤ ε ∧
        Ψi i '' closedBall (PointedComponent.base n (p i)) R ⊆
          cthickening ε (Ψ '' closedBall x (R + ε)) ∧
        Ψ '' closedBall x R ⊆
          cthickening ε (Ψi i '' closedBall (PointedComponent.base n (p i)) (R + ε)))
    {ms : ℕ → ℕ} (hms : StrictMono ms) {μ : Measure Z} [IsLocallyFiniteMeasure μ]
    (hopen : ∀ U : Set Z, IsOpen U → Bornology.IsBounded U →
      μ U ≤ liminf (fun j ↦ ((hausdorffMeasureNotes (n : ℝ) :
        Measure (PointedComponent n (p (ms j)))).map (Ψi (ms j))) U) atTop)
    (hclosed : ∀ F : Set Z, IsClosed F → Bornology.IsBounded F →
      limsup (fun j ↦ ((hausdorffMeasureNotes (n : ℝ) :
        Measure (PointedComponent n (p (ms j)))).map (Ψi (ms j))) F) atTop ≤ μ F)
    (hconc : μ (range Ψ)ᶜ = 0) {A : Set X} (hA : A ⊆ {x' : X | IsTangentCone X x' (𝔼 n) 0}) :
    μ.comap Ψ A = (hausdorffMeasureNotes (n : ℝ) : Measure X) A :=
  le_antisymm (comap_le_hausdorffMeasureNotes_of_regular hn hRic hconv hΨi hΨ hclause hms hopen hA)
    (hausdorffMeasureNotes_le_comap_of_regular hn hRic hconv hΨi hΨ hclause hms hclosed hconc hA)

/-- **`ν_X = Hⁿ` when the singular set is `Hⁿ`-null.** Same hypotheses as
`comap_eq_hausdorffMeasureNotes_of_regular`, plus `Hⁿ{x' | ¬ IsTangentCone X x' (𝔼 n) 0} = 0`. -/
theorem comap_eq_hausdorffMeasureNotes_of_singular_null (hn : 1 ≤ n)
    (hRic : ∀ i, RicciGE n (M i) (-1))
    (hconv : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x)
    (hΨi : ∀ i, Isometry (Ψi i)) (hΨ : Isometry Ψ)
    (hclause : ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
        dist (Ψi i (PointedComponent.base n (p i))) (Ψ x) ≤ ε ∧
        Ψi i '' closedBall (PointedComponent.base n (p i)) R ⊆
          cthickening ε (Ψ '' closedBall x (R + ε)) ∧
        Ψ '' closedBall x R ⊆
          cthickening ε (Ψi i '' closedBall (PointedComponent.base n (p i)) (R + ε)))
    {ms : ℕ → ℕ} (hms : StrictMono ms) {μ : Measure Z} [IsLocallyFiniteMeasure μ]
    (hopen : ∀ U : Set Z, IsOpen U → Bornology.IsBounded U →
      μ U ≤ liminf (fun j ↦ ((hausdorffMeasureNotes (n : ℝ) :
        Measure (PointedComponent n (p (ms j)))).map (Ψi (ms j))) U) atTop)
    (hclosed : ∀ F : Set Z, IsClosed F → Bornology.IsBounded F →
      limsup (fun j ↦ ((hausdorffMeasureNotes (n : ℝ) :
        Measure (PointedComponent n (p (ms j)))).map (Ψi (ms j))) F) atTop ≤ μ F)
    (hconc : μ (range Ψ)ᶜ = 0)
    (hnull : (hausdorffMeasureNotes (n : ℝ) : Measure X)
      {x' : X | ¬ IsTangentCone X x' (𝔼 n) 0} = 0) :
    μ.comap Ψ = (hausdorffMeasureNotes (n : ℝ) : Measure X) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set R : Set X := {x' : X | IsTangentCone X x' (𝔼 n) 0} with hR
  have hreg : ∀ A ⊆ R, μ.comap Ψ A = (hausdorffMeasureNotes (n : ℝ) : Measure X) A :=
    fun A hA ↦ comap_eq_hausdorffMeasureNotes_of_regular hn hRic hconv hΨi hΨ hclause hms hopen
      hclosed hconc hA
  obtain ⟨r₀, hr₀, hball⟩ := comap_ball_upper_small hn hRic hΨi hΨ hclause hms hopen one_pos
  have hS : μ.comap Ψ {x' : X | ¬ IsTangentCone X x' (𝔼 n) 0} = 0 := by
    have h := measure_le_two_pow_mul_hausdorffMeasureNotes (μ.comap Ψ) hn0 (C := 1 + 1)
      (by norm_num) hr₀ (fun z r hr ↦ by rw [Real.rpow_natCast]; exact hball z r ⟨hr.1, hr.2.le⟩)
      {x' : X | ¬ IsTangentCone X x' (𝔼 n) 0}
    rw [hnull, mul_zero] at h
    exact le_antisymm h bot_le
  have hdiff : ∀ s : Set X, s \ R ⊆ {x' : X | ¬ IsTangentCone X x' (𝔼 n) 0} :=
    fun s y hy ↦ (mem_sdiff y).1 hy |>.2
  ext1 s _
  refine le_antisymm ?_ ?_
  · calc μ.comap Ψ s = μ.comap Ψ (s ∩ R ∪ s \ R) := by rw [inter_union_sdiff]
      _ ≤ μ.comap Ψ (s ∩ R) + μ.comap Ψ (s \ R) := measure_union_le _ _
      _ = (hausdorffMeasureNotes (n : ℝ) : Measure X) (s ∩ R) := by
          rw [hreg (s ∩ R) inter_subset_right, measure_mono_null (hdiff s) hS, add_zero]
      _ ≤ (hausdorffMeasureNotes (n : ℝ) : Measure X) s := measure_mono inter_subset_left
  · calc (hausdorffMeasureNotes (n : ℝ) : Measure X) s =
          (hausdorffMeasureNotes (n : ℝ) : Measure X) (s ∩ R ∪ s \ R) := by rw [inter_union_sdiff]
      _ ≤ (hausdorffMeasureNotes (n : ℝ) : Measure X) (s ∩ R) +
          (hausdorffMeasureNotes (n : ℝ) : Measure X) (s \ R) := measure_union_le _ _
      _ = μ.comap Ψ (s ∩ R) := by
          rw [← hreg (s ∩ R) inter_subset_right, measure_mono_null (hdiff s) hnull,
            add_zero]
      _ ≤ μ.comap Ψ s := measure_mono inter_subset_left

end Main

end RicciGeometry
