module

public import RicciGeometry.Comparison.LimitVolumeBoundsLower
public import RicciGeometry.Comparison.Corollary1621Comap
public import RicciGeometry.Measure.DensityComparison

/-!
# `Hⁿ ≤ ν_X` on the regular set

Let `μ` on a realization space `Z` of the convergence (Definition 9.6) be a vague limit of the
push-forwards of `Hⁿ` on the pointed components along a subsequence (closed-set inequality), carried
by `range Ψ`, and locally finite. Then `ν_X := μ.comap Ψ` satisfies `Hⁿ(A) ≤ ν_X(A)` for every set
`A` of points with a Euclidean tangent cone (`hausdorffMeasureNotes_le_comap_of_regular`).

Proof: the lower ball bound `(1 − η) ω_n rⁿ ≤ μ(B̄_r(Ψ y))` at regular points
(`limit_ball_lower_regular`), the density lemma
(`hausdorffMeasureNotes_le_of_forall_frequently_measure_closedBall_ge`) and outer regularity of the
locally finite measure `ν_X` on the proper space `X`; then `η → 0`.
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

/-- **Design step 3.** `Hⁿ ≤ ν_X := μ.comap Ψ` on the set of points with a Euclidean tangent cone,
for every locally finite vague limit `μ` (closed-set inequality) carried by `range Ψ`. -/
theorem hausdorffMeasureNotes_le_comap_of_regular (hn : 1 ≤ n)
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
    (hclosed : ∀ F : Set Z, IsClosed F → Bornology.IsBounded F →
      limsup (fun j ↦ ((hausdorffMeasureNotes (n : ℝ) :
        Measure (PointedComponent n (p (ms j)))).map (Ψi (ms j))) F) atTop ≤ μ F)
    (hconc : μ (range Ψ)ᶜ = 0) {A : Set X} (hA : A ⊆ {x' : X | IsTangentCone X x' (𝔼 n) 0}) :
    (hausdorffMeasureNotes (n : ℝ) : Measure X) A ≤ μ.comap Ψ A := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have := isLocallyFiniteMeasure_comap_of_isometry hΨ μ
  refine ENNReal.le_of_forall_lt_one_mul_le fun a ha ↦ ?_
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  have hat : a ≠ ⊤ := ne_top_of_lt ha
  set t := a.toReal with ht
  have ht0 : 0 < t := ENNReal.toReal_pos ha0 hat
  have ht1 : t < 1 := by
    have := (ENNReal.toReal_lt_toReal hat ENNReal.one_ne_top).2 ha
    simpa using this
  have hta : a = ENNReal.ofReal t := (ENNReal.ofReal_toReal hat).symm
  rw [hta]
  by_contra hlt
  push Not at hlt
  obtain ⟨V, hAV, hV, hVlt⟩ := Set.exists_isOpen_lt_of_lt A _ hlt
  refine lt_irrefl _ (lt_of_le_of_lt ?_ hVlt)
  refine hausdorffMeasureNotes_le_of_forall_frequently_measure_closedBall_ge (μ.comap Ψ) hn0 ht0
    hV hAV ?_
  intro y hy τ hτ
  obtain ⟨ρ, hρ, hlow⟩ := limit_ball_lower_regular hn hRic hconv hΨi hΨ hclause hms hclosed
    (hA hy) (η := 1 - t) (by linarith)
  have hm : 0 < min τ ρ := lt_min hτ hρ
  refine ⟨min τ ρ / 2, ⟨by positivity, by linarith [min_le_left τ ρ]⟩, ?_⟩
  have h1 := hlow (min τ ρ / 2) ⟨by positivity, by linarith [min_le_right τ ρ]⟩
  rw [Real.rpow_natCast]
  refine le_trans (le_of_eq ?_) (h1.trans (measure_closedBall_le_comap_of_isometry hΨ μ hconc y _))
  congr 1
  ring

end Main

end RicciGeometry
