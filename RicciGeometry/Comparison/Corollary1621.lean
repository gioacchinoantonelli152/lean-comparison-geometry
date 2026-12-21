module

public import RicciGeometry.Comparison.Corollary1621Subseq
public import RicciGeometry.Comparison.Corollary1621Zero
public import RicciGeometry.Comparison.LimitVolumeBoundsFinite

/-!
# Corollary 16.21, first part, conditional on `SingularSetNullInput`

Lecture notes, Corollary 16.21 (p. 100), first part: if `(M_iⁿ, d_i, x_i) → (X, d, x)` (pointed
Gromov–Hausdorff, Definition 9.6), `Ric_{M_i} ≥ −1` and `inf_i Vol_i(B_1(x_i)) = v > 0`, then
`(M_iⁿ, d_i, x_i, Hⁿ) → (X, d, x, Hⁿ)` (pointed measured GH). Readings: manifolds on the base
point's component, `Hⁿ = hausdorffMeasureNotes n`, local finiteness of `Hⁿ` on `X` asserted.

`corollary_16_21_of_singularNull` is **conditional** on the theorem-shaped input
`SingularSetNullInput`. Route: `n = 0` separately
(`corollary_16_21_of_dim_zero`); for `n ≥ 1`, local finiteness of `Hⁿ` on `X`
(`isLocallyFiniteMeasure_hausdorffMeasureNotes_of_noncollapsed`, unconditional); in the realization
of `hconv`, every subsequence has a further subsequence converging to `Ψ_# Hⁿ`
(`exists_subseq_tendsto_integral_of_singular_null`), so the whole sequence converges
(`Filter.tendsto_of_subseq_tendsto`).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u w

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **Corollary 16.21 (first part), conditional on `SingularSetNullInput`.** -/
theorem corollary_16_21_of_singularNull (hS : SingularSetNullInput.{u, w}) {n : ℕ}
    {M : ℕ → Type u}
    [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
    [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
    [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n)
      (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
    [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
    (hRic : ∀ i, RicciGE n (M i) (-1)) (p : ∀ i, M i)
    (hv : ∃ v > 0, ∀ i, v ≤ (notesVolume n (M i) (eball (p i) (ENNReal.ofReal 1))).toReal)
    [∀ i, MeasurableSpace (PointedComponent n (p i))] [∀ i, BorelSpace (PointedComponent n (p i))]
    {X : Type w} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] {x : X}
    (hconv : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x) :
    ∃ _ : IsLocallyFiniteMeasure (hausdorffMeasureNotes (n : ℝ) : Measure X),
      PointedMeasuredGHConverges (fun i ↦ PointedComponent.base n (p i))
        (fun i ↦ (hausdorffMeasureNotes (n : ℝ) : Measure (PointedComponent n (p i)))) x
        (hausdorffMeasureNotes (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exact corollary_16_21_of_dim_zero hn hRic p hv hconv
  have hn1 : 1 ≤ n := hn
  have hlf := isLocallyFiniteMeasure_hausdorffMeasureNotes_of_noncollapsed hn1 hRic p hv hconv
  have hnull := hS n M hRic p hv X x hconv
  refine ⟨hlf, ?_⟩
  obtain ⟨Z, _, hc, hs, Ψi, Ψ, hΨi, hΨ, hclause⟩ := id hconv
  refine ⟨Z, inferInstance, hc, hs, Ψi, Ψ, hΨi, hΨ, hclause, ?_⟩
  let _ : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  intro φ hφ hb
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨θ, -, hθ⟩ := Filter.strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨ms, -, hlim⟩ := exists_subseq_tendsto_integral_of_singular_null hn1 hRic hconv hnull
    hΨi hΨ hclause (ns ∘ θ) hθ
  exact ⟨θ ∘ ms, hlim φ hφ hb⟩

end RicciGeometry
