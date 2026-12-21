module

public import RicciGeometry.Comparison.Corollary1621CollapsedAuxStep
public import RicciGeometry.Comparison.Corollary1621CollapsedLow

/-!
# Corollary 16.21, second sentence: the collapsed case

`corollary_16_21_collapsed`: if complete Riemannian `n`-manifolds `M_i` with `Ric ≥ -1` and base points
`p_i` satisfy `¬(∗)`, i.e. there is no `v > 0` with `Vol(B_1(p_i)) ≥ v` for all `i`, and the pointed
components converge to a proper metric space `(X, x)` in the pointed Gromov-Hausdorff sense, then
`dim_H X ≤ n - 1`.

Assembly: `n = 0` is contradictory (`false_of_not_hv_of_eq_zero`); `n = 1` is
`dimH_univ_le_zero_of_isCollapsedRicciLimit_one` (a collapsed limit of `1`-manifolds is a point);
`n ≥ 2` follows from `hausdorffMeasure_eq_zero_of_isCollapsedRicciLimit` (the induction on the
dimension of the flat factor) and `dimH_univ_le_pred_of_hausdorffMeasure_eq_zero`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u w

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **Corollary 16.21, second sentence (collapsed case).** If `¬(∗)`, i.e. no `v > 0` bounds
`Vol(B_1(p_i))` from below for all `i`, and the pointed components of the manifolds `M_i` converge to
`(X, x)`, then `dim_H X ≤ n - 1`. -/
theorem corollary_16_21_collapsed {n : ℕ} {M : ℕ → Type u}
    [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
    [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
    [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
    [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
    (hRic : ∀ i, RicciGE n (M i) (-1)) (p : ∀ i, M i)
    (hv : ¬ ∃ v > 0, ∀ i, v ≤ (notesVolume n (M i) (eball (p i) (ENNReal.ofReal 1))).toReal)
    {X : Type w} [MetricSpace X] [ProperSpace X] {x : X}
    (hconv : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x) :
    dimH (univ : Set X) ≤ ((n - 1 : ℕ) : ℝ≥0∞) := by
  rcases n with _ | _ | n
  · exact (false_of_not_hv_of_eq_zero rfl p hv).elim
  · have h := isCollapsedRicciLimit_of_not_hv (X := X) hRic p hv hconv
    simpa using dimH_univ_le_zero_of_isCollapsedRicciLimit_one h
  · have h := isCollapsedRicciLimit_of_not_hv (X := X) hRic p hv hconv
    let _ : MeasurableSpace X := borel X
    have : BorelSpace X := ⟨rfl⟩
    exact dimH_univ_le_pred_of_hausdorffMeasure_eq_zero (by omega) fun s hs ↦
      hausdorffMeasure_eq_zero_of_isCollapsedRicciLimit (by omega) h hs

end RicciGeometry
