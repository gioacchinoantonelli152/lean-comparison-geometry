module

public import RicciGeometry.Splitting.RicciLimitHigh
public import RicciGeometry.Splitting.RicciLimitLowDim

/-!
# Theorem 16.2 (splitting theorem for Ricci limits, Cheeger–Colding 1997)

Lecture notes, Theorem 16.2, p. 95 (proof p. 96). Let `(M_iⁿ, g_i)` be complete Riemannian
manifolds with `Ric ≥ -(n-1)δ_i`, `δ_i → 0`, and `(M_i, d_i, x_i) → (X, d, x)` in the pointed
Gromov–Hausdorff sense. If `X` contains a line `γ : ℝ → X`, then there is a complete, boundedly
compact length space `Y` such that `X` is isometric to `ℝ × Y`.

Readings:
* pointed GH convergence is Definition 9.6 (`PointedGHConverges`) with the §9 standing
  assumption: `X` is a proper metric space;
* the pointed metric space of `(M_i, g_i, x_i)` is the connected component of `x_i` with the
  Riemannian distance (`PointedComponent`); no connectedness is assumed;
* a line is a distance-preserving `γ : ℝ → X` (`IsLine`, Definition 12.3 metric reading);
* boundedly compact = `ProperSpace`; length space = `IntermediateCurvature.IsLengthSpace`;
  isometric = `≃ᵢ`; `ℝ × Y` is the `ℓ²` product `WithLp 2 (ℝ × Y)`;
* the conclusion is unpointed and says nothing about `γ` (as printed); `Y` is taken in the
  universe of `X`; the proof's `Z` is the statement's `Y`.
* `n` is arbitrary: for `n = 0` the hypotheses are contradictory (a limit of points has no
  line), for `n = 1` the limit is `ℝ` and `Y` is a point, for `n ≥ 2` the route through
  Lemma 4.1 of arXiv:2608.14507 (`RicciLimitHigh`).
-/

@[expose] public section

noncomputable section

open Set Metric Manifold Bundle Filter
open scoped ENNReal Manifold ContDiff Topology

universe u v

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The one-point space is a length space. -/
theorem isLengthSpace_punit : IsLengthSpace PUnit.{v + 1} :=
  isLengthSpace_of_isGeodesicSpace fun x y ↦ by
    obtain rfl : x = y := Subsingleton.elim _ _
    refine ⟨fun _ ↦ x, rfl, rfl, fun s hs t ht ↦ ?_⟩
    rw [dist_self] at hs ht
    show dist x x = |s - t|
    rw [dist_self, le_antisymm hs.2 hs.1, le_antisymm ht.2 ht.1, sub_self, abs_zero]

/-- **Theorem 16.2** (splitting theorem for Ricci limits, Cheeger–Colding), lecture notes p. 95.
For complete Riemannian `n`-manifolds `M i` with `Ric ≥ -(n-1)δ i`, `δ i → 0`, points `p i`, and
a proper metric space `(X, x)` such that the pointed components of `(M i, p i)` converge to
`(X, x)` in the sense of Definition 9.6: if `X` contains a line `γ`, then `X` is isometric to the
`ℓ²` product `ℝ × Y` of `ℝ` with a complete, boundedly compact (proper) length space `Y`. -/
theorem ricciLimit_splitting {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)]
    [∀ i, ChartedSpace (𝔼 n) (M i)] [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
    [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n)
      (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i, RicciGE n (M i) (-(((n : ℝ) - 1) * δ i))) (p : ∀ i, M i)
    {X : Type v} [MetricSpace X] [ProperSpace X] {x : X}
    (hconv : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x)
    {γ : ℝ → X} (hγ : IsLine γ) :
    ∃ (Y : Type v) (_ : MetricSpace Y), ProperSpace Y ∧ CompleteSpace Y ∧ IsLengthSpace Y ∧
      Nonempty (X ≃ᵢ WithLp 2 (ℝ × Y)) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · exact (ricciLimit_false_of_eq_zero rfl p hconv hγ).elim
    · obtain ⟨e⟩ := ricciLimit_isometryEquiv_real_of_eq_one rfl p hconv hγ
      exact ⟨PUnit.{v + 1}, inferInstance, inferInstance, inferInstance, isLengthSpace_punit,
        ⟨e.trans isometryEquivWithLpPUnit⟩⟩
  · exact ricciLimit_splitting_of_two_le hn hδ hRic p hconv hγ

end RicciGeometry
