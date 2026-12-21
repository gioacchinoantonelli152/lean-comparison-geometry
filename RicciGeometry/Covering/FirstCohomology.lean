module

public import RicciGeometry.Splitting.CGCorollary1217BUnconditional
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# First cohomology as `Hom(π₁, ℝ)` and Theorem 5.3 (a) (lecture notes, §5)

Reading: `H¹_dR(M)` is read as `Hom(π₁(M, x), ℝ)` (additive homomorphisms), with `b₁` the
`Module.rank` over `ℝ`.

* `H1Hom`: the group of homomorphisms `π₁(M, x) → ℝ`.
* `theorem_5_3_a`: a compact connected Riemannian manifold with `Ric > 0` has `H1Hom M x = 0`
  (via Corollary 12.17 (B): `π₁` is finite).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

/-- `H¹_dR(M)` read as `Hom(π₁(M, x), ℝ)`. -/
abbrev H1Hom (M : Type u) [TopologicalSpace M] (x : M) : Type u :=
  Additive (FundamentalGroup M x) →+ ℝ

/-- A homomorphism from a finite group to `ℝ` vanishes. -/
theorem subsingleton_addMonoidHom_real_of_finite (G : Type*) [AddGroup G] [Finite G] :
    Subsingleton (G →+ ℝ) := by
  refine ⟨fun φ ψ ↦ ?_⟩
  have h : ∀ φ : G →+ ℝ, φ = 0 := by
    intro φ
    ext g
    have hg : 0 < addOrderOf g := (isOfFinAddOrder_of_finite g).addOrderOf_pos
    have h1 : (addOrderOf g) • φ g = 0 := by
      rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
    simpa [hg.ne'] using h1
  rw [h φ, h ψ]

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

/-- **Theorem 5.3 (a)**: a compact connected Riemannian `n`-manifold with
`Ric > 0` everywhere has `H¹ = Hom(π₁, ℝ) = 0`. -/
theorem theorem_5_3_a [CompactSpace M] [ConnectedSpace M]
    (hRic : ∀ (x : M) (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x))
      (v : TangentSpace 𝓘(ℝ, 𝔼 n) x), v ≠ 0 → 0 < ∑ i, ⟪riemannCurvature x v (e i) (e i), v⟫)
    (x : M) : Subsingleton (H1Hom M x) := by
  have h0 : RicciGE n M 0 := by
    intro y e v
    by_cases hv : v = 0
    · subst hv; simp
    · simpa using (hRic y e v hv).le
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  have hfin : Finite (FundamentalGroup M x) :=
    corollary_12_17_b_unconditional h0 p (hRic p) x
  have : Finite (Additive (FundamentalGroup M x)) := hfin
  exact subsingleton_addMonoidHom_real_of_finite _

end RicciGeometry
