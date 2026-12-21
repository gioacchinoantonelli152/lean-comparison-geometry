module

public import RicciGeometry.Soul.Scattering
public import RicciGeometry.Soul.SoulPointAux
public import RicciGeometry.Soul.SoulNoCrit

/-!
# The soul a point gives `M ≅ ℝⁿ`

* `diffeomorph_euclidean_of_noCriticalPoints` -- if `d(·, {x})` has no critical point outside `x`,
  then `𝔼 n ≃ₘ M` (Mathlib `Diffeomorph`): the isotopy lemma with the point tube
  (`tubeData_point`), where `ν{x} = T_xM = 𝔼 n`;
* `soul_point_diffeomorph` -- for the soul, whenever it is a point `{x}`, `M ≅ 𝔼 n`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open Bundle Manifold Set Filter Function Metric Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

/-- **`M ≅ ℝⁿ` when `d(·, {x})` has no critical point.** -/
theorem diffeomorph_euclidean_of_noCriticalPoints (x : M)
    (hcrit : NoCriticalPointsOfDist (n := n) ({x} : Set M)) :
    Nonempty ((𝔼 n) ≃ₘ⟮𝓘(ℝ, 𝔼 n), 𝓘(ℝ, 𝔼 n)⟯ M) := by
  obtain ⟨r, hr, e, he⟩ := exists_isNormalBall (E := 𝔼 n) x
  have h := tubeData_point he hr le_rfl
  obtain ⟨Φ, Ψ, hΦ, hΨ, hmem, hΦΨ, hΨΦ⟩ :=
    isDiffeomorphicToNormalBundle_of_noCriticalPoints_of_tubeData h (singleton_nonempty x)
      isCompact_singleton hcrit
  have hproj : ∀ p, (Ψ p).proj = x := fun p ↦ (hmem p).1
  let eqv : (𝔼 n) ≃ M :=
    { toFun := fun w ↦ Φ (⟨x, w⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)
      invFun := fun p ↦ id (α := 𝔼 n) (Ψ p).2
      left_inv := fun w ↦
        congrArg (fun z : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ (id (α := 𝔼 n) z.2 : 𝔼 n))
          (hΨΦ _ (mk_mem_normalBundleSet_point w))
      right_inv := fun p ↦ by
        have := (eq_mk_of_proj_eq (Ψ p) (hproj p)).symm
        show Φ (⟨x, id (α := 𝔼 n) (Ψ p).2⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) = p
        rw [this]; exact hΦΨ p }
  exact ⟨{ toEquiv := eqv
           contMDiff_toFun :=
             hΦ.comp_contMDiff (contMDiff_tangentBundle_mk (E := 𝔼 n) (M := M) x)
               (fun w ↦ mk_mem_normalBundleSet_point w)
           contMDiff_invFun := contMDiff_fiber_component hΨ hproj }⟩

/-- **Milestone alpha**: the soul of Theorem 13.1, whenever it is a point `{x}`, gives
`M ≅ 𝔼 n`. -/
theorem soul_point_diffeomorph (hnc : ¬ CompactSpace M) (hK : NonnegSectionalCurvature n M) :
    ∃ S : Set M, IsCompact S ∧ IsConnected S ∧ ∃ k : ℕ, k < n ∧
      IsEmbeddedSubmanifold (n := n) k S ∧ IsTotallyGeodesicSet (n := n) k S ∧
      IsTotallyConvex (n := n) S ∧
      ∀ x : M, S = {x} → Nonempty ((𝔼 n) ≃ₘ⟮𝓘(ℝ, 𝔼 n), 𝓘(ℝ, 𝔼 n)⟯ M) := by
  obtain ⟨S, hSc, hSconn, k, hk, hSe, hSg, hStc, hcrit⟩ := exists_soul_noCriticalPoints hnc hK
  refine ⟨S, hSc, hSconn, k, hk, hSe, hSg, hStc, fun x hx ↦ ?_⟩
  subst hx
  exact diffeomorph_euclidean_of_noCriticalPoints x hcrit

end RicciGeometry
