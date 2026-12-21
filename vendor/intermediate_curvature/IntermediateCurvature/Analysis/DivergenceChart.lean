module

public import IntermediateCurvature.Analysis.Gradient

/-!
# The divergence in a chart

For the preferred chart `φ = extChartAt x₀` and a point `z` of its domain, with
`X̂ = coordVF x₀ X` the coordinate expression of a vector field `X` differentiable at `z`:

`div X (z) = tr DX̂(φ z) + tr (w ↦ Γ(φ z)(w, X̂(φ z)))`   (`rdiv_eq_coord`).

Proof: `tangentCoordChange z x₀ z` conjugates `v ↦ ∇_v X` into `DX̂ + Γ(·, X̂)`
(`coordVF_leviCivitaConnection`), and the trace is conjugation invariant.

Also: the coordinate expression of a `C¹` vector field is `C¹` on the chart target
(`contDiffOn_coordVF`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local notation "cov" => CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M

/-- The Christoffel endomorphism `w ↦ Γ(y)(w, u)` of the preferred chart at `x₀` at the coordinate
point `y` (defined to be `0` off the chart target, where the Christoffel form is not bilinear). -/
def christoffelLin (x₀ : M) (y u : E) : E →ₗ[ℝ] E := by
  classical
  exact if hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target then
    { toFun := fun w ↦ christoffelBilin x₀ y w u
      map_add' := fun w w' ↦ christoffelBilin_add_left hy w w' u
      map_smul' := fun c w ↦ christoffelBilin_smul_left hy c w u }
  else 0

theorem christoffelLin_apply {x₀ : M} {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target)
    (u w : E) : christoffelLin x₀ y u w = christoffelBilin x₀ y w u := by
  rw [christoffelLin, dite_eq_left_of_eq_true (eq_true hy)]
  rfl

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The coordinate change `T_zM → E` of the chart at `x₀` and its inverse, the coordinate frame. -/
lemma tangentCoordChange_chartFrame {x₀ z : M} (hz : z ∈ (chartAt E x₀).source) (w : E) :
    tangentCoordChange 𝓘(ℝ, E) z x₀ z (chartFrame (E := E) x₀ z w) = w := by
  have hz' : z ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by rwa [extChartAt_source]
  rw [chartFrame, tangentCoordChange_comp ⟨⟨hz', mem_extChartAt_source z⟩, hz'⟩,
    tangentCoordChange_self hz']

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma chartFrame_tangentCoordChange {x₀ z : M} (hz : z ∈ (chartAt E x₀).source) (v : E) :
    chartFrame (E := E) x₀ z (tangentCoordChange 𝓘(ℝ, E) z x₀ z v) = v := by
  have hz' : z ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by rwa [extChartAt_source]
  rw [chartFrame, tangentCoordChange_comp ⟨⟨mem_extChartAt_source z, hz'⟩, mem_extChartAt_source z⟩,
    tangentCoordChange_self (mem_extChartAt_source z)]

set_option backward.isDefEq.respectTransparency false in
/-- **The divergence in a chart**: `div X (z) = tr DX̂(φ z) + tr Γ(φ z)(·, X̂(φ z))`. -/
theorem rdiv_eq_coord {x₀ z : M} (hz : z ∈ (chartAt E x₀).source)
    {X : Π x : M, TangentSpace 𝓘(ℝ, E) x} (hX : MDiffAt (T% X) z) :
    rdiv X z = LinearMap.trace ℝ E
        (fderiv ℝ (coordVF x₀ X) (extChartAt 𝓘(ℝ, E) x₀ z)).toLinearMap +
      LinearMap.trace ℝ E (christoffelLin x₀ (extChartAt 𝓘(ℝ, E) x₀ z)
        (coordVF x₀ X (extChartAt 𝓘(ℝ, E) x₀ z))) := by
  have hz' : z ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by rwa [extChartAt_source]
  have hy : extChartAt 𝓘(ℝ, E) x₀ z ∈ (extChartAt 𝓘(ℝ, E) x₀).target :=
    (extChartAt 𝓘(ℝ, E) x₀).map_source hz'
  let e : TangentSpace 𝓘(ℝ, E) z ≃ₗ[ℝ] E :=
    LinearEquiv.ofLinearMap (tangentCoordChange 𝓘(ℝ, E) z x₀ z).toLinearMap
      (chartFrame (E := E) x₀ z).toLinearMap
      (LinearMap.ext fun w ↦ tangentCoordChange_chartFrame hz w)
      (LinearMap.ext fun v ↦ chartFrame_tangentCoordChange hz v)
  rw [rdiv, ← LinearMap.trace_conj' _ e, ← map_add]
  congr 1
  refine LinearMap.ext fun w ↦ ?_
  rw [LinearEquiv.conj_apply_apply]
  set v : TangentSpace 𝓘(ℝ, E) z := chartFrame (E := E) x₀ z w with hv
  have hsymm : e.symm w = v := rfl
  rw [hsymm]
  set V : Π x : M, TangentSpace 𝓘(ℝ, E) x := FiberBundle.extend E v with hVdef
  have hV : MDiffAt (T% V) z :=
    ((FiberBundle.contMDiffAt_extend 𝓘(ℝ, E) E v : CMDiffAt 1 (T% V) z)).mdifferentiableAt
      one_ne_zero
  have hVz : V z = v := FiberBundle.extend_apply_self (F := E) v
  have hVc : coordVF x₀ V (extChartAt 𝓘(ℝ, E) x₀ z) = w := by
    rw [coordVF_eq_tangentCoordChange V hz, hVz, hv, tangentCoordChange_chartFrame hz]
  have key := coordVF_leviCivitaConnection hz hV hX
  rw [hVz, hVc] at key
  change tangentCoordChange 𝓘(ℝ, E) z x₀ z (cov X z v) = _
  rw [key, LinearMap.add_apply, christoffelLin_apply hy]
  rfl

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
set_option backward.isDefEq.respectTransparency false in
/-- The coordinate expression of a vector field that is `C^k` on the chart domain is `C^k` on the
chart target. -/
theorem contDiffOn_coordVF {k : ℕ} {x₀ : M} {X : Π x : M, TangentSpace 𝓘(ℝ, E) x}
    (hX : ∀ z ∈ (chartAt E x₀).source, CMDiffAt k (T% X) z) :
    ContDiffOn ℝ k (coordVF x₀ X) (extChartAt 𝓘(ℝ, E) x₀).target := by
  intro y hy
  have hsrc : (extChartAt 𝓘(ℝ, E) x₀).symm y ∈ (chartAt E x₀).source := by
    rw [← extChartAt_source (I := 𝓘(ℝ, E))]; exact (extChartAt 𝓘(ℝ, E) x₀).map_target hy
  have h := ContMDiffWithinAt.mpullbackWithin_vectorField' (t := univ) (n := ∞)
    (s := (extChartAt 𝓘(ℝ, E) x₀).target) (u := range 𝓘(ℝ, E))
    (hX _ hsrc).contMDiffWithinAt (contMDiffWithinAt_extChartAt_symm_range x₀ hy)
    (isInvertible_mfderivWithin_extChartAt_symm hy) hy
    (isOpen_extChartAt_target x₀).uniqueMDiffOn (by exact_mod_cast le_top) (by simp)
    (extChartAt_target_subset_range x₀)
  exact contMDiffWithinAt_vectorSpace_iff_contDiffWithinAt.mp h

end IntermediateCurvature
