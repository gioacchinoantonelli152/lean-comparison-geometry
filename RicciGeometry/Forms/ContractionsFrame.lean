module

public import RicciGeometry.Forms.ContractionsChart

/-!
# The coordinate frame, its metric dual, and frame sums

For the coordinate frame `E_i = frameF E x i` and its metric dual `E^i = dualFrame E x i`
(`IntermediateCurvature` `Analysis/DualFrame`) at a point `x`:

* `sum_frame_bilin`: `Σ_i Φ(E^i z, E_i z) = Σ_k Φ(e_k, e_k)` for `z` in the chart domain and an
  orthonormal basis `e` of `T_zM`;
* `coordVF_frameF_eventuallyEq`, `cov_frameF`: the chart expression of `E_i` is constant, so
  `∇_v E_i = Γ(v) E_i` at `x`;
* `innerSL_dualFrame_chartFrame`: the covector `E^i♭` has constant chart expression `b^i`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter FiberBundle
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace RicciGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local notation "cov" => CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M

open IntermediateCurvature (frameF dualFrame frameTriv coordVF chartFrame chartCoordField)

/-- Frame sums are basis independent: `Σ_i Φ(E^i z, E_i z) = Σ_k Φ(e_k, e_k)`. -/
theorem sum_frame_bilin {N : Type*} [AddCommGroup N] [Module ℝ N] (x : M) {z : M}
    (hz : z ∈ (frameTriv E x).baseSet)
    (Φ : TangentSpace 𝓘(ℝ, E) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) z →ₗ[ℝ] N) :
    ∑ i, Φ (dualFrame E x i z) (frameF E x i z) = ∑ k, Φ (onb z k) (onb z k) := by
  have := sum_bilin_dual ((frameTriv E x).basisAt (Module.finBasis ℝ E) hz)
    (D := fun i ↦ dualFrame E x i z) (fun i w ↦ IntermediateCurvature.inner_dualFrame hz i w)
    (onb z) Φ
  rw [← this]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [IntermediateCurvature.frameF_apply hz]

theorem frameF_eq_chartCoordField {x z : M} (hz : z ∈ (frameTriv E x).baseSet) (i : Fin (Module.finrank ℝ E)) :
    frameF E x i z = chartCoordField x (Module.finBasis ℝ E i) z := by
  rw [IntermediateCurvature.frameF_apply hz]
  rfl

theorem coordVF_frameF_eq {x : M} {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).target)
    (i : Fin (Module.finrank ℝ E)) :
    coordVF x (frameF E x i) y = Module.finBasis ℝ E i := by
  have hz := IntermediateCurvature.symm_mem_chart_source hy
  have h1 := IntermediateCurvature.coordVF_apply (x₀ := x) (frameF E x i) hz
  have h2 := IntermediateCurvature.coordVF_apply (x₀ := x)
    (chartCoordField x (Module.finBasis ℝ E i)) hz
  rw [(extChartAt 𝓘(ℝ, E) x).right_inv hy] at h1 h2
  rw [← IntermediateCurvature.coordVF_chartCoordField hy (Module.finBasis ℝ E i), h1, h2,
    frameF_eq_chartCoordField hz]

theorem coordVF_frameF_eventuallyEq (x : M) (i : Fin (Module.finrank ℝ E)) :
    coordVF x (frameF E x i) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)] fun _ ↦ Module.finBasis ℝ E i :=
  (eventually_mem_target x).mono
    fun _ hy ↦ coordVF_frameF_eq hy i

/-- `∇_v E_i = Γ(v) E_i` at the centre of the chart. -/
theorem cov_frameF (x : M) (v : TangentSpace 𝓘(ℝ, E) x) (i : Fin (Module.finrank ℝ E)) :
    toE (cov (frameF E x i) x v) = christoffelAt (E := E) x (toE v) (toE (frameF E x i x)) := by
  have hF : MDiffAt (T% (frameF E x i)) x :=
    (IntermediateCurvature.contMDiffAt_frameF (k := 1) x i).mdifferentiableAt one_ne_zero
  have h := fderiv_coordVF_center hF v
  rw [fderiv_coordVF_center_of_eventuallyEq _ (coordVF_frameF_eventuallyEq x i)] at h
  have h0 : ((0 : E →L[ℝ] E) (toE v) : E) = 0 := rfl
  rw [h0] at h
  exact (sub_eq_zero.mp h.symm)

/-- The covector `E^i♭` has the constant chart expression `b^i` (the `i`-th coordinate). -/
theorem innerSL_dualFrame_chartFrame {x z : M} (hz : z ∈ (chartAt E x).source)
    (i : Fin (Module.finrank ℝ E)) (u : E) :
    innerSL ℝ (dualFrame E x i z) (chartFrame (E := E) x z u) =
      (Module.finBasis ℝ E).repr u i := by
  have hz' : z ∈ (frameTriv E x).baseSet := hz
  show ⟪dualFrame E x i z, (chartFrame (E := E) x z u : TangentSpace 𝓘(ℝ, E) z)⟫ = _
  refine (IntermediateCurvature.inner_dualFrame hz' i _).trans ?_
  rw [IntermediateCurvature.chartFrame_eq_symm hz u,
    ← Bundle.Trivialization.linearEquivAt_symm_apply (R := ℝ) (frameTriv E x) z hz' u]
  show (Module.finBasis ℝ E).repr
    (((frameTriv E x).linearEquivAt (R := ℝ) z hz').symm.symm
      (((frameTriv E x).linearEquivAt (R := ℝ) z hz').symm u)) i = _
  rw [LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]

end RicciGeometry
