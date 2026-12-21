module

public import RicciGeometry.Manifold.LocalHopfRinow
public import IntermediateCurvature.Geometry.GeodesicReverse

/-!
# Hopf–Rinow and the exponential map (lecture notes, §2.5, pp. 9–10)

Thin restatements, for a complete Riemannian manifold, of the intermediate-curvature results
`geodesicDomain_eq_univ`, `mem_expDomain_of_completeSpace` (so `exp_p(v) = γ_v(1)` is well posed), `contMDiffOn_expMap`,
`mfderiv_expMap_zero`, `expMap_smul`, `curveVel_geodesic_eq_dExp`, `inner_dExp_gauss` and
`exists_expMap_eq_edist`, in the order of the notes ("Consequences of Hopf–Rinow", p. 9, and
"Properties of the exponential map" 1–4, p. 10).

Readings: `M` is a (Hausdorff, extended-metric) Riemannian manifold modelled on a finite-dimensional
`E` with `IsRiemannianManifold` (the extended metric is the Riemannian distance); "complete" is
`CompleteSpace M`; the minimizing-geodesic statement also needs `ConnectedSpace M` (since the distance is `∞` between components). The notes' "γ_v" is the maximal
geodesic `geodesic p v`, and `(exp_p)` is `expMap p`; `γ_v'(t)` is `curveVel E (geodesic p v) t`
read in `E`. Closed bounded sets are compact: `isCompact_closedEBall_of_complete`
(`Analysis/Poincare.lean`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric IntermediateCurvature
open scoped Manifold ContDiff Topology ENNReal

namespace RicciGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M]

/-- **Hopf–Rinow, geodesic completeness** (p. 9, p. 10): in a complete Riemannian manifold the
maximal geodesic `t ↦ γ_v(t)` with `γ_v(0) = p`, `γ_v'(0) = v` is defined on all of `ℝ`. -/
theorem geodesicDomain_eq_univ_of_completeSpace [CompleteSpace M] (p : M) (v : E) :
    geodesicDomain p v = univ :=
  geodesicDomain_eq_univ p v

/-- **Exponential map, property 1** (p. 10): `exp : TM → M`, `v ↦ exp_{π(v)}(v)`, is smooth. -/
theorem contMDiff_expMap_of_completeSpace [CompleteSpace M] :
    ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞
      (fun q : TangentBundle 𝓘(ℝ, E) M ↦ expMap q.1 q.2) := by
  have h := contMDiffOn_expMap (E := E) (M := M)
  have hu : expDomain E M = univ :=
    eq_univ_of_forall fun q : TangentBundle 𝓘(ℝ, E) M ↦ mem_expDomain_of_completeSpace (E := E) q.1 q.2
  rwa [hu, contMDiffOn_univ] at h

omit [IsRiemannianManifold 𝓘(ℝ, E) M] in
/-- **Exponential map, property 2** (p. 10): `d(exp_p)_0 = id`, for `exp_p : T_pM ≅ E → M`. -/
theorem mfderiv_expMap_zero_eq_id (p : M) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun v : E ↦ expMap (E := E) p v) 0 =
      ContinuousLinearMap.id ℝ E :=
  mfderiv_expMap_zero p

/-- **Exponential map, property 3** (p. 10): `γ_v(t) = exp_p(tv)` for every `t ∈ ℝ`, and
`d(exp_p)_{tv}(v) = γ_v'(t)`. -/
theorem geodesic_eq_expMap_smul_and_dExp_self [CompleteSpace M] (p : M) (v : E) :
    (∀ t : ℝ, geodesic p v t = expMap (E := E) p (t • v : E)) ∧
      ∀ t : ℝ, (dExp p (t • v) v : E) = (curveVel E (geodesic p v) t : E) :=
  ⟨fun t ↦ (expMap_smul (mem_geodesicDomain_univ p v t)).symm,
    fun t ↦ (curveVel_geodesic_eq_dExp p v t).symm⟩

/-- **Gauss' lemma, property 4** (p. 10): for `p ∈ M`, `v, w ∈ T_pM`,
`⟨d(exp_p)_v(v), d(exp_p)_v(w)⟩ = ⟨v, w⟩`. -/
theorem inner_dExp_eq_inner_of_completeSpace [CompleteSpace M] (p : M) (v w : E) :
    @inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p v)) _ (dExp p v v) (dExp p v w) =
      @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ v w :=
  inner_dExp_gauss (mem_expDomain_of_completeSpace p v) w

/-- **Hopf–Rinow, minimizing geodesics** (p. 9): in a complete connected Riemannian manifold, for
all `p, q` there is `v ∈ T_pM` with `exp_p v = q`, `d(p, q) = ‖v‖` and the geodesic
`t ↦ exp_p(tv)` minimizing: `d(p, exp_p(tv)) = t‖v‖` for `t ∈ [0, 1]`. -/
theorem exists_expMap_eq_edist_of_completeSpace [CompleteSpace M] [ConnectedSpace M] (p q : M) :
    ∃ v : E, expMap (E := E) p v = q ∧
      edist p q = ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, E) p) _ v) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, edist p (expMap (E := E) p (t • v : E)) =
        ENNReal.ofReal (t * @norm (TangentSpace 𝓘(ℝ, E) p) _ v) :=
  exists_expMap_eq_edist p q

end RicciGeometry
