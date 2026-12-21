module

public import IntermediateCurvature.Analysis.HessGeodesic

/-!
# `Hess h ≈ 2g` along minimizing segments (supporting Lemma 18.10)

Lecture notes, proof of Lemma 18.10, estimate (36) (p. 130): along a unit-speed minimizing
segment `τ` from `x` to `z`, `D = d(x, z)`,

`|D (h ∘ τ)'(D) − (h z − h x) − D²| ≤ D ∫_0^D |∇²h − 2g|(τ(r)) dr`,

i.e. (36) with the sup term removed (the notes then insert `h ≈ d_p²`). This is the conical
analogue of the source's H1 (`IntermediateCurvature.abs_inner_rgrad_distFn_sub_le`, `Hess w ≈ 0`)
and is proved the same way (Taylor bound for `s ↦ h(τ s) − s²`).

* `hessConeErrE E w z = |∇²w − 2g|(z)` (Hilbert–Schmidt, as an extended real);
* `ofReal_abs_inner_rhess_sub_two_le`: `|⟪∇²w(v), v⟫ − 2| ≤ |∇²w − 2g|` for a unit vector `v`;
* `ofReal_abs_taylor_expMap_cone_le`: the Taylor bound along a radial unit-speed geodesic;
* **`abs_inner_rgrad_distFn_cone_le`**: if `d_x` is differentiable at `z` and `w` is smooth near
  every minimizing segment from `x` to `z`,
  `|d(x,z) ⟪∇d_x, ∇w⟫(z) − (w z − w x) − d(x,z)²| ≤ d(x,z) F_{|∇²w − 2g|}(x, z)`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

variable (E) in
/-- `|∇²w − 2g|(z)` (Hilbert–Schmidt norm of `Hess w − 2 id`), as an extended real. -/
def hessConeErrE (w : M → ℝ) (z : M) : ℝ≥0∞ :=
  ENNReal.ofReal √(hsNormSq (rhess E w z -
    (2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) z)))

/-- `|⟪Hess w (v), v⟫ − 2| ≤ |∇²w − 2g|` for a unit vector `v`. -/
theorem ofReal_abs_inner_rhess_sub_two_le (w : M → ℝ) {z : M} {v : TangentSpace 𝓘(ℝ, E) z}
    (hv : ‖v‖ = 1) : ENNReal.ofReal |⟪rhess E w z v, v⟫ - 2| ≤ hessConeErrE E w z := by
  refine ENNReal.ofReal_le_ofReal ?_
  set A := rhess E w z - (2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) z) with hA
  have e : ⟪rhess E w z v, v⟫ - 2 = ⟪A v, v⟫ := by
    rw [hA, sub_apply, inner_sub_left, smul_apply,
      ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
    ring
  rw [e]
  calc |⟪A v, v⟫| ≤ ‖A v‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖A‖ * ‖v‖ * ‖v‖ := by gcongr; exact A.le_opNorm v
    _ = ‖A‖ := by rw [hv, mul_one, mul_one]
    _ ≤ √(hsNormSq A) := opNorm_le_sqrt_hsNormSq _

variable [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]

/-- **Taylor bound for `Hess w ≈ 2g`** along a unit-speed radial geodesic `γ(t) = exp_p(t θ)`:
`|D ⟪∇w(γ D), γ'(D)⟫ − (w(γ D) − w p) − D²| ≤ D ∫_0^D |∇²w − 2g|(γ t) dt`. -/
theorem ofReal_abs_taylor_expMap_cone_le {w : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hw : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ w U) {p : M} {θ : E}
    (hθ : @norm (TangentSpace 𝓘(ℝ, E) p) _ θ = 1) {D : ℝ} (hD : 0 ≤ D)
    (hγU : ∀ t ∈ Icc 0 D, expMap (E := E) p (t • θ : E) ∈ U) :
    ENNReal.ofReal |D * ⟪rgrad (E := E) w (expMap (E := E) p (D • θ : E)), dExp p (D • θ) θ⟫ -
        (w (expMap (E := E) p (D • θ : E)) - w p) - D ^ 2| ≤
      ENNReal.ofReal D * ∫⁻ t in Ioo 0 D, hessConeErrE E w (expMap (E := E) p (t • θ : E)) := by
  have h := ofReal_abs_taylor_le (f := fun s ↦ w (expMap (E := E) p (s • θ : E)) - s ^ 2)
    (f' := fun s ↦ mvfderiv 𝓘(ℝ, E) w (expMap (E := E) p (s • θ : E)) (dExp p (s • θ) θ) -
      2 * s)
    (f'' := fun s ↦ ⟪rhess E w (expMap (E := E) p (s • θ : E)) (dExp p (s • θ) θ),
      dExp p (s • θ) θ⟫ - 2)
    (G := fun s ↦ hessConeErrE E w (expMap (E := E) p (s • θ : E))) hD
    (fun s hs ↦ (hasDerivAt_comp_expMap_smul
      ((hw.contMDiffAt (hU.mem_nhds (hγU s hs))).mdifferentiableAt (by simp))).sub
      (by simpa using hasDerivAt_pow 2 s))
    (fun s hs ↦ (hasDerivAt_mvfderiv_expMap_smul hU hw (hγU s hs)).sub
      (by simpa using (hasDerivAt_id s).const_mul (2 : ℝ)))
    (fun s _ ↦ ofReal_abs_inner_rhess_sub_two_le w
      ((norm_dExp_smul_self (mem_geodesicDomain_of_complete p θ s)).trans hθ))
  simp only [expMap_zero_smul] at h
  rw [← inner_rgrad] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  rw [← abs_neg]
  congr 1
  ring

/-- **(36) without the sup term** (conical H1): if the distance function `d_x` is differentiable
at `z` and `w` is smooth on an open set containing every unit-speed minimizing segment from `x`
to `z`, then `|d(x,z) ⟪∇d_x(z), ∇w(z)⟫ − (w z − w x) − d(x,z)²| ≤ d(x,z) F_{|∇²w−2g|}(x, z)`. -/
theorem abs_inner_rgrad_distFn_cone_le [ConnectedSpace M] {w : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hw : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ w U) {x z : M}
    (hd : MDiffAt (distFn x) z)
    (hsegU : ∀ γ : ℝ → M, IsUnitSegment x z γ → ∀ t ∈ Icc 0 (edist x z).toReal, γ t ∈ U) :
    ENNReal.ofReal |(edist x z).toReal * ⟪rgrad (E := E) (distFn x) z, rgrad (E := E) w z⟫ -
        (w z - w x) - (edist x z).toReal ^ 2| ≤
      ENNReal.ofReal (edist x z).toReal * segmentIntegral (hessConeErrE E w) x z := by
  rcases (ENNReal.toReal_nonneg (a := edist x z)).eq_or_lt with h0 | hD
  · have hxz : x = z := by
      have hne := edist_ne_top_of_connectedSpace x z
      refine edist_eq_zero.mp ?_
      rw [← ENNReal.ofReal_toReal hne, ← h0, ENNReal.ofReal_zero]
    subst hxz
    simp
  have h0 : ENNReal.ofReal (edist x z).toReal ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hD
  rw [segmentIntegral, ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  refine le_iInf fun γ ↦ ?_
  rw [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  refine le_iInf fun hγ ↦ ?_
  obtain ⟨θ, hθ, hseg, hrep⟩ := IsUnitSegment.exists_eq_expMap (E := E) hγ hD
  set D := (edist x z).toReal with hDdef
  have hz : z = expMap (E := E) x (D • θ : E) := by
    rw [← hrep D ⟨hD.le, le_rfl⟩]; exact hγ.2.1.symm
  have hint : ∫⁻ t in Ioo 0 D, hessConeErrE E w (γ t) =
      ∫⁻ t in Ioo 0 D, hessConeErrE E w (expMap (E := E) x (t • θ : E)) :=
    setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      rw [hrep t (Ioo_subset_Icc_self ht)]
  rw [hint]
  have h := ofReal_abs_taylor_expMap_cone_le hU hw hθ hD.le fun t ht ↦ by
    rw [← hrep t ht]; exact hsegU γ hγ t ht
  refine le_trans (le_of_eq ?_) h
  clear_value D
  subst hz
  rw [rgrad_distFn_eq_of_mem_segDom hθ hD hseg hd, real_inner_comm (dExp x (D • θ) θ)]

end RicciGeometry
