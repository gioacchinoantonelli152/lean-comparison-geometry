module

public import RicciGeometry.Bochner.ObataLipschitzAux
public import IntermediateCurvature.Analysis.HessGeodesic

/-!
# Obata rigidity, Step 3b: unit speed of `F ∘ γ` on the open pieces

For a geodesic `γ(t) = exp_a(t u)` of a complete manifold and a time `t₀` with `γ t₀ ∉ {p, q}`,
the curve `F ∘ γ` is differentiable at `t₀` and its velocity has Euclidean norm `‖u‖_a`.
Proof: `γ = exp_p ∘ L ∘ (V ∘ γ)` near `t₀`, the chain rule `γ' = D exp_p (L σ) (L σ')` for
`σ = V ∘ γ`, the model-ball identity `g(D exp_p (L v) (L a), D exp_p (L v) (L a)) =
modelPolarInner k v a a`, and `‖DΨ_v a‖² = modelPolarInner k v a a`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace Real

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Piece

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [CompleteSpace M] [ConnectedSpace M] [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]
  {k : ℝ} {p q : M} {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))} {V : M → 𝔼 (m + 1)}

omit [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)] [CompleteSpace M] [ConnectedSpace M]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] in
/-- The inner product of `T_xM` on `E`-vectors is transported along an equality of base points. -/
theorem tinner_congr_point {x y : M} (hxy : x = y) (a b : 𝔼 (m + 1)) :
    tinner x a b = tinner y a b := by
  subst hxy; rfl

/-- **Unit speed on the pieces.** If `γ(t) = exp_a(t u)` and `γ t₀ ∉ {p, q}`, then `F ∘ γ` has a
derivative `D` at `t₀` with `‖D‖ = ‖u‖_a`. -/
theorem ObataFData.exists_hasDerivAt_F (h : ObataFData k p q L V) {a : M} {u : 𝔼 (m + 1)}
    {t₀ : ℝ} (hp : expMap (E := 𝔼 (m + 1)) a (t₀ • u : 𝔼 (m + 1)) ≠ p)
    (hq : expMap (E := 𝔼 (m + 1)) a (t₀ • u : 𝔼 (m + 1)) ≠ q) :
    ∃ D : 𝔼 (m + 1 + 1),
      HasDerivAt (fun t : ℝ ↦ obataF k q V (expMap (E := 𝔼 (m + 1)) a (t • u : 𝔼 (m + 1)))) D t₀ ∧
        ‖D‖ = @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) a) _ u := by
  set γ : ℝ → M := fun t ↦ expMap (E := 𝔼 (m + 1)) a (t • u : 𝔼 (m + 1)) with hγdef
  have hx₀B : γ t₀ ∈ eball p (ENNReal.ofReal (π / √k)) := h.mem_eball_iff.2 hq
  have hBo : IsOpen (eball p (ENNReal.ofReal (π / √k))) := Metric.isOpen_eball
  have hdom : t₀ ∈ geodesicDomain a u := mem_geodesicDomain_of_complete a u t₀
  have hγ := hasMFDerivAt_expMap_smul (p := a) (u := u) (t := t₀) hdom
  have hγc : ContinuousAt γ t₀ := hγ.continuousAt
  have hBev : ∀ᶠ τ in 𝓝 t₀, γ τ ∈ eball p (ENNReal.ofReal (π / √k)) :=
    hγc.eventually (hBo.mem_nhds hx₀B)
  have hVmd : MDifferentiableAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ, 𝔼 (m + 1)) V (γ t₀) :=
    ((h.smooth.contMDiffAt (hBo.mem_nhds hx₀B)).mdifferentiableAt (by simp))
  have hσmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼 (m + 1)) (fun t : ℝ ↦ V (γ t)) t₀ :=
    hVmd.comp t₀ hγ.mdifferentiableAt
  have hσdiff : DifferentiableAt ℝ (fun t : ℝ ↦ V (γ t)) t₀ :=
    mdifferentiableAt_iff_differentiableAt.mp hσmd
  have hσd : HasDerivAt (fun t : ℝ ↦ V (γ t)) (deriv (fun t : ℝ ↦ V (γ t)) t₀) t₀ :=
    hσdiff.hasDerivAt
  set σ' : 𝔼 (m + 1) := deriv (fun t : ℝ ↦ V (γ t)) t₀ with hσ'def
  have hc : HasDerivAt (fun t : ℝ ↦ L (V (γ t))) (L σ') t₀ :=
    (L : (𝔼 (m + 1)) →L[ℝ] (𝔼 (m + 1))).hasFDerivAt.comp_hasDerivAt t₀ hσd
  have hexp := hasMFDerivAt_expMap_comp (p := p) (c := fun t : ℝ ↦ L (V (γ t))) (c' := L σ')
    (u := L (V (γ t₀))) (τ := t₀) (mem_expDomain_of_completeSpace p _) rfl hc
  have heq : γ =ᶠ[𝓝 t₀] fun τ : ℝ ↦ expMap (E := 𝔼 (m + 1)) p (L (V (γ τ))) := by
    filter_upwards [hBev] with τ hτ
    exact (h.inv (γ τ) hτ).2.symm
  have hexp' := hexp.congr_of_eventuallyEq heq
  have hvec : dExp a (t₀ • u) u = dExp p (L (V (γ t₀))) (L σ') := by
    have h3 := DFunLike.congr_fun (hγ.mfderiv.symm.trans hexp'.mfderiv) (1 : ℝ)
    have hA : (dExp a (t₀ • u) u : 𝔼 (m + 1)) =
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (dExp a (t₀ • u) u)) 1 := by simp
    have hB : (tangentSpaceCast 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) p (L (V (γ t₀))))
        (γ t₀)) ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (dExp p (L (V (γ t₀))) (L σ'))) 1) = (dExp p (L (V (γ t₀))) (L σ') : 𝔼 (m + 1)) := by
      rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
      rfl
    exact hA.trans (h3.trans hB)
  -- the speed identity
  obtain ⟨hv, hvx⟩ := h.inv (γ t₀) hx₀B
  have hn := norm_dExp_smul_self (p := a) (v := u) (t := t₀) hdom
  have hmet := h.model.metric (V (γ t₀)) hv σ' σ'
  have hspeed : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) a) _ u ^ 2 =
      modelPolarInner k (V (γ t₀)) σ' σ' := by
    rw [← hn]
    have e1 : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (γ t₀)) _ (dExp a (t₀ • u) u) ^ 2 =
        tinner (E := 𝔼 (m + 1)) (γ t₀) (dExp a (t₀ • u) u) (dExp a (t₀ • u) u) :=
      (tinner_self (E := 𝔼 (m + 1)) (γ t₀) (dExp a (t₀ • u) u)).symm
    rw [e1, hvec, ← hmet]
    exact tinner_congr_point hvx.symm _ _
  -- the chart `Ψ`
  have hv0 : V (γ t₀) ≠ 0 := by
    intro h0
    apply hp
    have h0' : expMap (E := 𝔼 (m + 1)) p (0 : 𝔼 (m + 1)) = p := expMap_zero p
    have : expMap (E := 𝔼 (m + 1)) p (L (V (γ t₀))) = p := by rw [h0, map_zero]; exact h0'
    exact (hvx.symm.trans this)
  have hΨ := polarSphere_hasFDerivAt k h.pos (sphereE0 (m + 1)) (sphereIota (m + 1)) hv0
  have hcomp := hΨ.comp_hasDerivAt t₀ hσd
  have heqF : (fun t : ℝ ↦ obataF k q V (γ t)) =ᶠ[𝓝 t₀]
      fun t : ℝ ↦ polarSphere k (sphereE0 (m + 1)) (sphereIota (m + 1)) (V (γ t)) := by
    filter_upwards [hBev] with τ hτ
    exact obataF_of_ne (h.mem_eball_iff.1 hτ)
  refine ⟨_, hcomp.congr_of_eventuallyEq heqF, ?_⟩
  have hnorm := polarSphere_norm_sq_fderiv h.pos (norm_sphereE0 (m + 1))
    (inner_sphereE0_sphereIota (m + 1)) hv0 σ'
  rw [← hspeed] at hnorm
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hnorm

end Piece

end RicciGeometry
