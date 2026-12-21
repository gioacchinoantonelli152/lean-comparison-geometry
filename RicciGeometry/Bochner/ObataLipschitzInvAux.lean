module

public import RicciGeometry.Bochner.ObataLipschitz

/-!
# Obata rigidity, Step 3b: `F` is onto and pulled-back arcs have unit speed (set-up)

* `ObataFData.V_expMap`, `ObataFData.obataF_expMap`: on the open ball `F (exp_p (L v)) = Ψ v`.
* `ObataFData.range_eq`: `F` maps onto the sphere of radius `1/√k`.
* `ObataFData.isClosedEmbedding`: `F` is a closed embedding (`M` compact).
* `ObataFData.beta_data`: for a smooth curve `c` on the sphere avoiding `N` and `S` at time `τ`, the
  curve `β = exp_p ∘ L ∘ Ψ⁻¹ ∘ c` is smooth at `τ` and its Riemannian speed is `‖c'(τ)‖`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace Real

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Inv

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [CompleteSpace M] [ConnectedSpace M] [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]
  {k : ℝ} {p q : M} {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))} {V : M → 𝔼 (m + 1)}

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)] [CompleteSpace M] [ConnectedSpace M]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] in
/-- On the open ball, `exp_p (L v)` lies in `B_{π/√k}(p)` and `V (exp_p (L v)) = v`. -/
theorem ObataFData.V_expMap (h : ObataFData k p q L V) {v : 𝔼 (m + 1)}
    (hv : v ∈ ball (0 : 𝔼 (m + 1)) (π / √k)) :
    expMap (E := 𝔼 (m + 1)) p (L v) ∈ eball p (ENNReal.ofReal (π / √k)) ∧
      V (expMap (E := 𝔼 (m + 1)) p (L v)) = v := by
  have hx : expMap (E := 𝔼 (m + 1)) p (L v) ∈ eball p (ENNReal.ofReal (π / √k)) := by
    rw [← h.model.image_eq]
    exact ⟨v, hv, rfl⟩
  obtain ⟨hVb, hVx⟩ := h.inv _ hx
  exact ⟨hx, h.model.injOn hVb hv hVx⟩

/-- `F (exp_p (L v)) = Ψ v` on the open ball. -/
theorem ObataFData.obataF_expMap (h : ObataFData k p q L V) {v : 𝔼 (m + 1)}
    (hv : v ∈ ball (0 : 𝔼 (m + 1)) (π / √k)) :
    obataF k q V (expMap (E := 𝔼 (m + 1)) p (L v)) =
      polarSphere k (sphereE0 (m + 1)) (sphereIota (m + 1)) v := by
  obtain ⟨hx, hV⟩ := h.V_expMap hv
  rw [obataF_of_ne (h.mem_eball_iff.1 hx), hV]

/-- **`F` is onto the round sphere.** -/
theorem ObataFData.range_eq (h : ObataFData k p q L V) :
    range (obataF k q V) = sphere (0 : 𝔼 (m + 1 + 1)) (1 / √k) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    rw [mem_sphere_zero_iff_norm]
    exact h.norm_F x
  · intro hy
    by_cases hS : y = sphereSouth m k
    · exact ⟨q, by rw [obataF_q, hS]⟩
    · have hmem : y ∈ sphere (0 : 𝔼 (m + 1 + 1)) (1 / √k) \
          {-((1 / √k) • sphereE0 (m + 1))} := ⟨hy, hS⟩
      rw [← image_polarSphere_ball (n := m + 1) h.pos] at hmem
      obtain ⟨v, hv, rfl⟩ := hmem
      exact ⟨expMap (E := 𝔼 (m + 1)) p (L v), h.obataF_expMap hv⟩

/-- `F` is a closed embedding when `M` is compact. -/
theorem ObataFData.isClosedEmbedding [CompactSpace M] (h : ObataFData k p q L V) :
    Topology.IsClosedEmbedding (obataF k q V) :=
  h.continuous.isClosedEmbedding h.injective

/-- **Speed of a pulled-back curve.** Let `c` be a smooth curve on the sphere of radius `1/√k`
with `c τ ∉ {N, S}`. Then `β = exp_p ∘ L ∘ Ψ⁻¹ ∘ c` is smooth at `τ` and
`‖β'(τ)‖_g = ‖c'(τ)‖`. -/
theorem ObataFData.beta_data (h : ObataFData k p q L V) {c : ℝ → 𝔼 (m + 1 + 1)}
    (hc : ContDiff ℝ ∞ c) (hn : ∀ t, ‖c t‖ = 1 / √k) {τ : ℝ}
    (hN : c τ ≠ (1 / √k) • sphereE0 (m + 1)) (hS : c τ ≠ sphereSouth m k) :
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼 (m + 1)) ∞
        (fun t : ℝ ↦ expMap (E := 𝔼 (m + 1)) p (L (polarSphereInv (m + 1) k (c t)))) τ ∧
      @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1))
          (expMap (E := 𝔼 (m + 1)) p (L (polarSphereInv (m + 1) k (c τ))))) _
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼 (m + 1))
          (fun t : ℝ ↦ expMap (E := 𝔼 (m + 1)) p (L (polarSphereInv (m + 1) k (c t)))) τ 1) =
        ‖deriv c τ‖ := by
  have hs : 0 < √k := Real.sqrt_pos.2 h.pos
  set σ : ℝ → 𝔼 (m + 1) := fun t ↦ polarSphereInv (m + 1) k (c t) with hσdef
  have hS' : c τ ≠ -((1 / √k) • sphereE0 (m + 1)) := hS
  have hdom := mem_smoothDomain_of_sphere h.pos (hn τ) hN hS'
  have hDo : IsOpen {y : 𝔼 (m + 1 + 1) | sphereProj (m + 1) y ≠ 0 ∧
      |√k * ⟪sphereE0 (m + 1), y⟫| < 1} := by
    have h1 : IsOpen {y : 𝔼 (m + 1 + 1) | sphereProj (m + 1) y ≠ 0} :=
      isOpen_ne_fun (sphereProj (m + 1)).continuous continuous_const
    have h2 : IsOpen {y : 𝔼 (m + 1 + 1) | |√k * ⟪sphereE0 (m + 1), y⟫| < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    exact h1.inter h2
  have hσ : ContDiffAt ℝ ∞ σ τ :=
    ((contDiffOn_polarSphereInv h.pos).contDiffAt (hDo.mem_nhds hdom)).comp τ hc.contDiffAt
  have hσd : HasDerivAt σ (deriv σ τ) τ := (hσ.differentiableAt (by simp)).hasDerivAt
  have hball : ∀ t, σ t ∈ ball (0 : 𝔼 (m + 1)) (π / √k) := fun t ↦
    mem_ball_zero_iff.2 (norm_polarSphereInv_lt h.pos (hn t))
  have hΨσ : ∀ t, c t ≠ sphereSouth m k →
      polarSphere k (sphereE0 (m + 1)) (sphereIota (m + 1)) (σ t) = c t := fun t ht ↦
    polarSphere_polarSphereInv h.pos (hn t) ht
  refine ⟨?_, ?_⟩
  · have hexp : ContMDiffAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ, 𝔼 (m + 1)) ∞
        (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p (L v)) (σ τ) :=
      h.model.smooth.contMDiffAt (isOpen_ball.mem_nhds (hball τ))
    exact hexp.comp τ hσ.contMDiffAt
  · set σ' : 𝔼 (m + 1) := deriv σ τ with hσ'def
    have hv0 : σ τ ≠ 0 := by
      intro h0
      apply hN
      rw [← hΨσ τ hS, h0, polarSphere_zero]
    have hΨ := polarSphere_hasFDerivAt k h.pos (sphereE0 (m + 1)) (sphereIota (m + 1)) hv0
    have hcomp := hΨ.comp_hasDerivAt τ hσd
    have hev : ∀ᶠ t in 𝓝 τ, c t ≠ sphereSouth m k :=
      (isOpen_ne_fun hc.continuous continuous_const).mem_nhds hS
    have heq : c =ᶠ[𝓝 τ] (polarSphere k (sphereE0 (m + 1)) (sphereIota (m + 1)) ∘ σ) := by
      filter_upwards [hev] with t ht
      exact (hΨσ t ht).symm
    have hcd : HasDerivAt c (polarSphereD k (sphereE0 (m + 1)) (sphereIota (m + 1)) (σ τ) σ') τ :=
      hcomp.congr_of_eventuallyEq heq
    have hLσ : HasDerivAt (fun t : ℝ ↦ L (σ t)) (L σ') τ :=
      (L : (𝔼 (m + 1)) →L[ℝ] (𝔼 (m + 1))).hasFDerivAt.comp_hasDerivAt τ hσd
    have hexp := hasMFDerivAt_expMap_comp (p := p) (c := fun t : ℝ ↦ L (σ t)) (c' := L σ')
      (u := L (σ τ)) (τ := τ) (mem_expDomain_of_completeSpace p _) rfl hLσ
    have hm : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼 (m + 1))
        (fun t : ℝ ↦ expMap (E := 𝔼 (m + 1)) p (L (σ t))) τ 1 =
        (dExp p (L (σ τ)) (L σ') : 𝔼 (m + 1)) := by
      rw [hexp.mfderiv]
      exact one_smul ℝ _
    have hmet := h.model.metric (σ τ) (hball τ) σ' σ'
    have hnorm := polarSphere_norm_sq_fderiv h.pos (norm_sphereE0 (m + 1))
      (inner_sphereE0_sphereIota (m + 1)) hv0 σ'
    have e1 : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1))
        (expMap (E := 𝔼 (m + 1)) p (L (σ τ)))) _ (dExp p (L (σ τ)) (L σ')) ^ 2 =
        modelPolarInner k (σ τ) σ' σ' := by
      rw [← hmet]
      exact (@real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, 𝔼 (m + 1))
        (expMap (E := 𝔼 (m + 1)) p (L (σ τ)))) _ _ _).symm
    show @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1))
        (expMap (E := 𝔼 (m + 1)) p (L (σ τ)))) _ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼 (m + 1))
          (fun t : ℝ ↦ expMap (E := 𝔼 (m + 1)) p (L (σ t))) τ 1) = ‖deriv c τ‖
    rw [hm, hcd.deriv]
    rw [← hnorm] at e1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e1

end Inv

end RicciGeometry
