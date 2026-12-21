module

public import RicciGeometry.Comparison.RadialBarrierCurve
public import RicciGeometry.Comparison.HessianComparisonUpper

/-!
# The local-radius Hessian bound and barrier for `sect ≥ c`

The Riccati comparison with `k = c`
(`jacobi_riccati_le` is general in `k`).  Copies of `exists_localRadius_hessian_le` and
`exists_localRadius_barrier` with the model quotient `cs_c / sn_c (t₀)` in place of `1 / t₀`.

The curvature hypothesis `hcS` is the pointwise bound `⟨R(J, P)P, J⟩ ≥ c |J|² |P|²` for orthogonal
`J, P` on a set `S` containing the points of the ray (uniform in the ray: `SectCompact.lean`).

* `exists_localRadius_hessian_le_pos` -- `⟨∇²ρ z, z⟩ ≤ (cs_c/sn_c)(t₀) (|z|² − ⟨∇ρ, z⟩²)`;
* `exists_localRadius_barrier_pos` -- the one-variable package along `s ↦ exp_x(s w)`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal Real RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]

theorem exists_localRadius_hessian_le_pos [CompleteSpace M] {S : Set M} {c : ℝ}
    (hcS : ∀ y ∈ S, ∀ J P : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y, ⟪J, P⟫ = 0 →
      c * (⟪J, J⟫ * ⟪P, P⟫) ≤ ⟪curvVec y J P P, J⟫)
    {q : M} {θ : 𝔼 (m + 1)} (hθ : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) q) _ θ = 1) {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hseg : (t₀ • θ : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) q)
    (hinj : Injective (dExp q (t₀ • θ : 𝔼 (m + 1))))
    (hray : ∀ τ ∈ Ioc 0 t₀, expMap (E := 𝔼 (m + 1)) q (τ • θ : 𝔼 (m + 1)) ∈ S)
    (hT : c ≤ 0 ∨ t₀ < π / √c) :
    ∃ V : M → 𝔼 (m + 1), LocalExpInverse q θ t₀ V ∧
      (∀ᶠ y in 𝓝 (expMap (E := 𝔼 (m + 1)) q (t₀ • θ : 𝔼 (m + 1))),
        expMap (E := 𝔼 (m + 1)) q (V y) = y) ∧
      rgrad (E := 𝔼 (m + 1)) (localRadius q V)
          (expMap (E := 𝔼 (m + 1)) q (t₀ • θ : 𝔼 (m + 1))) =
        radialVel (E := 𝔼 (m + 1)) q θ t₀ ∧
      ∀ z : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) q (t₀ • θ : 𝔼 (m + 1))),
        ⟪rhess (𝔼 (m + 1)) (localRadius q V)
            (expMap (E := 𝔼 (m + 1)) q (t₀ • θ : 𝔼 (m + 1))) z, z⟫ ≤
          cs c t₀ / sn c t₀ * (‖z‖ ^ 2 - @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1))
              (expMap (E := 𝔼 (m + 1)) q (t₀ • θ : 𝔼 (m + 1)))) _
            (radialVel (E := 𝔼 (m + 1)) q θ t₀) z ^ 2) := by
  have hdim : Module.finrank ℝ (𝔼 (m + 1)) = m + 1 := finrank_euclideanSpace_fin
  obtain ⟨V, hVs, hVx, hVr, hVl⟩ := exists_expMap_localInverse hinj
  have hLI : LocalExpInverse q θ t₀ V := ⟨hθ, ht₀, hVs, hVx, hVl⟩
  obtain ⟨w, hw, hwθ⟩ := exists_orthonormal_frame q hθ
  have hdet₀ : 0 < (jacobiGram (E := 𝔼 (m + 1)) q θ w t₀).det :=
    det_jacobiGram_pos_of_injective hw ht₀.ne' hinj
  have hinj' : ∀ τ ∈ Ioc 0 t₀, Injective (dExp q (τ • θ : 𝔼 (m + 1))) := by
    intro τ hτ
    rcases hτ.2.lt_or_eq with h | h
    · exact injective_dExp_of_segDom hdim hθ hseg ⟨hτ.1, h⟩
    · rw [h]; exact hinj
  have hperp : ∀ τ ∈ Ioc 0 t₀, ∀ a : 𝔼 (m + 1),
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) q) _ θ a = 0 →
        @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1))
            (expMap (E := 𝔼 (m + 1)) q (τ • θ : 𝔼 (m + 1)))) _
          (radialVel (E := 𝔼 (m + 1)) q θ τ) (jacobiVec (E := 𝔼 (m + 1)) q θ a τ) = 0 := by
    intro τ hτ a ha
    obtain ⟨V', hV's, hV'x, -, hV'l⟩ := exists_expMap_localInverse (hinj' τ hτ)
    exact (⟨hθ, hτ.1, hV's, hV'x, hV'l⟩ : LocalExpInverse q θ τ V').inner_radialVel_jacobiVec ha
  obtain ⟨hgrad, hred⟩ := hessian_reduction_localRadius hLI hwθ hdet₀ hinj
  refine ⟨V, hLI, hVr, hgrad, fun z ↦ ?_⟩
  obtain ⟨b, hθb, hq, hn⟩ := hred z
  have hcurv : ∀ τ ∈ Ioc 0 t₀, ∀ a : 𝔼 (m + 1),
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) q) _ θ a = 0 →
      c * jacobiGramEntry (E := 𝔼 (m + 1)) q θ a a τ ≤
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) q (τ • θ : 𝔼 (m + 1)))) _
        (curvVec (expMap (E := 𝔼 (m + 1)) q (τ • θ : 𝔼 (m + 1)))
          (jacobiVec (E := 𝔼 (m + 1)) q θ a τ) (radialVel (E := 𝔼 (m + 1)) q θ τ)
          (radialVel (E := 𝔼 (m + 1)) q θ τ)) (jacobiVec (E := 𝔼 (m + 1)) q θ a τ) := by
    intro τ hτ a ha
    obtain ⟨V', hV's, hV'x, -, hV'l⟩ := exists_expMap_localInverse (hinj' τ hτ)
    have hLI' : LocalExpInverse q θ τ V' := ⟨hθ, hτ.1, hV's, hV'x, hV'l⟩
    have hPP := hLI'.inner_radialVel_self
    have h := hcS _ (hray τ hτ) (jacobiVec (E := 𝔼 (m + 1)) q θ a τ)
      (radialVel (E := 𝔼 (m + 1)) q θ τ) (by rw [real_inner_comm]; exact hperp τ hτ a ha)
    rw [hPP, mul_one] at h
    exact h
  have hR := jacobi_riccati_le (k := c) hθ ht₀ hT hinj' hcurv hθb
  rw [hq]
  refine hR.trans_eq ?_
  rw [← hn, hgrad]

theorem exists_localRadius_barrier_pos [CompleteSpace M] {S : Set M} {c : ℝ}
    (hcS : ∀ y ∈ S, ∀ J P : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y, ⟪J, P⟫ = 0 →
      c * (⟪J, J⟫ * ⟪P, P⟫) ≤ ⟪curvVec y J P P, J⟫)
    {q : M} {θ : 𝔼 (m + 1)} (hθ : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) q) _ θ = 1) {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hseg : (t₀ • θ : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) q)
    (hinj : Injective (dExp q (t₀ • θ : 𝔼 (m + 1))))
    (hray : ∀ τ ∈ Ioc 0 t₀, expMap (E := 𝔼 (m + 1)) q (τ • θ : 𝔼 (m + 1)) ∈ S)
    (hT : c ≤ 0 ∨ t₀ < π / √c) :
    ∃ V : M → 𝔼 (m + 1), LocalExpInverse q θ t₀ V ∧
      ∀ w : 𝔼 (m + 1), ∃ ε : ℝ, 0 < ε ∧
        ContDiffOn ℝ 2 (fun s : ℝ ↦ localRadius q V
          (expMap (E := 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) q (t₀ • θ : 𝔼 (m + 1))) (s • w : 𝔼 (m + 1))))
          (Ioo (-ε) ε) ∧
        localRadius q V (expMap (E := 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) q (t₀ • θ : 𝔼 (m + 1)))
          ((0 : ℝ) • w : 𝔼 (m + 1))) = t₀ ∧
        deriv (fun s : ℝ ↦ localRadius q V
          (expMap (E := 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) q (t₀ • θ : 𝔼 (m + 1))) (s • w : 𝔼 (m + 1)))) 0 =
          @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) q (t₀ • θ : 𝔼 (m + 1)))) _
            (radialVel (E := 𝔼 (m + 1)) q θ t₀) w ∧
        deriv (deriv (fun s : ℝ ↦ localRadius q V
          (expMap (E := 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) q (t₀ • θ : 𝔼 (m + 1))) (s • w : 𝔼 (m + 1))))) 0 ≤
          cs c t₀ / sn c t₀ * ((@norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) q (t₀ • θ : 𝔼 (m + 1)))) _ w) ^ 2 -
            (@inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) q (t₀ • θ : 𝔼 (m + 1)))) _
              (radialVel (E := 𝔼 (m + 1)) q θ t₀) w) ^ 2) ∧
        ∀ s ∈ Ioo (-ε) ε,
          edist q (expMap (E := 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) q (t₀ • θ : 𝔼 (m + 1)))
            (s • w : 𝔼 (m + 1))) ≤
          ENNReal.ofReal (localRadius q V
            (expMap (E := 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) q (t₀ • θ : 𝔼 (m + 1)))
              (s • w : 𝔼 (m + 1)))) := by
  obtain ⟨V, hLI, hVr, hgrad, hhess⟩ := exists_localRadius_hessian_le_pos hcS hθ ht₀ hseg hinj hray hT
  refine ⟨V, hLI, fun w ↦ ?_⟩
  set x := expMap (E := 𝔼 (m + 1)) q (t₀ • θ : 𝔼 (m + 1)) with hx
  set ρ : M → ℝ := localRadius q V with hρ
  set γ : ℝ → M := fun s ↦ expMap (E := 𝔼 (m + 1)) x (s • w : 𝔼 (m + 1)) with hγ
  set u : ℝ → ℝ := fun s ↦ ρ (γ s) with hu
  have hγ0 : γ 0 = x := expMap_zero_smul x w
  have hγs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼 (m + 1)) ∞ γ := by
    have h := contMDiffOn_expMap_smul_curve (E := 𝔼 (m + 1)) x w
    rw [geodesicDomain_eq_univ] at h
    exact contMDiffOn_univ.1 h
  have hγc : ContinuousAt γ 0 := hγs.continuous.continuousAt
  have hρ2 : ContMDiffAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) 2 ρ (γ 0) := by rw [hγ0]; exact hLI.contMDiffAt_two
  have hu2 : ContDiffAt ℝ 2 u 0 :=
    contMDiffAt_iff_contDiffAt.mp (hρ2.comp (0 : ℝ) (hγs.contMDiffAt.of_le (by simp)))
  have hev1 : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 u s := hu2.eventually (by simp)
  have hev2 : ∀ᶠ s in 𝓝 (0 : ℝ), expMap (E := 𝔼 (m + 1)) q (V (γ s)) = γ s :=
    hγc.eventually (by rw [hγ0]; exact hVr)
  have hev3 : ∀ᶠ s in 𝓝 (0 : ℝ), ContMDiffAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) 2 ρ (γ s) :=
    hγc.eventually (by
      rw [hγ0]
      exact (contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by simp)).mp hLI.contMDiffAt_two)
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.mp (hev1.and (hev2.and hev3))
  have hderiv : ∀ s : ℝ, ContMDiffAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) 2 ρ (γ s) →
      deriv u s = mvfderiv 𝓘(ℝ, 𝔼 (m + 1)) ρ (γ s) (dExp x (s • w : 𝔼 (m + 1)) w) := fun s hs ↦
    (hasDerivAt_comp_expMap_smul (p := x) (v := w) (t := s) (f := ρ)
      (hs.mdifferentiableAt (by simp))).deriv
  have hd0 : dExp x ((0 : ℝ) • w : 𝔼 (m + 1)) w = w := by
    rw [zero_smul]; exact congrArg (fun L : (𝔼 (m + 1)) →L[ℝ] (𝔼 (m + 1)) ↦ L w)
      (mfderiv_expMap_zero (E := 𝔼 (m + 1)) x)
  have hderiv0 : deriv u 0 = @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x) _
      (radialVel (E := 𝔼 (m + 1)) q θ t₀) w := by
    rw [hderiv 0 hρ2, hd0, mvfderiv_congr_point hγ0, ← hgrad]
    exact (inner_rgrad ρ x w).symm
  have hH := hasDerivAt_mvfderiv_expMap_smul_of_two (p := x) (θ := w) (t := 0)
    (w := ρ) hρ2
  have hdd : HasDerivAt (deriv u) (⟪rhess (𝔼 (m + 1)) ρ x w, w⟫) 0 := by
    have h2 : deriv u =ᶠ[𝓝 0] fun s : ℝ ↦
        mvfderiv 𝓘(ℝ, 𝔼 (m + 1)) ρ (γ s) (dExp x (s • w : 𝔼 (m + 1)) w) := by
      filter_upwards [hev3] with s hs using hderiv s hs
    have h3 := hH.congr_of_eventuallyEq h2
    rw [hd0, inner_rhess_congr_point (ρ := ρ) hγ0] at h3
    exact h3
  refine ⟨ε, hε, ?_, ?_, hderiv0, ?_, ?_⟩
  · intro s hs
    have : dist s 0 < ε := by rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨hs.1, hs.2⟩
    exact (hεP this).1.contDiffWithinAt
  · show ρ (γ 0) = t₀
    rw [hγ0, hρ, localRadius, hLI.apply_self, tnorm_unit_smul q hθ ht₀.le]
  · rw [hdd.deriv]
    exact hhess w
  · intro s hs
    have : dist s 0 < ε := by rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨hs.1, hs.2⟩
    have h2 := (hεP this).2.1
    have h1 := edist_expMap_le_ofReal q (V (γ s))
    rw [h2] at h1
    exact h1


end RicciGeometry
