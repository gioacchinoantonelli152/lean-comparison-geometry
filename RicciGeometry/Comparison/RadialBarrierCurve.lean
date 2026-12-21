module

public import RicciGeometry.Comparison.RadialBarrier
public import IntermediateCurvature.Analysis.HessGeodesic

/-!
# The local-radius barrier along a geodesic

Lecture notes, Lecture 13.

* `hasDerivAt_mvfderiv_expMap_smul_of_two` — a `C²` copy of `hasDerivAt_mvfderiv_expMap_smul`
  (Intermediate Curvature): along `γ(s) = exp_p(s θ)`, `(w ∘ γ)″(t) = ⟨∇²w(γ′(t)), γ′(t)⟩` when `w`
  is only `C²` at `γ(t)` (the local inverse of `exp` is `C^∞` at one point, which does not spread
  to a neighbourhood at order `∞`, but `C²` does);
* **`exists_localRadius_barrier`** — for `sect ≥ 0` and the data of `exists_localRadius_hessian_le`,
  the one-variable package along `s ↦ exp_x(s w)`: `u(s) = ρ(exp_x(s w))` is `C²` near `0`,
  `u 0 = t₀`, `u′(0) = ⟨γ′(t₀), w⟩`, `u″(0) ≤ (|w|² − ⟨γ′(t₀), w⟩²)/t₀`, and
  `d(q, exp_x(s w)) ≤ u(s)`.
-/

public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal Real RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

section C2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]

set_option backward.isDefEq.respectTransparency false in
/-- **Second derivative along a radial geodesic, `C²` version**: for `γ(s) = exp_p(s θ)` and `w`
of class `C²` at `γ t`, the derivative of `s ↦ dw(γ′(s))` at `t` is `⟨∇²w(γ′(t)), γ′(t)⟩`. -/
theorem hasDerivAt_mvfderiv_expMap_smul_of_two {w : M → ℝ} {p : M} {θ : E} {t : ℝ}
    (hw : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 w (expMap (E := E) p (t • θ : E))) :
    HasDerivAt (fun s : ℝ ↦
        mvfderiv 𝓘(ℝ, E) w (expMap (E := E) p (s • θ : E)) (dExp p (s • θ) θ))
      ⟪rhess E w (expMap (E := E) p (t • θ : E)) (dExp p (t • θ) θ), dExp p (t • θ) θ⟫ t := by
  set γ : ℝ → M := fun s ↦ expMap (E := E) p (s • θ : E) with hγ
  set x₀ := γ t with hx₀
  have hγc : Continuous γ := by
    have h := contMDiffOn_expMap_smul_curve (E := E) p θ
    rw [geodesicDomain_eq_univ] at h
    exact (contMDiffOn_univ.1 h).continuous
  have hgeoOn : IsGeodesicOn E γ univ := by
    have h := isGeodesicOn_geodesic (E := E) p θ
    rw [geodesicDomain_eq_univ] at h
    have e : γ = geodesic p θ := funext fun s ↦ expMap_smul (mem_geodesicDomain_of_complete p θ s)
    rwa [e]
  have hg : IsChartGeodesicAt E x₀ γ t := hgeoOn t trivial x₀ (mem_chart_source E x₀)
  set c := chartCurve E x₀ γ with hc
  set F := chartFun (E := E) w x₀ with hF
  have hwx₀ : CMDiffAt 2 w x₀ := hw
  have hF2 : ContDiffAt ℝ 2 F (c t) := contDiffAt_chartFun hwx₀
  have hFev : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 F (c s) :=
    hg.hasDerivAt.continuousAt.tendsto.eventually (hF2.eventually (by simp))
  have hev : ∀ᶠ s in 𝓝 t, HasDerivAt (fun s ↦ w (γ s)) (fderiv ℝ F (c s) (deriv c s)) s := by
    filter_upwards [hg.1, hFev, hg.eventually_eq_symm.eventually_nhds] with s hs1 hs2 hs3
    have h := (hs2.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s hs1.2
    refine h.congr_of_eventuallyEq (hs3.mono fun r hr ↦ ?_)
    show w (γ r) = w ((extChartAt 𝓘(ℝ, E) x₀).symm (c r))
    rw [← hr]
  have hwev : ∀ᶠ s in 𝓝 t, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 w (γ s) :=
    hγc.continuousAt.eventually
      ((contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by simp)).mp hw)
  have hev2 : ∀ᶠ s in 𝓝 t, mvfderiv 𝓘(ℝ, E) w (γ s) (dExp p (s • θ) θ) =
      fderiv ℝ F (c s) (deriv c s) := by
    filter_upwards [hev, hwev] with s hs hsU
    have h1 := hasDerivAt_comp_expMap_smul (p := p) (v := θ) (t := s)
      (hsU.mdifferentiableAt (by simp))
    exact h1.unique hs
  have hA : HasDerivAt (fun s ↦ fderiv ℝ F (c s)) (fderiv ℝ (fderiv ℝ F) (c t) (deriv c t)) t :=
    ((hF2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      t hg.hasDerivAt
  have hD := (hA.clm_apply hg.2).congr_of_eventuallyEq hev2
  convert hD using 1
  have hv : deriv c t = dExp p (t • θ) θ :=
    (hasDerivAt_chartCurve_of_hasMFDerivAt (E := E)
      (hasMFDerivAt_expMap_smul (mem_geodesicDomain_of_complete p θ t))).deriv
  rw [inner_rhess_self_eq_chart hwx₀, chartHess, hv, map_neg,
    ← christoffelBilin_self hg.chartCurve_mem_target]
  rfl

end C2

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] in
/-- Transport of the Hessian quadratic form along an equality of base points. -/
lemma inner_rhess_congr_point {ρ : M → ℝ} {y x : M} (h : y = x) (v : 𝔼 (m + 1)) :
    @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y) _ (rhess (𝔼 (m + 1)) ρ y v) v =
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x) _ (rhess (𝔼 (m + 1)) ρ x v) v := by
  subst h; rfl

omit [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)] [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] in
/-- Transport of the differential along an equality of base points. -/
lemma mvfderiv_congr_point {ρ : M → ℝ} {y x : M} (h : y = x) (v : 𝔼 (m + 1)) :
    mvfderiv 𝓘(ℝ, 𝔼 (m + 1)) ρ y v = mvfderiv 𝓘(ℝ, 𝔼 (m + 1)) ρ x v := by
  subst h; rfl

/-- **The local-radius barrier along a geodesic** (one-variable package for Lemma 13.4 and
Remark 13.5). Assume `sect ≥ 0`, `θ` unit, `t₀ > 0`, `t₀ θ ∈ seg(q)` and `D exp_q(t₀ θ)` injective,
and put `x = exp_q(t₀ θ)`. There is a local inverse `V` of `exp_q` near `x` such that for every
`w ∈ T_xM` there is `ε > 0` for which `u(s) = ‖V(exp_x(s w))‖_q` is `C²` on `(−ε, ε)`,
`u(0) = t₀`, `u′(0) = ⟨γ′(t₀), w⟩`, `u″(0) ≤ (|w|² − ⟨γ′(t₀), w⟩²)/t₀`, and
`d(q, exp_x(s w)) ≤ u(s)` for `|s| < ε`. -/
theorem exists_localRadius_barrier [CompleteSpace M]
    (hK : ∀ (y : M) (v w : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y), 0 ≤ sect y v w)
    {q : M} {θ : 𝔼 (m + 1)} (hθ : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) q) _ θ = 1) {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hseg : (t₀ • θ : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) q)
    (hinj : Injective (dExp q (t₀ • θ : 𝔼 (m + 1)))) :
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
          ((@norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) q (t₀ • θ : 𝔼 (m + 1)))) _ w) ^ 2 -
            (@inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) q (t₀ • θ : 𝔼 (m + 1)))) _
              (radialVel (E := 𝔼 (m + 1)) q θ t₀) w) ^ 2) / t₀ ∧
        ∀ s ∈ Ioo (-ε) ε,
          edist q (expMap (E := 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) q (t₀ • θ : 𝔼 (m + 1)))
            (s • w : 𝔼 (m + 1))) ≤
          ENNReal.ofReal (localRadius q V
            (expMap (E := 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) q (t₀ • θ : 𝔼 (m + 1)))
              (s • w : 𝔼 (m + 1)))) := by
  obtain ⟨V, hLI, hVr, hgrad, hhess⟩ := exists_localRadius_hessian_le hK hθ ht₀ hseg hinj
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
