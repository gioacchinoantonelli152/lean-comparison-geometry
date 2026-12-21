module

public import IntermediateCurvature.Geometry.PolarIntegral
public import IntermediateCurvature.Geometry.RiccatiBound
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Laplacian comparison along rays

* `neg_integral_le_integral_of_ray` (real analysis): integration by parts on `(0, T)` for a
  Lipschitz `f ≥ 0` against a density `J ≥ 0` with `J' ≤ V` on `(0, T)`, dropping the
  (nonnegative) boundary term at `T` and the vanishing one at `0`:
  `-∫_0^T f V ≤ ∫_0^T f' J`. Only `C¹` regularity of `J` on the open interval is used, so `J` may
  degenerate at the cut time.
* `polarDensity_ray`: along every ray `t ↦ exp_p(t Lθ)`, before the truncated cut time, the polar
  density `J` satisfies `J' = J H` with `H` continuous and, under `Ric ≥ -κ`,
  `H(t) ≤ (n - 1)/t + √((n - 1) κ)` (mean-curvature comparison `jacobiMeanCurv_le`; `H = 0` if
  `n = 1`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### Integration by parts on a ray -/

/-- **One-sided integration by parts on a ray** `(t₀, T)`: for Lipschitz `f ≥ 0` with a.e.
derivative `g`, and `J ≥ 0`, `C¹` on the open interval with `f J' ≤ f V`, and `f(t₀) J(t₀) = 0`:
`-∫ f V ≤ ∫ g J`. -/
theorem neg_integral_le_integral_of_ray {f J J' V g : ℝ → ℝ} {t₀ T : ℝ} {K : ℝ≥0} (hT : t₀ < T)
    (hf : LipschitzWith K f) (hf0 : ∀ t ∈ Icc t₀ T, 0 ≤ f t)
    (hJc : ContinuousOn J (Icc t₀ T)) (hJ : ∀ t ∈ Ioo t₀ T, HasDerivAt J (J' t) t)
    (hJ'c : ContinuousOn J' (Ioo t₀ T)) (hJ0 : ∀ t ∈ Ioo t₀ T, 0 ≤ J t)
    (hJV : ∀ t ∈ Ioo t₀ T, f t * J' t ≤ f t * V t) (hb0 : f t₀ * J t₀ = 0)
    (hg : ∀ᵐ t, t ∈ Ioo t₀ T → HasDerivAt f (g t) t)
    (hgi : IntegrableOn (fun t ↦ g t * J t) (Ioo t₀ T))
    (hVi : IntegrableOn (fun t ↦ f t * V t) (Ioo t₀ T)) :
    -∫ t in Ioo t₀ T, f t * V t ≤ ∫ t in Ioo t₀ T, g t * J t := by
  set A : ℝ → ℝ := fun x ↦ ∫ t in t₀..x, g t * J t with hA
  set B : ℝ → ℝ := fun x ↦ ∫ t in t₀..x, f t * V t with hB
  have hIcc : uIcc t₀ T = Icc t₀ T := uIcc_of_le hT.le
  have hgi' : IntegrableOn (fun t ↦ g t * J t) (uIcc t₀ T) := by
    rw [hIcc]; exact (integrableOn_Icc_iff_integrableOn_Ioo (f := fun t ↦ g t * J t)).mpr hgi
  have hVi' : IntegrableOn (fun t ↦ f t * V t) (uIcc t₀ T) := by
    rw [hIcc]; exact (integrableOn_Icc_iff_integrableOn_Ioo (f := fun t ↦ f t * V t)).mpr hVi
  have hAc : ContinuousOn A (uIcc t₀ T) := intervalIntegral.continuousOn_primitive_interval hgi'
  have hBc : ContinuousOn B (uIcc t₀ T) := intervalIntegral.continuousOn_primitive_interval hVi'
  have hII : ∀ {F : ℝ → ℝ}, IntegrableOn F (uIcc t₀ T) → ∀ a b, a ∈ Icc t₀ T → b ∈ Icc t₀ T →
      IntervalIntegrable F volume a b := fun hF a b ha hb ↦ by
    refine (hF.mono_set ?_).intervalIntegrable
    rw [hIcc]; exact uIcc_subset_Icc ha hb
  have ht₀I : t₀ ∈ Icc t₀ T := ⟨le_rfl, hT.le⟩
  -- step 1: the inequality on `[ε, s]`
  have step : ∀ ε s, t₀ < ε → ε < s → s < T →
      0 ≤ (A s - A ε) + (B s - B ε) + f ε * J ε := by
    intro ε s hε hεs hsT
    have hsub : uIcc ε s ⊆ Ioo t₀ T := by
      rw [uIcc_of_le hεs.le]; exact Icc_subset_Ioo hε hsT
    have hsub' : Icc ε s ⊆ Ioo t₀ T := by rw [← uIcc_of_le hεs.le]; exact hsub
    have hεI : ε ∈ Icc t₀ T := ⟨hε.le, (hεs.trans hsT).le⟩
    have hsI : s ∈ Icc t₀ T := ⟨(hε.trans hεs).le, hsT.le⟩
    have hfac : AbsolutelyContinuousOnInterval f ε s :=
      (hf.lipschitzOnWith (s := uIcc ε s)).absolutelyContinuousOnInterval
    obtain ⟨C, hC⟩ := (isCompact_uIcc (a := ε) (b := s)).exists_bound_of_continuousOn
      (hJ'c.mono hsub)
    have hJlip : LipschitzOnWith C.toNNReal J (uIcc ε s) :=
      (convex_uIcc ε s).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (fun t ht ↦ (hJ t (hsub ht)).hasDerivWithinAt) fun t ht ↦ by
          rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
          exact (hC t ht).trans (le_max_left _ _)
    have hibp := hfac.integral_mul_deriv_eq_deriv_mul hJlip.absolutelyContinuousOnInterval
    have hderJ : ∫ t in ε..s, f t * deriv J t = ∫ t in ε..s, f t * J' t :=
      intervalIntegral.integral_congr fun t ht ↦ by rw [(hJ t (hsub ht)).deriv]
    have hderf : ∫ t in ε..s, deriv f t * J t = ∫ t in ε..s, g t * J t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hg] with t ht htI
      rw [(ht (hsub (uIoc_subset_uIcc htI))).deriv]
    have hle : ∫ t in ε..s, f t * J' t ≤ ∫ t in ε..s, f t * V t := by
      refine intervalIntegral.integral_mono_on hεs.le ?_ (hII hVi' ε s hεI hsI) fun t ht ↦ ?_
      · exact (hf.continuous.continuousOn.mul (hJ'c.mono hsub)).intervalIntegrable
      · exact hJV t (hsub' ht)
    have hfs : 0 ≤ f s * J s := mul_nonneg (hf0 s hsI) (hJ0 s ⟨hε.trans hεs, hsT⟩)
    have hAs : A s - A ε = ∫ t in ε..s, g t * J t :=
      intervalIntegral.integral_interval_sub_left (hII hgi' t₀ s ht₀I hsI) (hII hgi' t₀ ε ht₀I hεI)
    have hBs : B s - B ε = ∫ t in ε..s, f t * V t :=
      intervalIntegral.integral_interval_sub_left (hII hVi' t₀ s ht₀I hsI) (hII hVi' t₀ ε ht₀I hεI)
    rw [hderJ, hderf] at hibp
    rw [hAs, hBs]
    linarith
  have h0mem : t₀ ∈ uIcc t₀ T := by rw [hIcc]; exact ht₀I
  have hTmem : T ∈ uIcc t₀ T := by rw [hIcc]; exact ⟨hT.le, le_rfl⟩
  -- step 2: `ε → t₀⁺`
  have step2 : ∀ s ∈ Ioo t₀ T, 0 ≤ A s + B s := by
    intro s hs
    have hnh : uIcc t₀ T ∈ 𝓝[>] t₀ := by rw [hIcc]; exact Icc_mem_nhdsGT hT
    have hA0 := ((hAc t₀ h0mem).mono_of_mem_nhdsWithin hnh)
    have hB0 := ((hBc t₀ h0mem).mono_of_mem_nhdsWithin hnh)
    have hfJ : ContinuousWithinAt (fun t ↦ f t * J t) (Ioi t₀) t₀ :=
      (hf.continuous.continuousWithinAt.mul (hJc t₀ ht₀I)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGT hT)
    have hlim : Tendsto (fun ε ↦ (A s - A ε) + (B s - B ε) + f ε * J ε) (𝓝[>] t₀)
        (𝓝 ((A s - A t₀) + (B s - B t₀) + f t₀ * J t₀)) :=
      ((tendsto_const_nhds.sub hA0).add (tendsto_const_nhds.sub hB0)).add hfJ
    have hev : ∀ᶠ ε in 𝓝[>] t₀, 0 ≤ (A s - A ε) + (B s - B ε) + f ε * J ε := by
      filter_upwards [Ioo_mem_nhdsGT hs.1] with ε hε
      exact step ε s hε.1 hε.2 hs.2
    have := ge_of_tendsto hlim hev
    simpa [hA, hB, hb0] using this
  -- step 3: `s → T⁻`
  have hnh : uIcc t₀ T ∈ 𝓝[<] T := by rw [hIcc]; exact Icc_mem_nhdsLT hT
  have hlim : Tendsto (fun s ↦ A s + B s) (𝓝[<] T) (𝓝 (A T + B T)) :=
    ((hAc T hTmem).mono_of_mem_nhdsWithin hnh).add ((hBc T hTmem).mono_of_mem_nhdsWithin hnh)
  have hev : ∀ᶠ s in 𝓝[<] T, 0 ≤ A s + B s := by
    filter_upwards [Ioo_mem_nhdsLT hT] with s hs
    exact step2 s hs
  have hfin := ge_of_tendsto hlim hev
  have hAT : A T = ∫ t in Ioo t₀ T, g t * J t := by
    rw [hA]; simp only; rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
  have hBT : B T = ∫ t in Ioo t₀ T, f t * V t := by
    rw [hB]; simp only; rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
  linarith

/-! ### The polar density along a ray -/

section Ray

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

lemma continuous_polarDensity_ray (p : M) (L : (𝔼 n) ≃L[ℝ] (𝔼 n)) (θ : 𝔼 n) :
    Continuous (polarDensity p L θ) :=
  (continuous_id.pow _).mul ((continuous_orthoJac p L).comp (continuous_id.smul continuous_const))

/-- **The polar density along a ray**, before the truncated cut time: `J' = J H` with `H`
continuous and `H(t) ≤ (n - 1)/t + √((n - 1) κ)` under `Ric ≥ -κ`. -/
theorem polarDensity_ray (hn : 0 < n) {κ : ℝ} (hκ : 0 ≤ κ) (hRic : RicciGE n M (-κ)) {p : M}
    {L : (𝔼 n) ≃L[ℝ] (𝔼 n)} (hL : IsOrthonormalCoord p L) {θ : 𝔼 n} (hθ : ‖θ‖ = 1) (R : ℝ) :
    ∃ H : ℝ → ℝ, ContinuousOn H (Ioo 0 (truncCutTime p (L θ) R)) ∧
      ∀ t ∈ Ioo 0 (truncCutTime p (L θ) R),
        HasDerivAt (polarDensity p L θ) (polarDensity p L θ t * H t) t ∧
        H t ≤ ((n : ℝ) - 1) / t + √(((n : ℝ) - 1) * κ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set c := truncCutTime p (L θ) R with hc
  have hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (L θ) = 1 := (hL.tnorm θ).trans hθ
  have hu' : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (L θ) (L θ) = 1 := by
    rw [hL θ θ, real_inner_self_eq_norm_sq, hθ, one_pow]
  obtain ⟨w, hw, hwθ⟩ := exists_orthonormal_frame p hu
  have hdim : Module.finrank ℝ (𝔼 (m + 1)) = m + 1 := finrank_euclideanSpace_fin
  have hdomU : ∀ t, t ∈ geodesicDomain p (L θ) := fun t ↦ by
    rw [geodesicDomain_eq_univ]; trivial
  have hdet : ∀ t ∈ Ioo 0 c, 0 < (jacobiGram (E := 𝔼 (m + 1)) p (L θ) w t).det := by
    intro t ht
    have h1 := ((lt_truncCutTime_iff (p := p) (θ := L θ) (R := R) ht.1).mp ht.2).1
    obtain ⟨s, hs, hsv⟩ := (smul_mem_segInt_iff (E := 𝔼 (m + 1)) (p := p) ht.1).mpr h1
    rw [smul_smul] at hsv
    exact det_jacobiGram_pos hdim hu hw hwθ hsv ⟨ht.1, lt_mul_left ht.1 hs⟩
  have hRic' : ∀ t ∈ Ioo 0 c, -κ ≤
      (curvTensor (expMap (E := 𝔼 (m + 1)) p (t • L θ : 𝔼 (m + 1)))).ricci
        (radialVel (E := 𝔼 (m + 1)) p (L θ) t) (radialVel (E := 𝔼 (m + 1)) p (L θ) t) := by
    intro t ht
    set x := expMap (E := 𝔼 (m + 1)) p (t • L θ : 𝔼 (m + 1)) with hx
    obtain ⟨e⟩ := exists_orthonormalBasis_tangent (m := m) x
    have h1 := hRic x e (radialVel (E := 𝔼 (m + 1)) p (L θ) t)
    have h2 : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x) _ (radialVel (E := 𝔼 (m + 1)) p (L θ) t) =
        1 := (norm_dExp_smul_self (hdomU t)).trans hu
    rw [h2, one_pow, mul_one, sum_inner_riemannCurvature_eq_ricci] at h1
    exact h1
  have hpe : ∀ s, 0 < s → polarDensity p L θ s = jacobiDensity (E := 𝔼 (m + 1)) p (L θ) w s :=
    fun s hs ↦ polarDensity_eq_jacobiDensity hL rfl hθ hw hwθ hs
  refine ⟨jacobiMeanCurv (E := 𝔼 (m + 1)) p (L θ) w, fun t ht ↦ ?_, fun t ht ↦ ⟨?_, ?_⟩⟩
  · exact (hasDerivAt_jacobiMeanCurv (hdomU t) (hdet t ht).ne').continuousAt.continuousWithinAt
  · have h1 := hasDerivAt_jacobiDensity (w := w) (hdomU t) (hdet t ht)
    rw [hpe t ht.1]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht.1] with s hs
    exact hpe s hs
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [jacobiMeanCurv, Matrix.trace]
    · have h := jacobiMeanCurv_le hm hdim hu' hw hwθ hκ ht.1 ht.2 (fun s _ ↦ hdomU s) hdet hRic'
      have hcast : ((m + 1 : ℕ) : ℝ) - 1 = m := by push_cast; ring
      rw [hcast]
      exact h

end Ray

end IntermediateCurvature
