module

public import IntermediateCurvature.Analysis.LaplacianComparisonRay
public import IntermediateCurvature.Analysis.LipCalculus

/-!
# Distributional Laplacian comparison for the distance function

On a complete connected Riemannian `n`-manifold (`n ≥ 1`) with `Ric ≥ -κ` (`κ ≥ 0`), Riemannian
volume `μ`, for Lipschitz, compactly supported `ψ ≥ 0`:

* **`integral_inner_rgrad_distFn_ge`** (support away from `q`):
  `-∫ ((n - 1)/d_q + √((n - 1) κ)) ψ ≤ ∫ ⟪∇d_q, ∇ψ⟫`, i.e. `Δ d_q ≤ (n - 1)/d_q + √((n - 1) κ)`
  weakly on `M \ {q}`;
* **`integral_inner_rgrad_distFn_sq_ge`** (no support condition):
  `-∫ (2n + 2 d_q √((n - 1) κ)) ψ ≤ ∫ ⟪∇(d_q²), ∇ψ⟫`.

Proof: polar coordinates at `q` (`integral_eball_eq_polar`), Rademacher on `M` and
`ae_ray_of_ae` for the a.e. derivative of `ψ` along rays (`hasDerivAt_comp_ray`), and on every ray
the one-sided integration by parts `neg_integral_le_integral_of_ray` with the mean-curvature bound
of `polarDensity_ray`. If the left integrand `⟪∇d_q, ∇ψ⟫` is not integrable, its (Bochner)
integral is `0` and the inequality is trivial.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

/-! ### Rays -/

omit [ConnectedSpace M] in
lemma lipschitzWith_ray {p : M} {θ : 𝔼 n} (hθ : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ θ = 1) :
    LipschitzWith 1 (fun t : ℝ ↦ expMap (E := 𝔼 n) p (t • θ)) := by
  refine LipschitzWith.of_edist_le fun a b ↦ ?_
  wlog hab : a ≤ b generalizing a b
  · rw [edist_comm, edist_comm a b]; exact this b a (le_of_not_ge hab)
  have h := edist_expMap_smul_le p θ hab
  rw [hθ, one_mul] at h
  rwa [edist_dist a b, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]

omit [ConnectedSpace M] in
lemma mem_segDom_of_mem_Ioo_truncCutTime {p : M} {L : (𝔼 n) ≃L[ℝ] (𝔼 n)} {θ : 𝔼 n} {R t : ℝ}
    (ht : t ∈ Ioo 0 (truncCutTime p (L θ) R)) : (t • L θ : 𝔼 n) ∈ segDom (𝔼 n) p :=
  segInt_subset_segDom ((smul_mem_segInt_iff ht.1).mpr
    ((lt_truncCutTime_iff (p := p) ht.1).mp ht.2).1)

omit [ConnectedSpace M] in
lemma distFn_ray {p : M} {θ : 𝔼 n} (hθ : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ θ = 1) {t : ℝ}
    (ht : 0 ≤ t) (hseg : (t • θ : 𝔼 n) ∈ segDom (𝔼 n) p) :
    distFn p (expMap (E := 𝔼 n) p (t • θ)) = t := by
  rw [distFn, edist_expMap_smul_eq_of_mem_segDom hθ hseg ⟨ht, le_rfl⟩, ENNReal.toReal_ofReal ht]

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [CompleteSpace M] [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
lemma exists_tsupport_subset_eball (q : M) {ψ : M → ℝ} (hψc : HasCompactSupport ψ) :
    ∃ R : ℝ, tsupport ψ ⊆ eball q (ENNReal.ofReal R) := by
  obtain ⟨B, hB⟩ := hψc.isCompact.bddAbove_image (continuous_distFn q).continuousOn
  refine ⟨B + 1, fun y hy ↦ ?_⟩
  have h1 : distFn q y ≤ B := hB ⟨y, hy, rfl⟩
  rw [mem_eball', ← ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace q y)]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [distFn_nonneg q y])).mpr
    (by simp only [distFn] at h1; linarith)

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **Reduction to rays**: a global inequality `-∫ G ≤ ∫ F` for integrands vanishing outside a ball
follows from the corresponding inequality on almost every ray of polar coordinates. -/
lemma neg_integral_le_integral_of_rays (hn : 0 < n) (hμ : IsRiemannianVolume n M μ) {q : M}
    {L : (𝔼 n) ≃L[ℝ] (𝔼 n)} (hL : IsOrthonormalCoord q L) {F G : M → ℝ} (R : ℝ)
    (hF : Integrable F μ) (hG : Integrable G μ)
    (hFs : ∀ y, y ∉ eball q (ENNReal.ofReal R) → F y = 0)
    (hGs : ∀ y, y ∉ eball q (ENNReal.ofReal R) → G y = 0)
    (hray : ∀ᵐ (θ : sphere (0 : 𝔼 n) 1) ∂(volume : Measure (𝔼 n)).toSphere,
      IntegrableOn (fun t : ℝ ↦ F (expMap (E := 𝔼 n) q (t • L θ)) * polarDensity q L θ t)
        (Ioo 0 (truncCutTime q (L θ) R)) →
      IntegrableOn (fun t : ℝ ↦ G (expMap (E := 𝔼 n) q (t • L θ)) * polarDensity q L θ t)
        (Ioo 0 (truncCutTime q (L θ) R)) →
      -∫ t in Ioo 0 (truncCutTime q (L θ) R),
          G (expMap (E := 𝔼 n) q (t • L θ)) * polarDensity q L θ t ≤
        ∫ t in Ioo 0 (truncCutTime q (L θ) R),
          F (expMap (E := 𝔼 n) q (t • L θ)) * polarDensity q L θ t) :
    -∫ y, G y ∂μ ≤ ∫ y, F y ∂μ := by
  obtain ⟨hF1, hF2, hF3⟩ := integral_eball_eq_polar hn hμ hL R hF.integrableOn
  obtain ⟨hG1, hG2, hG3⟩ := integral_eball_eq_polar hn hμ hL R hG.integrableOn
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hFs,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hGs, hF3, hG3, ← integral_neg]
  refine integral_mono_ae hG2.neg hF2 ?_
  filter_upwards [hF1, hG1, hray] with θ h1 h2 h3
  exact h3 h1 h2

/-! ### The distributional Laplacian comparison -/

/-- **Distributional Laplacian comparison for `d_q`**, test functions supported away from `q`
(all `n ≥ 1`): `Δ d_q ≤ (n - 1)/d_q + √((n - 1) κ)` weakly on `M \ {q}`. -/
theorem integral_inner_rgrad_distFn_ge (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hRic : RicciGE n M (-κ)) (q : M) {ψ : M → ℝ} {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hψc : HasCompactSupport ψ) (hψ0 : ∀ y, 0 ≤ ψ y)
    (hq : q ∉ tsupport ψ) :
    -∫ y, (((n : ℝ) - 1) / distFn q y + √(((n : ℝ) - 1) * κ)) * ψ y ∂μ ≤
      ∫ y, ⟪rgrad (E := 𝔼 n) (distFn q) y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ := by
  have hn0 : 0 < n := hn
  set c := √(((n : ℝ) - 1) * κ) with hc
  set G : M → ℝ := fun y ↦ (((n : ℝ) - 1) / distFn q y + c) * ψ y with hGdef
  set F : M → ℝ := fun y ↦ ⟪rgrad (E := 𝔼 n) (distFn q) y, rgrad (E := 𝔼 n) ψ y⟫ with hFdef
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hG0 : ∀ y, 0 ≤ G y := fun y ↦ mul_nonneg
    (add_nonneg (div_nonneg hn1 (distFn_nonneg q y)) (Real.sqrt_nonneg _)) (hψ0 y)
  by_cases hint : Integrable F μ
  swap
  · show -∫ y, G y ∂μ ≤ ∫ y, F y ∂μ
    rw [integral_undef hint]; linarith [integral_nonneg_of_ae (μ := μ) (Eventually.of_forall hG0)]
  obtain ⟨R, hR⟩ := exists_tsupport_subset_eball q hψc
  have hψq : ∀ y, y ∉ tsupport ψ → ψ y = 0 := fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  have hGc : Continuous G := continuous_iff_continuousAt.mpr fun y ↦ by
    by_cases hy : y ∈ tsupport ψ
    · have hdy : distFn q y ≠ 0 := by
        intro h0
        rcases ENNReal.toReal_eq_zero_iff _ |>.mp h0 with h | h
        · rw [edist_eq_zero] at h; exact hq (h ▸ hy)
        · exact edist_ne_top_of_connectedSpace q y h
      exact ((continuousAt_const.div (continuous_distFn q).continuousAt hdy).add
        continuousAt_const).mul hψ.continuous.continuousAt
    · have hev : G =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hy] with z hz
        simp [hGdef, hψq z hz]
      exact continuousAt_const.congr hev.symm
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hGint : Integrable G μ :=
    hGc.integrable_of_hasCompactSupport
      (hψc.mul_left (f := fun y ↦ ((n : ℝ) - 1) / distFn q y + c))
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := n) q
  have hdiff : ∀ᵐ y ∂μ, MDiffAt (distFn q) y ∧ MDiffAt ψ y :=
    (ae_mdifferentiableAt_of_lipschitzWith hμ (lipschitzWith_distFn q)).and
      (ae_mdifferentiableAt_of_lipschitzWith hμ hψ)
  refine neg_integral_le_integral_of_rays hn0 hμ hL R hint hGint (fun y hy ↦ ?_)
    (fun y hy ↦ ?_) ?_
  · simp [rgrad_eq_zero_of_notMem_tsupport (fun h ↦ hy (hR h))]
  · simp [hψq y (fun h ↦ hy (hR h))]
  filter_upwards [ae_ray_of_ae hn0 hμ hL hdiff R] with θ hθd hθF hθG
  have hθ : ‖(θ : 𝔼 n)‖ = 1 := by simp
  have hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ (L θ) = 1 := (hL.tnorm θ).trans hθ
  set T := truncCutTime q (L θ) R with hT
  set J := polarDensity q L θ with hJ
  rcases le_or_gt T 0 with hT0 | hT0
  · simp [Ioo_eq_empty (not_lt.mpr hT0)]
  obtain ⟨H, hHc, hH⟩ := polarDensity_ray hn0 hκ hRic hL hθ R
  set f : ℝ → ℝ := fun t ↦ ψ (expMap (E := 𝔼 n) q (t • L θ)) with hf
  have hflip : LipschitzWith (K * 1) f := hψ.comp (lipschitzWith_ray hu)
  have hJ0 : ∀ t ∈ Ioo 0 T, 0 ≤ J t := fun t ht ↦ polarDensity_nonneg' q L θ ht.1.le
  have hg : ∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt f (F (expMap (E := 𝔼 n) q (t • L θ))) t := by
    filter_upwards [hθd] with t ht htI
    obtain ⟨h1, h2⟩ := ht htI (polarDensity_pos hn0 hL hθ htI).ne'
    exact hasDerivAt_comp_ray hu htI.1 (mem_segDom_of_mem_Ioo_truncCutTime htI) h1 h2
  have hVi : IntegrableOn (fun t ↦ f t * ((((n : ℝ) - 1) / t + c) * J t)) (Ioo 0 T) := by
    refine hθG.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    have hd : distFn q (expMap (E := 𝔼 n) q (t • L θ)) = t :=
      distFn_ray hu ht.1.le (mem_segDom_of_mem_Ioo_truncCutTime ht)
    simp only [hf]
    erw [hd]
    ring
  have hJV : ∀ t ∈ Ioo 0 T, f t * (J t * H t) ≤ f t * ((((n : ℝ) - 1) / t + c) * J t) :=
    fun t ht ↦ mul_le_mul_of_nonneg_left (by
      have := mul_le_mul_of_nonneg_right (hH t ht).2 (hJ0 t ht); linarith) (hψ0 _)
  have hb0 : f 0 * J 0 = 0 := by
    have h0 : expMap (E := 𝔼 n) q ((0 : ℝ) • L θ) = q := expMap_zero_smul q _
    simp only [hf, h0, hψq q hq, zero_mul]
  have key := neg_integral_le_integral_of_ray (J' := fun t ↦ J t * H t)
    (V := fun t ↦ (((n : ℝ) - 1) / t + c) * J t)
    (g := fun t ↦ F (expMap (E := 𝔼 n) q (t • L θ))) hT0 hflip
    (fun t _ ↦ hψ0 _) (continuous_polarDensity_ray q L θ).continuousOn
    (fun t ht ↦ (hH t ht).1)
    ((continuous_polarDensity_ray q L θ).continuousOn.mul hHc) hJ0 hJV hb0 hg hθF hVi
  refine le_of_eq_of_le ?_ (key.trans_eq rfl)
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hd : distFn q (expMap (E := 𝔼 n) q (t • L θ)) = t :=
    distFn_ray hu ht.1.le (mem_segDom_of_mem_Ioo_truncCutTime ht)
  simp only [hf]
  erw [hd]
  ring

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] in
lemma rgrad_distFn_sq {q y : M} (hd : MDiffAt (distFn q) y) :
    rgrad (E := 𝔼 n) (fun z ↦ distFn q z ^ 2) y = (2 * distFn q y) • rgrad (E := 𝔼 n) (distFn q) y := by
  rw [rgrad_comp (h := fun x : ℝ ↦ x ^ 2) (differentiableAt_pow 2) hd]
  congr 1
  simp

/-- **Distributional Laplacian comparison for `d_q²`** (no support condition):
`Δ d_q² ≤ 2n + 2 d_q √((n - 1) κ)` weakly on `M`. -/
theorem integral_inner_rgrad_distFn_sq_ge (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hRic : RicciGE n M (-κ)) (q : M) {ψ : M → ℝ} {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hψc : HasCompactSupport ψ) (hψ0 : ∀ y, 0 ≤ ψ y) :
    -∫ y, (2 * n + 2 * distFn q y * √(((n : ℝ) - 1) * κ)) * ψ y ∂μ ≤
      ∫ y, ⟪rgrad (E := 𝔼 n) (fun z ↦ distFn q z ^ 2) y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ := by
  have hn0 : 0 < n := hn
  set c := √(((n : ℝ) - 1) * κ) with hc
  set G : M → ℝ := fun y ↦ (2 * n + 2 * distFn q y * c) * ψ y with hGdef
  set F : M → ℝ := fun y ↦
    ⟪rgrad (E := 𝔼 n) (fun z ↦ distFn q z ^ 2) y, rgrad (E := 𝔼 n) ψ y⟫ with hFdef
  set F₁ : M → ℝ := fun y ↦ ⟪rgrad (E := 𝔼 n) (distFn q) y, rgrad (E := 𝔼 n) ψ y⟫ with hF₁def
  have hG0 : ∀ y, 0 ≤ G y := fun y ↦ mul_nonneg (by
    have := distFn_nonneg q y; have := Real.sqrt_nonneg (((n : ℝ) - 1) * κ); positivity) (hψ0 y)
  by_cases hint : Integrable F μ
  swap
  · show -∫ y, G y ∂μ ≤ ∫ y, F y ∂μ
    rw [integral_undef hint]; linarith [integral_nonneg_of_ae (μ := μ) (Eventually.of_forall hG0)]
  obtain ⟨R, hR⟩ := exists_tsupport_subset_eball q hψc
  have hψq : ∀ y, y ∉ tsupport ψ → ψ y = 0 := fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  have hGc : Continuous G :=
    ((continuous_const.add ((continuous_const.mul (continuous_distFn q)).mul continuous_const)).mul
      hψ.continuous)
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hGint : Integrable G μ :=
    hGc.integrable_of_hasCompactSupport
      (hψc.mul_left (f := fun y ↦ 2 * (n : ℝ) + 2 * distFn q y * c))
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := n) q
  have hdiff : ∀ᵐ y ∂μ, MDiffAt (distFn q) y ∧ MDiffAt ψ y :=
    (ae_mdifferentiableAt_of_lipschitzWith hμ (lipschitzWith_distFn q)).and
      (ae_mdifferentiableAt_of_lipschitzWith hμ hψ)
  refine neg_integral_le_integral_of_rays hn0 hμ hL R hint hGint (fun y hy ↦ ?_)
    (fun y hy ↦ ?_) ?_
  · simp [rgrad_eq_zero_of_notMem_tsupport (fun h ↦ hy (hR h))]
  · simp [hψq y (fun h ↦ hy (hR h))]
  filter_upwards [ae_ray_of_ae hn0 hμ hL hdiff R] with θ hθd hθF hθG
  have hθ : ‖(θ : 𝔼 n)‖ = 1 := by simp
  have hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ (L θ) = 1 := (hL.tnorm θ).trans hθ
  set T := truncCutTime q (L θ) R with hT
  set J := polarDensity q L θ with hJ
  rcases le_or_gt T 0 with hT0 | hT0
  · simp [Ioo_eq_empty (not_lt.mpr hT0)]
  obtain ⟨H, hHc, hH⟩ := polarDensity_ray hn0 hκ hRic hL hθ R
  set f : ℝ → ℝ := fun t ↦ ψ (expMap (E := 𝔼 n) q (t • L θ)) with hf
  have hflip : LipschitzWith (K * 1) f := hψ.comp (lipschitzWith_ray hu)
  have hJ0 : ∀ t ∈ Ioo 0 T, 0 ≤ J t := fun t ht ↦ polarDensity_nonneg' q L θ ht.1.le
  have hJc := continuous_polarDensity_ray q L θ
  -- along the ray, `F(γ t) J = F₁(γ t) · (2 t J)` almost everywhere
  have hae : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      F (expMap (E := 𝔼 n) q (t • L θ)) * J t =
        F₁ (expMap (E := 𝔼 n) q (t • L θ)) * (2 * t * J t) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hθd] with t ht htI
    obtain ⟨h1, -⟩ := ht htI (polarDensity_pos hn0 hL hθ htI).ne'
    have hd : distFn q (expMap (E := 𝔼 n) q (t • L θ)) = t :=
      distFn_ray hu htI.1.le (mem_segDom_of_mem_Ioo_truncCutTime htI)
    have hr := rgrad_distFn_sq (n := n) h1
    simp only [hFdef, hF₁def]
    erw [hr, real_inner_smul_left, hd]
    rw [mul_comm _ (2 * t * J t), mul_right_comm (2 * t)]
    rfl
  have hg : ∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt f (F₁ (expMap (E := 𝔼 n) q (t • L θ))) t := by
    filter_upwards [hθd] with t ht htI
    obtain ⟨h1, h2⟩ := ht htI (polarDensity_pos hn0 hL hθ htI).ne'
    exact hasDerivAt_comp_ray hu htI.1 (mem_segDom_of_mem_Ioo_truncCutTime htI) h1 h2
  have hVi : IntegrableOn (fun t ↦ f t * ((2 * n + 2 * t * c) * J t)) (Ioo 0 T) := by
    refine hθG.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    have hd : distFn q (expMap (E := 𝔼 n) q (t • L θ)) = t :=
      distFn_ray hu ht.1.le (mem_segDom_of_mem_Ioo_truncCutTime ht)
    simp only [hf]
    erw [hd]
    ring
  have hJd : ∀ t ∈ Ioo 0 T, HasDerivAt (fun t ↦ 2 * t * J t)
      (2 * J t + 2 * t * (J t * H t)) t := fun t ht ↦ by
    have h : HasDerivAt (fun s ↦ (2 * s) * J s) ((2 * 1) * J t + (2 * t) * (J t * H t)) t :=
      ((hasDerivAt_id' t).const_mul 2).mul (hH t ht).1
    convert h using 1
    ring
  have hJV : ∀ t ∈ Ioo 0 T, f t * (2 * J t + 2 * t * (J t * H t)) ≤
      f t * ((2 * n + 2 * t * c) * J t) := fun t ht ↦ by
    have h1 := (hH t ht).2
    have h2 : t * H t ≤ ((n : ℝ) - 1) + t * c := by
      have := mul_le_mul_of_nonneg_left h1 ht.1.le
      rwa [mul_add, mul_div_cancel₀ _ ht.1.ne'] at this
    have h3 := mul_le_mul_of_nonneg_left h2 (hJ0 t ht)
    exact mul_le_mul_of_nonneg_left (by nlinarith) (hψ0 _)
  have hgi : IntegrableOn (fun t ↦ F₁ (expMap (E := 𝔼 n) q (t • L θ)) * (2 * t * J t))
      (Ioo 0 T) := hθF.congr_fun_ae hae
  have key := neg_integral_le_integral_of_ray (J := fun t ↦ 2 * t * J t)
    (J' := fun t ↦ 2 * J t + 2 * t * (J t * H t))
    (V := fun t ↦ (2 * n + 2 * t * c) * J t)
    (g := fun t ↦ F₁ (expMap (E := 𝔼 n) q (t • L θ))) hT0 hflip
    (fun t _ ↦ hψ0 _) ((continuous_const.mul continuous_id).mul hJc).continuousOn hJd
    ((continuous_const.mul hJc).continuousOn.add
      ((continuous_const.mul continuous_id).continuousOn.mul (hJc.continuousOn.mul hHc)))
    (fun t ht ↦ by have := hJ0 t ht; have := ht.1; positivity) hJV (by simp) hg hgi hVi
  refine le_of_eq_of_le ?_ (key.trans_eq ?_)
  · congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hd : distFn q (expMap (E := 𝔼 n) q (t • L θ)) = t :=
      distFn_ray hu ht.1.le (mem_segDom_of_mem_Ioo_truncCutTime ht)
    simp only [hf]
    erw [hd]
    ring
  · exact (setIntegral_congr_ae measurableSet_Ioo
      ((ae_restrict_iff' measurableSet_Ioo).mp hae)).symm

end IntermediateCurvature
