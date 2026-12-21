module

public import RicciGeometry.Liouville.TangentFlow
public import RicciGeometry.Liouville.ChartMeasure
public import RicciGeometry.Liouville.EuclideanLiouville

/-!
# Small-time local invariance of `m` (Liouville's theorem on `TM`)

Part of the proof of Lemma 17.4. Near `z₀ ∈ TM \ 0`, in the
natural chart `tmChart z₀`:

* `sprayQ_tmChart`: `Q(tmChart ζ) = |ζ|²`;
* `tmChart_normalizedGeodesicFlow`: the normalized geodesic flow is conjugate to the flow `ψ` of
  the normalized spray (time rescaling of a chart solution of the geodesic equation,
  `geodesicFlow_of_chartSolution`);
* **`tangentLiouvilleLocal`**: `TangentLiouvilleLocal n M μ` for the Riemannian volume `μ`
  (change of variables, `lintegral_image_eq_lintegral_abs_det_fderiv_mul`, and the Euclidean
  Liouville theorem `euclidean_liouville` with density `det G` and the divergence identity
  `div_normSpray`).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Measure Bundle Manifold IntermediateCurvature Filter
open scoped ENNReal Manifold ContDiff Topology

namespace RicciGeometry

open scoped Liouville

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

local notation "TM" => TangentBundle 𝓘(ℝ, 𝔼 n) M

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- `Q(tmChart z₀ ζ) = |ζ|²`. -/
theorem sprayQ_tmChart {z₀ ζ : TM} (hζ : ζ ∈ (tmChart z₀).source) :
    sprayQ z₀.proj (tmChart z₀ ζ) = ‖ζ.2‖ ^ 2 := by
  have hs : ζ.proj ∈ (extChartAt 𝓘(ℝ, 𝔼 n) z₀.proj).source := mem_tmChart_source.1 hζ
  have hc : ζ.proj ∈ (chartAt (𝔼 n) z₀.proj).source := by
    rwa [← extChartAt_source (I := 𝓘(ℝ, 𝔼 n))]
  rw [tmChart_apply, sprayQ, chartMetric_apply, (extChartAt 𝓘(ℝ, 𝔼 n) z₀.proj).left_inv hs]
  dsimp only
  erw [chartFrame_tangentCoordChange hc]
  exact real_inner_self_eq_norm_sq _

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

/-- **Conjugacy**: `tmChart z₀ (Φ̃_h (tmChart z₀)⁻¹ p) = ψ(p, h)` for the flow `ψ` of the
normalized spray. -/
theorem tmChart_normalizedGeodesicFlow {z₀ : TM} {ε : ℝ}
    {ψ : (𝔼 n) × (𝔼 n) → ℝ → (𝔼 n) × (𝔼 n)} {p : (𝔼 n) × (𝔼 n)}
    (hψ : ψ p 0 = p ∧ ∀ h ∈ Ioo (-ε) ε, ψ p h ∈ sprayDomain z₀.proj ∧
      HasDerivAt (ψ p) (normSpray z₀.proj (ψ p h)) h ∧
        sprayQ z₀.proj (ψ p h) = sprayQ z₀.proj p)
    {h : ℝ} (hh : h ∈ Ioo (-ε) ε) :
    normalizedGeodesicFlow h ((tmChart z₀).symm p) ∈ (tmChart z₀).source ∧
      tmChart z₀ (normalizedGeodesicFlow h ((tmChart z₀).symm p)) = ψ p h := by
  set x₀ := z₀.proj with hx₀
  set Φ := tmChart z₀ with hΦ
  have hε : 0 < ε := by linarith [hh.1, hh.2]
  have hp0 : p ∈ sprayDomain x₀ := by
    have := ((hψ.2 0 ⟨by linarith, hε⟩).1); rwa [hψ.1] at this
  have hpt : p ∈ Φ.target := mem_tmChart_target.2 hp0.1
  set q := Φ.symm p with hq
  have hqs : q ∈ Φ.source := Φ.map_target hpt
  have hqp : Φ q = p := Φ.right_inv hpt
  set N := √(sprayQ x₀ p) with hN
  have hNpos : 0 < N := Real.sqrt_pos.2 hp0.2
  have hqN : ‖q.2‖ = N := by
    rw [hN, ← hqp, sprayQ_tmChart hqs, Real.sqrt_sq (norm_nonneg _)]
  have hqc : q.proj ∈ (chartAt (𝔼 n) x₀).source := by
    rw [← extChartAt_source (I := 𝓘(ℝ, 𝔼 n))]; exact mem_tmChart_source.1 hqs
  have happ := tmChart_apply z₀ q
  rw [hqp] at happ
  -- the rescaled chart solution
  set ε' := ε / N with hε'
  have hε'pos : 0 < ε' := div_pos hε hNpos
  have hmem : ∀ s ∈ Ioo (-ε') ε', s * N ∈ Ioo (-ε) ε := fun s hs ↦
    ⟨by have := (div_lt_iff₀ hNpos).1 (show -ε / N < s by rw [neg_div]; exact hs.1); linarith,
      (lt_div_iff₀ hNpos).1 hs.2⟩
  have hsol : ∀ s ∈ Ioo (-ε') ε', HasDerivAt (fun s ↦ ψ p (s * N))
      (chartSpray x₀ (ψ p (s * N))) s := by
    intro s hs
    obtain ⟨hdom, hd, hQ⟩ := hψ.2 _ (hmem s hs)
    have h1 := hd.scomp s ((hasDerivAt_id s).mul_const N)
    refine h1.congr_deriv ?_
    rw [normSpray, hQ, ← hN, smul_smul, one_mul, mul_inv_cancel₀ hNpos.ne', one_smul]
  have hyw : ∀ s ∈ Ioo (-ε') ε', (ψ p (s * N)).1 ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target ∧
      HasDerivAt (fun s ↦ (ψ p (s * N)).1) (ψ p (s * N)).2 s ∧
      HasDerivAt (fun s ↦ (ψ p (s * N)).2) (-christoffel x₀ (ψ p (s * N)).1 (ψ p (s * N)).2) s :=
    fun s hs ↦ ⟨(hψ.2 _ (hmem s hs)).1.1,
      by have := (hasFDerivAt_fst (𝕜 := ℝ) (p := ψ p (s * N))).comp_hasDerivAt s (hsol s hs)
         exact this,
      by have := (hasFDerivAt_snd (𝕜 := ℝ) (p := ψ p (s * N))).comp_hasDerivAt s (hsol s hs)
         exact this⟩
  have ht : h / N ∈ Ioo (-ε') ε' :=
    ⟨by show -(ε / N) < h / N; rw [← neg_div]; exact div_lt_div_of_pos_right hh.1 hNpos,
      div_lt_div_of_pos_right hh.2 hNpos⟩
  obtain ⟨-, hsrc, hY, hW⟩ := geodesicFlow_of_chartSolution (x₁ := x₀) hε'pos hyw (q := q) hqc
    (by simp only [zero_mul, hψ.1]; exact congrArg Prod.fst happ)
    (by simp only [zero_mul, hψ.1]; exact congrArg Prod.snd happ) ht
  have hflow : normalizedGeodesicFlow h q = geodesicFlow q (h / N) := by
    rw [normalizedGeodesicFlow, hqN]
  rw [div_mul_cancel₀ h hNpos.ne'] at hY hW
  rw [hflow]
  refine ⟨mem_tmChart_source.2 (by rw [extChartAt_source]; exact hsrc), ?_⟩
  rw [tmChart_apply]
  exact Prod.ext hY hW


variable [MeasurableSpace M] [BorelSpace M]

/-- **Liouville's theorem on `TM`, local form**: the measure `m` built from the Riemannian volume
is invariant under the normalized geodesic flow for small times near every point of `TM \ 0`. -/
theorem tangentLiouvilleLocal [SecondCountableTopology M] {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) : TangentLiouvilleLocal n M μ := by
  intro z₀ hz₀
  have hz₀s : z₀ ∈ (tmChart z₀).source := mem_tmChart_source.2 (mem_extChartAt_source z₀.proj)
  obtain ⟨p₀, hp₀def⟩ : ∃ p₀, p₀ = (tmChart z₀) z₀ := ⟨_, rfl⟩
  have hz₀pos : 0 < ‖z₀.2‖ := hz₀
  have hp₀ : p₀ ∈ sprayDomain z₀.proj := by
    rw [hp₀def]
    exact ⟨mem_tmChart_target.1 ((tmChart z₀).map_source hz₀s), by rw [sprayQ_tmChart hz₀s]; positivity⟩
  obtain ⟨ε, hε, r, hr, ψ, hψc, hψ⟩ := exists_normSpray_flow z₀.proj hp₀
  refine ⟨(tmChart z₀).source ∩ (tmChart z₀) ⁻¹' ball p₀ r, (tmChart z₀).continuousOn.isOpen_inter_preimage (tmChart z₀).open_source
    isOpen_ball, ⟨hz₀s, by rw [mem_preimage, ← hp₀def]; exact mem_ball_self hr⟩, ε, hε, fun h hh A hA hAm ↦ ?_⟩
  have hhI : h ∈ Ioo (-ε) ε := abs_lt.1 hh
  have h0I : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hAs : A ⊆ (tmChart z₀).source := fun ζ hζ ↦ (hA hζ).1
  set B := (tmChart z₀) '' A with hB
  have hBm : MeasurableSet B := measurableSet_tmChart_image z₀ hAm hAs
  have hBball : B ⊆ ball p₀ r := by rintro _ ⟨ζ, hζ, rfl⟩; exact (hA hζ).2
  have hconj : ∀ ζ ∈ A, normalizedGeodesicFlow h ζ ∈ (tmChart z₀).source ∧
      (tmChart z₀) (normalizedGeodesicFlow h ζ) = ψ ((tmChart z₀) ζ) h := by
    intro ζ hζ
    have := tmChart_normalizedGeodesicFlow (z₀ := z₀) (hψ ((tmChart z₀) ζ) (hA hζ).2) hhI
    rwa [(tmChart z₀).left_inv (hAs hζ)] at this
  have hA's : normalizedGeodesicFlow h '' A ⊆ (tmChart z₀).source := by
    rintro _ ⟨ζ, hζ, rfl⟩; exact (hconj ζ hζ).1
  have himg : (tmChart z₀) '' (normalizedGeodesicFlow h '' A) = (fun p ↦ ψ p h) '' B := by
    rw [image_image, hB, image_image]; exact image_congr fun ζ hζ ↦ (hconj ζ hζ).2
  have hinj : InjOn (fun p ↦ ψ p h) B := by
    rintro _ ⟨ζ, hζ, rfl⟩ _ ⟨ζ', hζ', rfl⟩ heq
    simp only at heq
    rw [← (hconj ζ hζ).2, ← (hconj ζ' hζ').2] at heq
    have h1 := (tmChart z₀).injOn (hconj ζ hζ).1 (hconj ζ' hζ').1 heq
    have h2 := congrArg (normalizedGeodesicFlow (-h)) h1
    rw [normalizedGeodesicFlow_add, normalizedGeodesicFlow_add, add_neg_cancel,
      normalizedGeodesicFlow_zero, normalizedGeodesicFlow_zero] at h2
    rw [h2]
  have hdiff : ∀ p ∈ ball p₀ r, ∀ s ∈ Ioo (-ε) ε, DifferentiableAt ℝ (fun p' ↦ ψ p' s) p := by
    intro p hp s hs
    have hd : DifferentiableAt ℝ (fun q : ((𝔼 n) × (𝔼 n)) × ℝ ↦ ψ q.1 q.2) (p, s) :=
      (hψc.contDiffAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds (mk_mem_prod hp hs))).differentiableAt
        (by norm_num)
    have hg : DifferentiableAt ℝ (fun p' : (𝔼 n) × (𝔼 n) ↦ (p', s)) p := by fun_prop
    exact hd.comp p hg
  haveI : (volume : Measure ((𝔼 n) × (𝔼 n))).IsAddHaarMeasure := by
    rw [volume_eq_prod]; infer_instance
  rw [tangentMeasure_eq_chart hμ z₀ (isLocalFlowOn_normalizedGeodesicFlow.measurableSet_image h hAm)
    hA's, tangentMeasure_eq_chart hμ z₀ hAm hAs, himg,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hBm
      (fun p hp ↦ (hdiff p (hBball hp) h hhI).hasFDerivAt.hasFDerivWithinAt) hinj]
  refine setLIntegral_congr_fun hBm fun p hp ↦ ?_
  have hpb := hBball hp
  have hL := euclidean_liouville (f := ψ) (F := normSpray z₀.proj)
    (DF := fun q ↦ fderiv ℝ (normSpray z₀.proj) q) (ρ := chartDensity z₀.proj)
    (Dρ := fun q ↦ fderiv ℝ (chartDensity z₀.proj) q) isOpen_ball hψc
    (fun p hp s hs ↦ ((hψ p hp).2 s hs).2.1)
    (fun p hp s hs ↦ ((contDiffAt_normSpray ((hψ p hp).2 s hs).1).differentiableAt
      (by simp)).hasFDerivAt)
    (fun p hp s hs ↦ ((contDiffAt_chartDensity ((hψ p hp).2 s hs).1.1).differentiableAt
      (by simp)).hasFDerivAt)
    (fun p hp s hs ↦ div_normSpray ((hψ p hp).2 s hs).1) hpb hhI h0I
  have hid : fderiv ℝ (fun p' ↦ ψ p' 0) p = ContinuousLinearMap.id ℝ _ := by
    have : (fun p' ↦ ψ p' 0) =ᶠ[𝓝 p] id := by
      filter_upwards [isOpen_ball.mem_nhds hpb] with p' hp'
      exact (hψ p' hp').1
    rw [this.fderiv_eq, fderiv_id]
  rw [hid, (hψ p hpb).1, ContinuousLinearMap.coe_id, LinearMap.det_id, mul_one] at hL
  have hρψ := chartDensity_pos (x₀ := z₀.proj) ((hψ p hpb).2 h hhI).1.1
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rw [← abs_of_pos hρψ, ← abs_mul, mul_comm, hL,
    abs_of_pos (chartDensity_pos (x₀ := z₀.proj) (mem_tmChart_target.1 (by
      obtain ⟨ζ, hζ, rfl⟩ := hp; exact (tmChart z₀).map_source (hAs hζ))))]

end RicciGeometry
