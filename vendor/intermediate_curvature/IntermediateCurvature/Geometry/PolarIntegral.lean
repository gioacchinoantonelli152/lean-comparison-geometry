module

public import IntermediateCurvature.Geometry.BishopGromov

/-!
# Polar coordinates for integrals

Setting of `PolarVolume`: `M` complete, connected, modelled on `𝔼 n` (`n > 0`), `μ` the
Riemannian volume, `L` orthonormal coordinates on `T_pM`, `σ = volume.toSphere` on `S^{n-1}`.

* `polarMap p L (θ, t) = exp_p(t Lθ)` and `polarWeight p L R (θ, t) = 1_{(0, min(c(Lθ), R))}(t) J`,
  `J = polarDensity p L θ t`;
* **`restrict_eball_eq_map_polar`**: `μ|_{B(p,R)} = (σ ⊗ dt) · polarWeight` pushed forward by
  `polarMap` (from `measure_inter_eball_eq_polar`);
* `lintegral_eball_eq_polar`, **`integral_eball_eq_polar`** (with the a.e.-ray integrability and the
  integrability of the ray integrals): the polar formula for functions;
* **`ae_ray_of_ae`**: `μ`-null sets are null along almost every ray;
* `polarDensity_pos`: the polar density is positive before the (truncated) cut time.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

/-- The polar parametrisation `(θ, t) ↦ exp_p(t Lθ)`. -/
def polarMap (p : M) (L : (𝔼 n) ≃L[ℝ] (𝔼 n)) (z : sphere (0 : 𝔼 n) 1 × ℝ) : M :=
  expMap (E := 𝔼 n) p (z.2 • L z.1)

/-- The polar weight `1_{(0, min(c(Lθ), R))}(t) · J(θ, t)`. -/
def polarWeight (p : M) (L : (𝔼 n) ≃L[ℝ] (𝔼 n)) (R : ℝ) (z : sphere (0 : 𝔼 n) 1 × ℝ) : ℝ≥0∞ :=
  (Ioo 0 (truncCutTime p (L z.1) R)).indicator
    (fun t ↦ ENNReal.ofReal (polarDensity p L z.1 t)) z.2

variable {p : M} {L : (𝔼 n) ≃L[ℝ] (𝔼 n)}

lemma continuous_polarArg :
    Continuous fun z : sphere (0 : 𝔼 n) 1 × ℝ ↦ (z.2 • L z.1 : 𝔼 n) :=
  continuous_snd.smul (L.continuous.comp (continuous_subtype_val.comp continuous_fst))

lemma continuous_polarMap : Continuous (polarMap p L) :=
  (continuous_expMap_fiber p).comp continuous_polarArg

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] in
lemma polarDensity_nonneg' (p : M) (L : (𝔼 n) ≃L[ℝ] (𝔼 n)) (θ : 𝔼 n) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ polarDensity p L θ t :=
  mul_nonneg (pow_nonneg ht _) (orthoJac_nonneg p L _)

lemma continuous_polarDensity' :
    Continuous fun z : sphere (0 : 𝔼 n) 1 × ℝ ↦ polarDensity p L z.1 z.2 :=
  (continuous_snd.pow _).mul ((continuous_orthoJac p L).comp continuous_polarArg)

lemma measurableSet_polarDomain (R : ℝ) :
    MeasurableSet {z : sphere (0 : 𝔼 n) 1 × ℝ | z.2 ∈ Ioo 0 (truncCutTime p (L z.1) R)} := by
  have h : {z : sphere (0 : 𝔼 n) 1 × ℝ | z.2 ∈ Ioo 0 (truncCutTime p (L z.1) R)} =
      {z | 0 < z.2} ∩ ({z | z.2 < R} ∩
        (fun z : sphere (0 : 𝔼 n) 1 × ℝ ↦ (z.2 • L z.1 : 𝔼 n)) ⁻¹' segInt (𝔼 n) p) := by
    ext z
    simp only [mem_ofPred_eq, mem_Ioo, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨h0, h1⟩
      obtain ⟨hc, hR⟩ := (lt_truncCutTime_iff (p := p) h0).mp h1
      exact ⟨h0, hR, (smul_mem_segInt_iff (E := 𝔼 n) h0).mpr hc⟩
    · rintro ⟨h0, hR, hs⟩
      exact ⟨h0, (lt_truncCutTime_iff (p := p) h0).mpr
        ⟨(smul_mem_segInt_iff (E := 𝔼 n) h0).mp hs, hR⟩⟩
  rw [h]
  exact (measurableSet_lt measurable_const measurable_snd).inter
    ((measurableSet_lt measurable_snd measurable_const).inter
      (continuous_polarArg.measurable (measurableSet_segInt p)))

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] in
lemma polarWeight_eq (R : ℝ) :
    polarWeight p L R = {z : sphere (0 : 𝔼 n) 1 × ℝ | z.2 ∈ Ioo 0 (truncCutTime p (L z.1) R)}.indicator
      (fun z ↦ ENNReal.ofReal (polarDensity p L z.1 z.2)) := by
  funext z
  simp only [polarWeight, indicator, mem_ofPred_eq]

lemma measurable_polarWeight (R : ℝ) : Measurable (polarWeight p L R) := by
  rw [polarWeight_eq]
  exact continuous_polarDensity'.measurable.ennreal_ofReal.indicator (measurableSet_polarDomain R)

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] in
lemma polarWeight_lt_top (R : ℝ) (z : sphere (0 : 𝔼 n) 1 × ℝ) :
    polarWeight p L R z < (⊤ : ℝ≥0∞) := by
  simp only [polarWeight, indicator]
  split_ifs <;> simp

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] in
lemma polarWeight_toReal_smul (R : ℝ) (F : M → ℝ) (θ : sphere (0 : 𝔼 n) 1) (t : ℝ) :
    (polarWeight p L R (θ, t)).toReal • F (polarMap p L (θ, t)) =
      (Ioo 0 (truncCutTime p (L θ) R)).indicator
        (fun t ↦ F (expMap (E := 𝔼 n) p (t • L θ)) * polarDensity p L θ t) t := by
  by_cases h : t ∈ Ioo 0 (truncCutTime p (L θ) R)
  · simp only [polarWeight, indicator_of_mem h, polarMap, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (polarDensity_nonneg' p L _ h.1.le), mul_comm]
  · simp [polarWeight, indicator_of_notMem h]

variable [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M] {μ : Measure M}

/-- **The volume of a ball in polar coordinates, as a measure identity.** -/
theorem restrict_eball_eq_map_polar (hn : 0 < n) (hμ : IsRiemannianVolume n M μ)
    (hL : IsOrthonormalCoord p L) (R : ℝ) :
    μ.restrict (eball p (ENNReal.ofReal R)) =
      ((((volume : Measure (𝔼 n)).toSphere).prod (volume : Measure ℝ)).withDensity
        (polarWeight p L R)).map (polarMap p L) := by
  have hΦ : Measurable (polarMap p L) := continuous_polarMap.measurable
  ext A hA
  rw [Measure.restrict_apply hA, Measure.map_apply hΦ hA, withDensity_apply _ (hΦ hA),
    ← lintegral_indicator (hΦ hA),
    lintegral_prod _ ((measurable_polarWeight R).indicator (hΦ hA)).aemeasurable,
    measure_inter_eball_eq_polar hn hμ hL hA R]
  refine lintegral_congr fun θ ↦ ?_
  rw [← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun t ↦ ?_
  by_cases h1 : t ∈ Ioo 0 (truncCutTime p (L θ) R) <;>
    by_cases h2 : expMap (E := 𝔼 n) p (t • L θ) ∈ A <;>
    simp [indicator, polarWeight, polarMap, h1, h2]

/-- **Polar formula for nonnegative functions.** -/
theorem lintegral_eball_eq_polar (hn : 0 < n) (hμ : IsRiemannianVolume n M μ)
    (hL : IsOrthonormalCoord p L) {F : M → ℝ≥0∞} (hF : Measurable F) (R : ℝ) :
    ∫⁻ y in eball p (ENNReal.ofReal R), F y ∂μ =
      ∫⁻ θ : sphere (0 : 𝔼 n) 1, (∫⁻ t in Ioo 0 (truncCutTime p (L θ) R),
        F (expMap (E := 𝔼 n) p (t • L θ)) * ENNReal.ofReal (polarDensity p L θ t))
          ∂(volume : Measure (𝔼 n)).toSphere := by
  have hΦ : Measurable (polarMap p L) := continuous_polarMap.measurable
  rw [restrict_eball_eq_map_polar hn hμ hL R, lintegral_map hF hΦ,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_polarWeight R)
      (g := fun z ↦ F (polarMap p L z)) (hF.comp hΦ),
    lintegral_prod (polarWeight p L R * fun z ↦ F (polarMap p L z))
      ((measurable_polarWeight R).mul (hF.comp hΦ)).aemeasurable]
  refine lintegral_congr fun θ ↦ ?_
  rw [← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun t ↦ ?_
  by_cases h1 : t ∈ Ioo 0 (truncCutTime p (L θ) R) <;>
    simp [polarWeight, polarMap, h1, mul_comm]

/-- **Polar formula for integrable functions**, together with the integrability of the integrand
along almost every ray and of the ray integrals. -/
theorem integral_eball_eq_polar (hn : 0 < n) (hμ : IsRiemannianVolume n M μ)
    (hL : IsOrthonormalCoord p L) {F : M → ℝ} (R : ℝ)
    (hF : IntegrableOn F (eball p (ENNReal.ofReal R)) μ) :
    (∀ᵐ (θ : sphere (0 : 𝔼 n) 1) ∂(volume : Measure (𝔼 n)).toSphere,
      IntegrableOn (fun t : ℝ ↦ F (expMap (E := 𝔼 n) p (t • L θ)) * polarDensity p L θ t)
        (Ioo 0 (truncCutTime p (L θ) R))) ∧
    Integrable (fun θ : sphere (0 : 𝔼 n) 1 ↦ ∫ t in Ioo 0 (truncCutTime p (L θ) R),
        F (expMap (E := 𝔼 n) p (t • L θ)) * polarDensity p L θ t)
      (volume : Measure (𝔼 n)).toSphere ∧
    ∫ y in eball p (ENNReal.ofReal R), F y ∂μ =
      ∫ θ : sphere (0 : 𝔼 n) 1, (∫ t in Ioo 0 (truncCutTime p (L θ) R),
        F (expMap (E := 𝔼 n) p (t • L θ)) * polarDensity p L θ t)
          ∂(volume : Measure (𝔼 n)).toSphere := by
  have hΦ : Measurable (polarMap p L) := continuous_polarMap.measurable
  set ν := (((volume : Measure (𝔼 n)).toSphere).prod (volume : Measure ℝ)).withDensity
    (polarWeight p L R) with hν
  have hmap := restrict_eball_eq_map_polar hn hμ hL R
  have hF' : Integrable F (ν.map (polarMap p L)) := by rw [← hmap]; exact hF
  have hFΦ : Integrable (F ∘ polarMap p L) ν :=
    (integrable_map_measure hF'.aestronglyMeasurable hΦ.aemeasurable).mp hF'
  have hlt : ∀ᵐ z ∂(((volume : Measure (𝔼 n)).toSphere).prod (volume : Measure ℝ)),
      polarWeight p L R z < (⊤ : ℝ≥0∞) := Eventually.of_forall (polarWeight_lt_top R)
  have hH : Integrable (fun z ↦ (polarWeight p L R z).toReal • F (polarMap p L z))
      (((volume : Measure (𝔼 n)).toSphere).prod (volume : Measure ℝ)) :=
    (integrable_withDensity_iff_integrable_smul' (measurable_polarWeight R) hlt).mp hFΦ
  have hrw : ∀ θ : sphere (0 : 𝔼 n) 1,
      (fun t ↦ (polarWeight p L R (θ, t)).toReal • F (polarMap p L (θ, t))) =
        (Ioo 0 (truncCutTime p (L θ) R)).indicator
          (fun t ↦ F (expMap (E := 𝔼 n) p (t • L θ)) * polarDensity p L θ t) :=
    fun θ ↦ funext fun t ↦ polarWeight_toReal_smul R F θ t
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hH.prod_right_ae] with θ hθ
    have h := hθ
    rw [hrw θ] at h
    exact (integrable_indicator_iff measurableSet_Ioo).mp h
  · have h := hH.integral_prod_left
    refine h.congr (Eventually.of_forall fun θ ↦ ?_)
    beta_reduce
    rw [hrw θ, integral_indicator measurableSet_Ioo]
  · rw [hmap, integral_map hΦ.aemeasurable hF'.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul (measurable_polarWeight R) hlt,
      integral_prod (fun z ↦ (polarWeight p L R z).toReal • F (polarMap p L z)) hH]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    beta_reduce
    rw [hrw θ, integral_indicator measurableSet_Ioo]

/-- **Null sets are null along almost every ray** (where the density does not vanish). -/
theorem ae_ray_of_ae (hn : 0 < n) (hμ : IsRiemannianVolume n M μ) (hL : IsOrthonormalCoord p L)
    {P : M → Prop} (hP : ∀ᵐ y ∂μ, P y) (R : ℝ) :
    ∀ᵐ (θ : sphere (0 : 𝔼 n) 1) ∂(volume : Measure (𝔼 n)).toSphere, ∀ᵐ t : ℝ, t ∈ Ioo 0 (truncCutTime p (L θ) R) →
      polarDensity p L θ t ≠ 0 → P (expMap (E := 𝔼 n) p (t • L θ)) := by
  have hΦ : Measurable (polarMap p L) := continuous_polarMap.measurable
  set N := toMeasurable μ {y | ¬ P y} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : μ N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.mp hP
  have h1 : (μ.restrict (eball p (ENNReal.ofReal R))) N = 0 := by
    rw [Measure.restrict_apply hNm]; exact measure_mono_null inter_subset_left hN0
  rw [restrict_eball_eq_map_polar hn hμ hL R, Measure.map_apply hΦ hNm,
    withDensity_apply _ (hΦ hNm), setLIntegral_eq_zero_iff (hΦ hNm) (measurable_polarWeight R)]
    at h1
  filter_upwards [Measure.ae_ae_of_ae_prod h1] with θ hθ
  filter_upwards [hθ] with t ht htI hJ
  by_contra hPt
  have hmem : (θ, t) ∈ polarMap p L ⁻¹' N := subset_toMeasurable _ _ hPt
  have h2 := ht hmem
  simp only [polarWeight, indicator_of_mem htI, ENNReal.ofReal_eq_zero] at h2
  exact hJ (le_antisymm h2 (polarDensity_nonneg' p L _ htI.1.le))

omit [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M] in
/-- **The polar density is positive before the truncated cut time** (Jacobi's theorem). -/
theorem polarDensity_pos (hn : 0 < n) (hL : IsOrthonormalCoord p L) {θ : 𝔼 n} (hθ : ‖θ‖ = 1)
    {R t : ℝ} (ht : t ∈ Ioo 0 (truncCutTime p (L θ) R)) : 0 < polarDensity p L θ t := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (L θ) = 1 := (hL.tnorm θ).trans hθ
  obtain ⟨w, hw, hwθ⟩ := exists_orthonormal_frame p hu
  have hdim : Module.finrank ℝ (𝔼 (m + 1)) = m + 1 := finrank_euclideanSpace_fin
  have hdet : 0 < (jacobiGram (E := 𝔼 (m + 1)) p (L θ) w t).det := by
    have h1 := ((lt_truncCutTime_iff (p := p) (θ := L θ) (R := R) ht.1).mp ht.2).1
    obtain ⟨s, hs, hsv⟩ := (smul_mem_segInt_iff (E := 𝔼 (m + 1)) (p := p) ht.1).mpr h1
    rw [smul_smul] at hsv
    exact det_jacobiGram_pos hdim hu hw hwθ hsv ⟨ht.1, lt_mul_left ht.1 hs⟩
  rw [polarDensity_eq_jacobiDensity hL rfl hθ hw hwθ ht.1]
  exact Real.sqrt_pos.mpr hdet

end IntermediateCurvature
