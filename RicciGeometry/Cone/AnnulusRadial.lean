module

public import RicciGeometry.Cone.VolumePinching
public import IntermediateCurvature.Analysis.LaplacianComparisonDist
public import IntermediateCurvature.Analysis.GoodCutoff

/-!
# Radial test functions and the volume cone (proof of Proposition 18.8, step (II))

Lecture notes, proof of Proposition 18.8, p. 123, display (II): the total mass of
`Δ(h − d_p²)` on the annulus is controlled by the volume pinching through `(35)`. Convention:
the perimeter `Per(B_s(p))` is replaced by the polar perimeter `P(s)`
(`RicciGeometry.polarPerimeter`), and the boundary terms of Gauss–Green by **radial test
functions** `ρ(d_p)`.

Setting: `M` complete, connected, modelled on `𝔼 (m + 1)`, `μ` the Riemannian volume, `L`
orthonormal coordinates at `p`, `d = distFn p`.

* `lintegral_eball_comp_distFn` — `∫⁻_{B_R(p)} G(d) dμ = ∫⁻_{(0,R]} G(t) P(t) dt`;
* `integral_comp_distFn` — the signed version for continuous `G` supported in `[a, b] ⊂ (0, R]`;
* `integral_deriv_mul_ballVolume` — `∫_{(0,R]} ρ'(t) |B_t| dt = −∫_{(0,R]} ρ(t) P(t) dt`;
* `abs_integral_radial_le` — **radial cancellation**: if `|n|B_s| − s P(s)| ≤ K` for
  `0 < s ≤ R` (this is `(35)` with `K = C δ`, `R = 8`) then for `ρ` of class `C¹` supported in
  `[a, b] ⊂ (0, R]`:
  `|∫ ⟪∇d², ∇(ρ ∘ d)⟫ dμ + 2n ∫ ρ(d) dμ| ≤ 2K ∫_{(0,R]} |ρ'|`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter Function
open scoped ENNReal Manifold ContDiff Real Topology RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- A `C¹` function vanishing outside `[a, b]` has derivative vanishing outside `[a, b]`. -/
theorem deriv_eq_zero_of_notMem_Icc {ρ : ℝ → ℝ} {a b : ℝ}
    (hsupp : ∀ t, ρ t ≠ 0 → t ∈ Icc a b) {t : ℝ} (ht : t ∉ Icc a b) : deriv ρ t = 0 := by
  have hev : ρ =ᶠ[𝓝 t] fun _ ↦ 0 := by
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with h | h
    · filter_upwards [Iio_mem_nhds h] with s hs
      by_contra h'; exact absurd (hsupp s h').1 (not_le.2 hs)
    · filter_upwards [Ioi_mem_nhds h] with s hs
      by_contra h'; exact absurd (hsupp s h').2 (not_le.2 hs)
  rw [hev.deriv_eq, deriv_const]

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {p : M}
  {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))}

/-- **Radial functions in polar form**: `∫⁻_{B_R(p)} G(d_p) dμ = ∫⁻_{(0,R]} G(t) P(t) dt`. -/
theorem lintegral_eball_comp_distFn (hμ : IsRiemannianVolume (m + 1) M μ)
    (hL : IsOrthonormalCoord p L) {G : ℝ → ℝ≥0∞} (hG : Measurable G) {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ y in eball p (ENNReal.ofReal R), G (distFn p y) ∂μ =
      ∫⁻ t in Ioc 0 R, G t * polarPerimeter p L t := by
  rw [lintegral_eball_eq_polar (Nat.succ_pos m) hμ hL (F := fun y ↦ G (distFn p y))
    (hG.comp (continuous_distFn p).measurable) R]
  have h1 : ∀ θ : sphere (0 : 𝔼 (m + 1)) 1,
      ∫⁻ t in Ioo 0 (truncCutTime p (L θ) R),
        G (distFn p (expMap (E := 𝔼 (m + 1)) p (t • L θ))) *
          ENNReal.ofReal (polarDensity p L θ t) =
        ∫⁻ t, G t * polarWeight p L R (θ, t) := fun θ ↦ by
    have hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (L θ) = 1 :=
      (hL.tnorm θ).trans (by simp)
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Ioo 0 (truncCutTime p (L θ) R)
    · rw [indicator_of_mem ht]
      simp only [polarWeight, indicator_of_mem ht,
        distFn_ray hu ht.1.le (mem_segDom_of_mem_Ioo_truncCutTime ht)]
    · rw [indicator_of_notMem ht]
      simp only [polarWeight, indicator_of_notMem ht, mul_zero]
  simp_rw [h1]
  rw [lintegral_lintegral_swap (f := fun θ t ↦ G t * polarWeight p L R (θ, t))
      ((hG.comp measurable_snd).mul (measurable_polarWeight R)).aemeasurable]
  have h2 : ∀ t : ℝ, ∫⁻ θ : sphere (0 : 𝔼 (m + 1)) 1, G t * polarWeight p L R (θ, t)
      ∂(volume : Measure (𝔼 (m + 1))).toSphere =
      G t * ∫⁻ θ : sphere (0 : 𝔼 (m + 1)) 1, polarWeight p L R (θ, t)
        ∂(volume : Measure (𝔼 (m + 1))).toSphere := fun t ↦
    lintegral_const_mul _ ((measurable_polarWeight R).comp (measurable_id.prodMk measurable_const))
  simp_rw [h2]
  rw [← setLIntegral_congr (Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := R)),
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun t ↦ ?_
  by_cases ht : t ∈ Ioo 0 R
  · rw [indicator_of_mem ht, polarPerimeter_eq ht.2]
  · rw [indicator_of_notMem ht]
    rw [mem_Ioo, not_and_or] at ht
    have h0 : ∀ θ : sphere (0 : 𝔼 (m + 1)) 1, polarWeight p L R (θ, t) = 0 := fun θ ↦ by
      rcases ht with h | h
      · simp only [polarWeight]
        exact indicator_of_notMem (show t ∉ Ioo 0 (truncCutTime p (L θ) R) from
          fun h' ↦ h h'.1) _
      · exact polarWeight_eq_zero_of_le hR (not_lt.1 h) θ
    simp only [h0, lintegral_zero, mul_zero]

omit [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The polar perimeter is a.e.-measurable on `(0, R]`. -/
theorem aemeasurable_polarPerimeter (R : ℝ) :
    AEMeasurable (polarPerimeter p L) (volume.restrict (Ioc 0 R)) := by
  have hm : Measurable fun t : ℝ ↦ ∫⁻ θ : sphere (0 : 𝔼 (m + 1)) 1,
      polarWeight p L (R + 1) (θ, t) ∂(volume : Measure (𝔼 (m + 1))).toSphere :=
    (measurable_polarWeight (R + 1)).lintegral_prod_left'
  refine hm.aemeasurable.congr ((ae_restrict_iff' measurableSet_Ioc).2
    (Eventually.of_forall fun t ht ↦ ?_))
  exact (polarPerimeter_eq (by linarith [ht.2])).symm

/-- `|B_R(p)|` is finite. -/
theorem measure_eball_ne_top_of_polar (hμ : IsRiemannianVolume (m + 1) M μ)
    (hL : IsOrthonormalCoord p L) {κ : ℝ} (hκ : κ ≤ 0) (hRic : RicciGE (m + 1) M (m * κ))
    {R : ℝ} (hR : 0 ≤ R) : μ (eball p (ENNReal.ofReal R)) ≠ ⊤ := by
  rw [measure_eball_eq_lintegral_polarPerimeter hμ hL hR]
  exact lintegral_Ioc_polarPerimeter_ne_top hκ hRic hL le_rfl hR

omit [ConnectedSpace M] [BorelSpace M] [MeasurableSpace M] in
/-- `t ↦ G(t) P(t)` is integrable on `(0, R]` for `G` continuous. -/
theorem integrableOn_mul_polarPerimeter (hL : IsOrthonormalCoord p L) {κ : ℝ} (hκ : κ ≤ 0)
    (hRic : RicciGE (m + 1) M (m * κ))
    {G : ℝ → ℝ} (hG : Continuous G) {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun t ↦ G t * (polarPerimeter p L t).toReal) (Ioc 0 R) := by
  obtain ⟨Gm, hGm⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    hG.continuousOn
  have hP : Integrable (fun t ↦ (polarPerimeter p L t).toReal) (volume.restrict (Ioc 0 R)) :=
    integrable_toReal_of_lintegral_ne_top (aemeasurable_polarPerimeter R)
      (lintegral_Ioc_polarPerimeter_ne_top hκ hRic hL le_rfl hR)
  refine (hP.const_mul Gm).mono' ((hG.aestronglyMeasurable).mul
    (aemeasurable_polarPerimeter R).ennreal_toReal.aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_right (hGm t (Ioc_subset_Icc_self ht)) ENNReal.toReal_nonneg

/-- **Signed radial integrals in polar form**: for `G` continuous with `G t ≠ 0 → 0 < t < R`,
`∫_M G(d_p) dμ = ∫_{(0,R]} G(t) P(t) dt`. -/
theorem integral_comp_distFn (hμ : IsRiemannianVolume (m + 1) M μ)
    (hL : IsOrthonormalCoord p L) {κ : ℝ} (hκ : κ ≤ 0) (hRic : RicciGE (m + 1) M (m * κ))
    {G : ℝ → ℝ} (hG : Continuous G) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ t, G t ≠ 0 → 0 < t ∧ t < R) :
    ∫ y, G (distFn p y) ∂μ = ∫ t in Ioc 0 R, G t * (polarPerimeter p L t).toReal := by
  set B := eball p (ENNReal.ofReal R) with hB
  have hBm : MeasurableSet B := isOpen_eball.measurableSet
  have hBf : μ B ≠ ⊤ := measure_eball_ne_top_of_polar hμ hL hκ hRic hR.le
  have h0 : ∀ y ∉ B, G (distFn p y) = 0 := fun y hy ↦ by
    by_contra h
    exact hy (mem_eball_ofReal_iff.2 (hsupp _ h).2)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  obtain ⟨Gm, hGm⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    hG.continuousOn
  have hGb : ∀ t, |G t| ≤ Gm := fun t ↦ by
    by_cases ht : G t = 0
    · rw [ht, abs_zero]; exact (norm_nonneg _).trans (hGm 0 ⟨le_rfl, hR.le⟩)
    · exact hGm t ⟨(hsupp t ht).1.le, (hsupp t ht).2.le⟩
  have hGd : Continuous fun y ↦ G (distFn p y) := hG.comp (continuous_distFn p)
  have hIM : IntegrableOn (fun y ↦ G (distFn p y)) B μ :=
    (integrableOn_const (C := Gm) hBf).mono' hGd.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ hGb _)
  have hI1 := integrableOn_mul_polarPerimeter hL hκ hRic hG hR.le
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hIM,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hI1]
  have hP : ∀ t, ENNReal.ofReal (polarPerimeter p L t).toReal = polarPerimeter p L t :=
    fun t ↦ ENNReal.ofReal_toReal (polarPerimeter_ne_top hRic hL t)
  have e1 : ∫⁻ y in B, ENNReal.ofReal (G (distFn p y)) ∂μ =
      ∫⁻ t in Ioc 0 R, ENNReal.ofReal (G t * (polarPerimeter p L t).toReal) := by
    rw [lintegral_eball_comp_distFn hμ hL (G := fun t ↦ ENNReal.ofReal (G t))
      hG.measurable.ennreal_ofReal hR.le]
    refine lintegral_congr fun t ↦ ?_
    rw [ENNReal.ofReal_mul' ENNReal.toReal_nonneg, hP]
  have e2 : ∫⁻ y in B, ENNReal.ofReal (-G (distFn p y)) ∂μ =
      ∫⁻ t in Ioc 0 R, ENNReal.ofReal (-(G t * (polarPerimeter p L t).toReal)) := by
    rw [lintegral_eball_comp_distFn hμ hL (G := fun t ↦ ENNReal.ofReal (-G t))
      hG.measurable.neg.ennreal_ofReal hR.le]
    refine lintegral_congr fun t ↦ ?_
    rw [← neg_mul, ENNReal.ofReal_mul' ENNReal.toReal_nonneg, hP]
  rw [e1, e2]


/-- **Integration by parts against `|B_t|`**: for `ρ` of class `C¹` supported in `[a, b] ⊂ (0, R)`,
`∫_{(0,R]} ρ'(t) |B_t(p)| dt = −∫_{(0,R]} ρ(t) P(t) dt`. -/
theorem integral_deriv_mul_ballVolume (hμ : IsRiemannianVolume (m + 1) M μ)
    (hL : IsOrthonormalCoord p L) {κ : ℝ} (hκ : κ ≤ 0) (hRic : RicciGE (m + 1) M (m * κ))
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) {a b R : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbR : b < R)
    (hsupp : ∀ t, ρ t ≠ 0 → t ∈ Icc a b) :
    ∫ t in Ioc 0 R, deriv ρ t * ballVolume μ p t =
      -∫ t in Ioc 0 R, ρ t * (polarPerimeter p L t).toReal := by
  have hR : 0 < R := ha.trans_le (hab.trans hbR.le)
  set B := eball p (ENNReal.ofReal R) with hB
  have hBm : MeasurableSet B := isOpen_eball.measurableSet
  have hBf : μ B ≠ ⊤ := measure_eball_ne_top_of_polar hμ hL hκ hRic hR.le
  have : IsFiniteMeasure (μ.restrict B) := isFiniteMeasure_restrict.2 hBf
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) R)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hρc : Continuous ρ := hρ.continuous
  have hρ'c : Continuous (deriv ρ) := hρ.continuous_deriv le_rfl
  have hρ0 : ∀ t, ρ t ≠ 0 → 0 < t ∧ t < R := fun t ht ↦
    ⟨ha.trans_le (hsupp t ht).1, (hsupp t ht).2.trans_lt hbR⟩
  rw [← integral_comp_distFn hμ hL hκ hRic hρc hR hρ0]
  have h0 : ∀ y ∉ B, ρ (distFn p y) = 0 := fun y hy ↦ by
    by_contra h
    exact hy (mem_eball_ofReal_iff.2 (hρ0 _ h).2)
  have hρR : ρ R = 0 := by
    by_contra h
    exact absurd (hsupp R h).2 (not_le.2 hbR)
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hρ'c.continuousOn
  have hDb : ∀ t, ‖deriv ρ t‖ ≤ max D 0 := fun t ↦ by
    by_cases ht : t ∈ Icc a b
    · exact (hD t ht).trans (le_max_left _ _)
    · rw [deriv_eq_zero_of_notMem_Icc hsupp ht, norm_zero]; exact le_max_right _ _
  set F : M → ℝ → ℝ := fun y t ↦ if distFn p y < t then deriv ρ t else 0 with hF
  have hpt : ∀ y ∈ B, ∫ t in Ioc 0 R, F y t = -ρ (distFn p y) := by
    intro y hy
    have hdy : distFn p y < R := mem_eball_ofReal_iff.1 hy
    have hd0 := distFn_nonneg p y
    have e : ∀ t, F y t = (Ioi (distFn p y)).indicator (deriv ρ) t := fun t ↦ by
      simp only [hF, indicator_apply, mem_Ioi]
    simp_rw [e]
    rw [setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, sup_eq_right.2 hd0,
      ← intervalIntegral.integral_of_le hdy.le,
      intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hρ.differentiable one_ne_zero x)
        (hρ'c.intervalIntegrable _ _), hρR, zero_sub]
  have hint : Integrable (uncurry F) ((μ.restrict B).prod (volume.restrict (Ioc 0 R))) := by
    have hm : Measurable (uncurry F) :=
      Measurable.ite (measurableSet_lt ((continuous_distFn p).measurable.comp measurable_fst)
        measurable_snd) (hρ'c.measurable.comp measurable_snd) measurable_const
    refine (integrable_const (max D 0)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun q ↦ ?_)
    simp only [uncurry, hF]
    split_ifs
    · exact hDb _
    · rw [norm_zero]; exact le_max_right _ _
  have hin : ∀ t ∈ Ioc 0 R, ∫ y in B, F y t ∂μ = deriv ρ t * ballVolume μ p t := by
    intro t ht
    have e : ∀ y, F y t = {y | distFn p y < t}.indicator (fun _ ↦ deriv ρ t) y := fun y ↦ by
      simp only [hF, indicator_apply, mem_ofPred_eq]
    have hS : {y | distFn p y < t} = eball p (ENNReal.ofReal t) := by
      ext y; simp only [mem_ofPred_eq, mem_eball_ofReal_iff]
    simp_rw [e]
    rw [integral_indicator_const _ (measurableSet_lt (continuous_distFn p).measurable
      measurable_const), measureReal_restrict_apply (measurableSet_lt
        (continuous_distFn p).measurable measurable_const), hS,
      inter_eq_left.2 (eball_subset_eball (ENNReal.ofReal_le_ofReal ht.2)), smul_eq_mul,
      mul_comm]
    rfl
  have key : ∫ y, ρ (distFn p y) ∂μ = -∫ t in Ioc 0 R, deriv ρ t * ballVolume μ p t := by
    calc ∫ y, ρ (distFn p y) ∂μ = ∫ y in B, ρ (distFn p y) ∂μ :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero h0).symm
      _ = ∫ y in B, (-∫ t in Ioc 0 R, F y t) ∂μ :=
          setIntegral_congr_fun hBm fun y hy ↦ by rw [hpt y hy, neg_neg]
      _ = -∫ y in B, (∫ t in Ioc 0 R, F y t) ∂μ := integral_neg _
      _ = -∫ t in Ioc 0 R, ∫ y in B, F y t ∂μ := by rw [integral_integral_swap hint]
      _ = -∫ t in Ioc 0 R, deriv ρ t * ballVolume μ p t := by
          rw [setIntegral_congr_fun measurableSet_Ioc hin]
  rw [key, neg_neg]

/-- `t ↦ ρ'(t) |B_t(p)|` is integrable on `(0, R]`. -/
theorem integrableOn_deriv_mul_ballVolume (hμ : IsRiemannianVolume (m + 1) M μ)
    (hL : IsOrthonormalCoord p L) {κ : ℝ} (hκ : κ ≤ 0) (hRic : RicciGE (m + 1) M (m * κ))
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun t ↦ deriv ρ t * ballVolume μ p t) (Ioc 0 R) := by
  have hρ'c : Continuous (deriv ρ) := hρ.continuous_deriv le_rfl
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    hρ'c.continuousOn
  have hBf := measure_eball_ne_top_of_polar hμ hL hκ hRic hR
  have hmono : Monotone fun t : ℝ ↦ μ (eball p (ENNReal.ofReal t)) := fun s t hst ↦
    measure_mono (eball_subset_eball (ENNReal.ofReal_le_ofReal hst))
  have hBm : Measurable fun t ↦ ballVolume μ p t := hmono.measurable.ennreal_toReal
  refine (integrableOn_const (C := D * ballVolume μ p R) measure_Ioc_lt_top.ne).mono'
    (hρ'c.aestronglyMeasurable.mul hBm.aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht ↦ ?_))
  rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ ballVolume μ p t from ENNReal.toReal_nonneg)]
  exact mul_le_mul (hD t (Ioc_subset_Icc_self ht)) (ENNReal.toReal_mono hBf (hmono ht.2))
    ENNReal.toReal_nonneg ((norm_nonneg _).trans (hD t (Ioc_subset_Icc_self ht)))

/-- **Radial cancellation** (the role of (II) on p. 123, via `(35)`): if
`|n |B_s(p)| − s P(s)| ≤ K` for `0 < s ≤ R`, then for `ρ` of class `C¹` vanishing outside
`[a, b] ⊂ (0, R)`:
`|∫ ⟪∇d_p², ∇(ρ ∘ d_p)⟫ dμ + 2n ∫ ρ(d_p) dμ| ≤ 2K ∫_{(0,R]} |ρ'|`. -/
theorem abs_integral_radial_le (hμ : IsRiemannianVolume (m + 1) M μ)
    (hL : IsOrthonormalCoord p L) {κ : ℝ} (hκ : κ ≤ 0) (hRic : RicciGE (m + 1) M (m * κ))
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) {a b R : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbR : b < R)
    (hsupp : ∀ t, ρ t ≠ 0 → t ∈ Icc a b) {K : ℝ}
    (hE : ∀ s, 0 < s → s ≤ R →
      |((m + 1 : ℕ) : ℝ) * ballVolume μ p s - s * (polarPerimeter p L s).toReal| ≤ K) :
    |∫ y, ⟪rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y,
        rgrad (E := 𝔼 (m + 1)) (fun z ↦ ρ (distFn p z)) y⟫ ∂μ +
        2 * ((m + 1 : ℕ) : ℝ) * ∫ y, ρ (distFn p y) ∂μ| ≤
      2 * K * ∫ t in Ioc 0 R, |deriv ρ t| := by
  set N : ℝ := ((m + 1 : ℕ) : ℝ) with hN
  have hR : 0 < R := ha.trans_le (hab.trans hbR.le)
  have hρc : Continuous ρ := hρ.continuous
  have hρ'c : Continuous (deriv ρ) := hρ.continuous_deriv le_rfl
  have hae : (fun y ↦ ⟪rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y,
      rgrad (E := 𝔼 (m + 1)) (fun z ↦ ρ (distFn p z)) y⟫) =ᵐ[μ]
      fun y ↦ 2 * distFn p y * deriv ρ (distFn p y) := by
    filter_upwards [ae_mdifferentiableAt_of_lipschitzWith hμ (lipschitzWith_distFn p),
      ae_norm_rgrad_distFn (Nat.succ_pos m) hμ p] with y hd hn
    rw [rgrad_distFn_sq hd, rgrad_comp (hρ.differentiable one_ne_zero _) hd, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
    ring
  rw [integral_congr_ae hae]
  have hs1 : ∀ t, 2 * t * deriv ρ t ≠ 0 → 0 < t ∧ t < R := fun t ht ↦ by
    have h1 : deriv ρ t ≠ 0 := fun h ↦ ht (by rw [h, mul_zero])
    by_contra hc
    exact h1 (deriv_eq_zero_of_notMem_Icc hsupp fun hm ↦
      hc ⟨ha.trans_le hm.1, hm.2.trans_lt hbR⟩)
  have hρ0 : ∀ t, ρ t ≠ 0 → 0 < t ∧ t < R := fun t ht ↦
    ⟨ha.trans_le (hsupp t ht).1, (hsupp t ht).2.trans_lt hbR⟩
  have e1 : ∫ y, 2 * distFn p y * deriv ρ (distFn p y) ∂μ =
      ∫ t in Ioc 0 R, 2 * t * deriv ρ t * (polarPerimeter p L t).toReal :=
    integral_comp_distFn hμ hL hκ hRic (G := fun t ↦ 2 * t * deriv ρ t)
      ((continuous_const.mul continuous_id).mul hρ'c) hR hs1
  have e2 := integral_comp_distFn hμ hL hκ hRic hρc hR hρ0
  have e3 := integral_deriv_mul_ballVolume hμ hL hκ hRic hρ ha hab hbR hsupp
  have hI1 : IntegrableOn (fun t ↦ 2 * t * deriv ρ t * (polarPerimeter p L t).toReal)
      (Ioc 0 R) := integrableOn_mul_polarPerimeter hL hκ hRic
        ((continuous_const.mul continuous_id).mul hρ'c) hR.le
  have hI2 := integrableOn_deriv_mul_ballVolume hμ hL hκ hRic hρ hR.le
  have hsplit : ∫ t in Ioc 0 R, 2 * t * deriv ρ t * (polarPerimeter p L t).toReal =
      (∫ t in Ioc 0 R, (2 * t * deriv ρ t * (polarPerimeter p L t).toReal -
        2 * N * (deriv ρ t * ballVolume μ p t))) +
        2 * N * ∫ t in Ioc 0 R, deriv ρ t * ballVolume μ p t := by
    rw [integral_sub hI1 (hI2.const_mul _), integral_const_mul]
    ring
  rw [e1, e2, hsplit, e3]
  have hfin : |∫ t in Ioc 0 R, (2 * t * deriv ρ t * (polarPerimeter p L t).toReal -
      2 * N * (deriv ρ t * ballVolume μ p t))| ≤ ∫ t in Ioc 0 R, 2 * K * |deriv ρ t| := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hρ'c.abs.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self).const_mul _) ((ae_restrict_iff' measurableSet_Ioc).2
        (Eventually.of_forall fun t ht ↦ ?_))
    have h := hE t ht.1 ht.2
    rw [Real.norm_eq_abs, show 2 * t * deriv ρ t * (polarPerimeter p L t).toReal -
      2 * N * (deriv ρ t * ballVolume μ p t) =
        -(2 * deriv ρ t) * (N * ballVolume μ p t - t * (polarPerimeter p L t).toReal) by ring,
      abs_mul, abs_neg, abs_mul, abs_two]
    calc 2 * |deriv ρ t| * |N * ballVolume μ p t - t * (polarPerimeter p L t).toReal|
        ≤ 2 * |deriv ρ t| * K := mul_le_mul_of_nonneg_left h (by positivity)
      _ = 2 * K * |deriv ρ t| := by ring
  rw [integral_const_mul] at hfin
  have e4 : ∀ X Y : ℝ, X + 2 * N * -Y + 2 * N * Y = X := fun X Y ↦ by ring
  rw [e4]
  exact hfin

end RicciGeometry
