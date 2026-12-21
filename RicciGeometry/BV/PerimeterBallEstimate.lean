module

public import RicciGeometry.BV.PerimeterBallStep

/-!
# The estimate for one approximant in Corollary 15.10

`perimeter_ball_step`: for `E ⊆ B_R(p)` measurable, `d(p,y) = 3R/2` and `u` locally Lipschitz with
`∫|∇u| < T`, with `v = ramp ∘ u`, `δ = ∫_{B̄_{9R/8}(p)} |v - χ_E|`, `C = dirichletSobConst n (kR²)`:
`|E| ≤ |B_{2R}| (C R (|B_{2R}|⁻¹ (T + (8/R) δ)))^{n/(n-1)} + (n/(n-1)) δ`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace RicciGeometry

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

theorem perimeter_ball_step [CompleteSpace M] [ConnectedSpace M] (hn : 2 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {p y : M} {R : ℝ} (hR : 0 < R) (hy : edist p y = ENNReal.ofReal (3 * R / 2)) {E : Set M}
    (hE : MeasurableSet E) (hEB : E ⊆ eball p (ENNReal.ofReal R)) {u : M → ℝ}
    (hu : LocallyLipschitzOn univ u) {T : ℝ}
    (hT : ∫⁻ x, ENNReal.ofReal ‖rgrad (E := 𝔼 n) u x‖ ∂μ < ENNReal.ofReal T) :
    μ.real E ≤ μ.real (eball p (ENNReal.ofReal (2 * R))) *
        (dirichletSobConst n (k * R ^ 2) * R * ((μ.real (eball p (ENNReal.ofReal (2 * R))))⁻¹ *
          (T + 8 / R * ∫ x in closedEBall p (ENNReal.ofReal (9 * R / 8)),
            ‖ramp 1 0 (u x) - E.indicator (1 : M → ℝ) x‖ ∂μ))) ^ ((n : ℝ) / ((n : ℝ) - 1)) +
      (n : ℝ) / ((n : ℝ) - 1) * ∫ x in closedEBall p (ENNReal.ofReal (9 * R / 8)),
        ‖ramp 1 0 (u x) - E.indicator (1 : M → ℝ) x‖ ∂μ := by
  classical
  have hlf : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hq : (1 : ℝ) ≤ (n : ℝ) / ((n : ℝ) - 1) := one_le_hedbergExp hn
  have hq0 : 0 < (n : ℝ) / ((n : ℝ) - 1) := by linarith
  set q := (n : ℝ) / ((n : ℝ) - 1) with hqd
  set B2 := eball p (ENNReal.ofReal (2 * R)) with hB2
  set Kc := closedEBall p (ENNReal.ofReal (9 * R / 8)) with hKc
  set χ : M → ℝ := E.indicator (1 : M → ℝ) with hχ
  set v : M → ℝ := fun x ↦ ramp 1 0 (u x) with hvd
  set φ : M → ℝ := ballCutoff p R with hφd
  set w : M → ℝ := fun x ↦ φ x * v x with hwd
  have hB2m : MeasurableSet B2 := isOpen_eball.measurableSet
  have hKcm : MeasurableSet Kc := isClosed_closedEBall.measurableSet
  have hKcpt : IsCompact Kc := isCompact_closedEBall_of_complete n p ENNReal.ofReal_ne_top
  have hKcB2 : Kc ⊆ B2 := fun x hx ↦ by
    rw [mem_eball]
    rw [mem_closedEBall] at hx
    exact lt_of_le_of_lt hx ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  have hV0 : 0 < μ.real B2 :=
    ENNReal.toReal_pos (measure_eball_pos hμ p (by positivity)).ne'
      (measure_eball_lt_top_of_connected hμ p (2 * R))
  set V := μ.real B2 with hV
  -- bounds
  have hχ0 : ∀ x, 0 ≤ χ x := fun x ↦ by by_cases h : x ∈ E <;> simp [hχ, h]
  have hχ1 : ∀ x, χ x ≤ 1 := fun x ↦ by by_cases h : x ∈ E <;> simp [hχ, h]
  have hχm : Measurable χ := measurable_one.indicator hE
  have hv_loc : LocallyLipschitzOn univ v := locallyLipschitzOn_ramp_comp one_pos 0 hu
  have hv0 : ∀ x, 0 ≤ v x := fun x ↦ ramp_nonneg _ _ _
  have hv1 : ∀ x, v x ≤ 1 := fun x ↦ ramp_le_one _ _ _
  have hvc : Continuous v := continuousOn_univ.1 hv_loc.continuousOn
  have hw_loc : LocallyLipschitzOn univ w :=
    locallyLipschitzOn_mul_of_bounded (a := 1) (b := 1) (lipschitzWith_ballCutoff hR)
      (fun x ↦ by rw [abs_of_nonneg (ballCutoff_nonneg p R x)]; exact ballCutoff_le_one p R x)
      hv_loc (fun x ↦ by rw [abs_of_nonneg (hv0 x)]; exact hv1 x)
  have hwc : Continuous w := continuousOn_univ.1 hw_loc.continuousOn
  have hw0 : ∀ x, 0 ≤ w x := fun x ↦ mul_nonneg (ballCutoff_nonneg p R x) (hv0 x)
  have hw1 : ∀ x, w x ≤ 1 := fun x ↦ by
    have := ballCutoff_le_one p R x
    have := hv1 x
    have := hv0 x
    have := ballCutoff_nonneg p R x
    nlinarith
  have hbd : ∀ {f : M → ℝ} {s : Set M}, AEStronglyMeasurable f (μ.restrict s) →
      (∀ x, ‖f x‖ ≤ 1) → μ s ≠ ⊤ → IntegrableOn f s μ := fun hf hb hs ↦
    have : IsFiniteMeasure (μ.restrict _) := ⟨by simpa [Measure.restrict_apply_univ] using hs.lt_top⟩
    Integrable.of_bound hf 1 (ae_of_all _ hb)
  have hB2fin : μ B2 ≠ ⊤ := measure_eball_lt_top_of_connected hμ p (2 * R)
  have hKfin : μ Kc ≠ ⊤ := hKcpt.measure_lt_top.ne
  -- the function `b = ‖v - χ‖`
  set b : M → ℝ := fun x ↦ ‖v x - χ x‖ with hbd_def
  have hb1 : ∀ x, ‖b x‖ ≤ 1 := fun x ↦ by
    have e : ‖b x‖ = |v x - χ x| := by simp [hbd_def]
    rw [e, abs_le]
    have := hv0 x; have := hv1 x; have := hχ0 x; have := hχ1 x
    constructor <;> linarith
  have hbm : AEStronglyMeasurable b (μ.restrict Kc) :=
    (hvc.aestronglyMeasurable.sub hχm.aestronglyMeasurable).norm
  have hbi : IntegrableOn b Kc μ := hbd hbm hb1 hKfin
  set δ := ∫ x in Kc, b x ∂μ with hδ
  have hδ0 : 0 ≤ δ := setIntegral_nonneg hKcm fun x _ ↦ norm_nonneg _
  -- gradient of `u`
  have hT0 : 0 < T := by
    have : 0 < ENNReal.ofReal T := lt_of_le_of_lt zero_le hT
    exact ENNReal.ofReal_pos.1 this
  have hga : Integrable (fun x ↦ ‖rgrad (E := 𝔼 n) u x‖) μ :=
    ⟨aestronglyMeasurable_norm_rgrad _, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun x ↦ norm_nonneg _)).2 (hT.trans ENNReal.ofReal_lt_top)⟩
  have hgu : ∫ x in B2, ‖rgrad (E := 𝔼 n) u x‖ ∂μ ≤ T := by
    have h1 := ofReal_integral_eq_lintegral_ofReal (hga.integrableOn (s := B2))
      (Eventually.of_forall fun x ↦ norm_nonneg _)
    have h2 : ∫⁻ x in B2, ENNReal.ofReal ‖rgrad (E := 𝔼 n) u x‖ ∂μ ≤
        ∫⁻ x, ENNReal.ofReal ‖rgrad (E := 𝔼 n) u x‖ ∂μ := setLIntegral_le_lintegral _ _
    have := h2.trans hT.le
    rw [← h1, ENNReal.ofReal_le_ofReal_iff hT0.le] at this
    exact this
  -- gradient of `w`
  set g : M → ℝ := fun x ↦ ‖rgrad (E := 𝔼 n) u x‖ + 8 / R * Kc.indicator b x with hg
  have hgi : Integrable g μ :=
    hga.add ((hbi.integrable_indicator hKcm).const_mul _)
  have hae : ∀ᵐ x ∂μ, ‖rgrad (E := 𝔼 n) w x‖ ≤ g x :=
    ae_norm_rgrad_ballCutoff_mul_ramp_le hμ hR hEB hu
  have hwgi : IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) w x‖) B2 μ :=
    Integrable.mono' hgi.integrableOn (aestronglyMeasurable_norm_rgrad _)
      (ae_restrict_of_ae (hae.mono fun x hx ↦ by rwa [norm_norm]))
  have hG : ∫ x in B2, ‖rgrad (E := 𝔼 n) w x‖ ∂μ ≤ T + 8 / R * δ := by
    calc ∫ x in B2, ‖rgrad (E := 𝔼 n) w x‖ ∂μ ≤ ∫ x in B2, g x ∂μ :=
          integral_mono_ae hwgi hgi.integrableOn (ae_restrict_of_ae hae)
      _ = ∫ x in B2, ‖rgrad (E := 𝔼 n) u x‖ ∂μ + 8 / R * ∫ x in B2, Kc.indicator b x ∂μ := by
          rw [hg]
          rw [integral_add hga.integrableOn
            ((hbi.integrable_indicator hKcm).const_mul _).integrableOn, integral_const_mul]
      _ ≤ T + 8 / R * δ := by
          rw [setIntegral_indicator hKcm, inter_eq_right.2 hKcB2]
          have : 0 ≤ 8 / R := by positivity
          nlinarith
  -- the main inequality for `w`
  have hwi : IntegrableOn w B2 μ := hbd hwc.aestronglyMeasurable.restrict
    (fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hw0 x)]; exact hw1 x) hB2fin
  have hw0' : ∀ z ∈ eball y (ENNReal.ofReal (R / 4)), w z = 0 := fun z hz ↦ by
    have h1 := lt_edist_of_mem_eball_quarter hy hR hz
    have hd : 9 * R / 8 ≤ distFn p z := by
      rw [distFn]
      refine (ENNReal.ofReal_le_iff_le_toReal (edist_ne_top_of_connectedSpace p z)).1 ?_
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans h1.le
    simp only [hwd, hφd, ballCutoff_eq_zero hR hd, zero_mul]
  have hstar := dirichlet_star_of_locallyLipschitzOn hn hk hRic hμ hR hy
    (hw_loc.mono (Set.subset_univ _)) hwi hwgi hw0'
  set C := dirichletSobConst n (k * R ^ 2) with hC
  have hC0 : 0 < C := dirichletSobConst_pos _ _
  set I := ∫ x in B2, |w x| ^ q ∂μ with hI
  have hI0 : 0 ≤ I := setIntegral_nonneg hB2m fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  simp only [setAverage_eq, smul_eq_mul] at hstar
  rw [← hV, ← hI] at hstar
  have hs : ((n : ℝ) - 1) / n * q = 1 := by
    have : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [hqd]; field_simp
  have hY : (V⁻¹ * I) ^ (((n : ℝ) - 1) / n) ≤ C * R * (V⁻¹ * (T + 8 / R * δ)) := by
    refine hstar.trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG (inv_nonneg.2 hV0.le)) ?_
    positivity
  have hI' : I ≤ V * (C * R * (V⁻¹ * (T + 8 / R * δ))) ^ q := by
    have h0 : 0 ≤ V⁻¹ * I := by positivity
    have := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) hY hq0.le
    rw [← Real.rpow_mul h0, hs, Real.rpow_one] at this
    calc I = V * (V⁻¹ * I) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this hV0.le
  -- lower bound for `|E|`
  have hpt : ∀ x, χ x ≤ |w x| ^ q + q * ‖w x - χ x‖ := fun x ↦ by
    have h := rpow_le_rpow_add_mul_abs_sub (hw0 x) (hχ0 x) (hχ1 x) hq
    have e : χ x ^ q = χ x := by
      by_cases hx : x ∈ E
      · simp [hχ, hx]
      · simp [hχ, hx, Real.zero_rpow hq0.ne']
    have e2 : ‖w x - χ x‖ = |χ x - w x| := by rw [Real.norm_eq_abs, abs_sub_comm]
    rw [e2, abs_of_nonneg (hw0 x)]
    rwa [e] at h
  have hwχ : IntegrableOn (fun x ↦ ‖w x - χ x‖) B2 μ :=
    (hwi.sub ((hbd hχm.aestronglyMeasurable (fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hχ0 x)]; exact hχ1 x) hB2fin))).norm
  have hwi_q : IntegrableOn (fun x ↦ |w x| ^ q) B2 μ :=
    hbd ((hwc.abs.rpow_const fun _ ↦ Or.inr hq0.le).aestronglyMeasurable.restrict) (fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      calc |w x| ^ q ≤ 1 ^ q := Real.rpow_le_rpow (abs_nonneg _) (by
            rw [abs_of_nonneg (hw0 x)]; exact hw1 x) hq0.le
        _ = 1 := Real.one_rpow _) hB2fin
  have hχi : IntegrableOn χ B2 μ := hbd hχm.aestronglyMeasurable (fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hχ0 x)]; exact hχ1 x) hB2fin
  have hint_chi : ∫ x in B2, χ x ∂μ = μ.real E := by
    rw [hχ, integral_indicator_one (μ := μ.restrict B2) hE, measureReal_restrict_apply hE,
      inter_eq_left.2 (hEB.trans (eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith))))]
  have hdiff : ∫ x in B2, ‖w x - χ x‖ ∂μ ≤ δ := by
    calc ∫ x in B2, ‖w x - χ x‖ ∂μ ≤ ∫ x in B2, Kc.indicator b x ∂μ :=
          integral_mono hwχ ((hbi.integrable_indicator hKcm).integrableOn) fun x ↦
            norm_ballCutoff_mul_sub_indicator_le hR hEB hv0 x
      _ = δ := by rw [setIntegral_indicator hKcm, inter_eq_right.2 hKcB2]
  have hlow : μ.real E ≤ I + q * δ := by
    rw [← hint_chi]
    calc ∫ x in B2, χ x ∂μ ≤ ∫ x in B2, (|w x| ^ q + q * ‖w x - χ x‖) ∂μ :=
          integral_mono hχi (hwi_q.add (hwχ.const_mul q)) hpt
      _ = I + q * ∫ x in B2, ‖w x - χ x‖ ∂μ := by
          rw [integral_add hwi_q (hwχ.const_mul q), integral_const_mul]
      _ ≤ I + q * δ := by nlinarith
  linarith

end RicciGeometry
