module

public import RicciGeometry.Cone.AnnulusDirichlet
public import RicciGeometry.Analysis.Poincare
public import IntermediateCurvature.PDE.H10Calculus2

/-!
# The Poincaré step on the annulus (proof of Proposition 18.8, (γ))

Lecture notes, proof of Proposition 18.8, p. 124: "Now Poincaré inequality and (c) give
`∫ |h − d_p²|² ≤ Ψ` (γ)". We prove the `L¹` form that Lemma 18.9 consumes, with a constant
depending only on `n`, `κ b²`, `b` and the ratio `|B_b(p)| / |B_a(p)|` (bounded by Bishop–Gromov):
functions in `H¹₀` of the annulus `Ω = {a < d_p < b}` vanish on `B_a(p)`, so the segment
inequality (double integral bound of Corollary 14.3, `RicciGeometry.lintegral_lintegral_abs_sub_le`)
controls them.

* `annulus_poincare_test` — for smooth test functions on `Ω`:
  `|B_a| ∫_Ω |φ| ≤ S(m, κb²) b (2|B_b|) ∫_Ω |∇φ|`;
* `tendsto_setIntegral_abs_of_sq` — `L²` convergence implies `L¹` convergence on finite measure;
* `annulus_poincare` — the same inequality for `H¹₀(Ω)` functions continuous on `Ω`.

`M` complete and connected, modelled on `𝔼 (m + 1)`, `Ric ≥ mκ`, `κ ≤ 0`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter Function
open scoped ENNReal NNReal Manifold ContDiff Real Topology RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- `L²` convergence to `0` implies `L¹` convergence to `0` on a set of finite measure. -/
theorem tendsto_setIntegral_abs_of_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} (hS : μ S < ⊤) {F : ℕ → X → ℝ} (hF2 : ∀ k, IntegrableOn (fun y ↦ F k y ^ 2) S μ)
    (hl : Tendsto (fun k ↦ ∫ y in S, F k y ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ y in S, |F k y| ∂μ) atTop (𝓝 0) := by
  set δ : ℕ → ℝ := fun k ↦ ∫ y in S, F k y ^ 2 ∂μ + 1 / ((k : ℝ) + 1) with hδ
  have hI0 : ∀ k, 0 ≤ ∫ y in S, F k y ^ 2 ∂μ := fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hδ0 : ∀ k, 0 < δ k := fun k ↦ add_pos_of_nonneg_of_pos (hI0 k) (by positivity)
  have hδl : Tendsto δ atTop (𝓝 0) := by
    have := hl.add tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [add_zero] at this
  have hup : Tendsto (fun k ↦ √(δ k) * (1 + μ.real S) / 2) atTop (𝓝 0) := by
    simpa using (((Real.continuous_sqrt.tendsto 0).comp hδl).mul_const
      (1 + μ.real S)).div_const 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun k ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun k ↦
      setIntegral_abs_le_of_sq hS (hF2 k) (hδ0 k) ?_
  simp only [hδ]
  linarith [show (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) by positivity]

/-- A square-integrable function on a set of finite measure is integrable there. -/
theorem integrableOn_of_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}
    (hS : μ S < ⊤) {F : X → ℝ} (hm : AEStronglyMeasurable F (μ.restrict S))
    (hF2 : IntegrableOn (fun y ↦ F y ^ 2) S μ) : IntegrableOn F S μ := by
  refine (((integrableOn_const (C := (1 : ℝ)) hS.ne).add hF2).div_const 2).mono' hm
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  have := sq_nonneg (|F y| - 1)
  simp only [Pi.add_apply]
  nlinarith [sq_abs (F y)]

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] in
theorem aestronglyMeasurable_norm_rgrad_sub (f g : M → ℝ) {ν : Measure M} :
    AEStronglyMeasurable (fun y ↦ ‖rgrad (E := 𝔼 (m + 1)) f y - rgrad (E := 𝔼 (m + 1)) g y‖) ν :=
  (Real.continuous_sqrt.comp_aestronglyMeasurable (aestronglyMeasurable_norm_rgrad_sub_sq f g)).congr
    (Eventually.of_forall fun _ ↦ Real.sqrt_sq (norm_nonneg _))

/-- **Poincaré on the annulus, test functions.** For a smooth test function `φ` on
`Ω = {a < d_p < b}`: `|B_a| ∫_Ω |φ| ≤ S(m, κb²) b (|B_b| + |B_b|) ∫_Ω |∇φ|`. -/
theorem annulus_poincare_test (hμ : IsRiemannianVolume (m + 1) M μ) {κ : ℝ} (hκ : κ ≤ 0)
    (hRic : RicciGE (m + 1) M (m * κ)) (p : M) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {φ : M → ℝ} (hφ : PDE.IsTestFnOn (𝔼 (m + 1)) (openAnnulus p a b) φ) :
    μ (eball p (ENNReal.ofReal a)) * ∫⁻ y in openAnnulus p a b, ENNReal.ofReal |φ y| ∂μ ≤
      ENNReal.ofReal (segConst m (κ * b ^ 2) * b) *
        (μ (eball p (ENNReal.ofReal b)) + μ (eball p (ENNReal.ofReal b))) *
        ∫⁻ y in openAnnulus p a b, ENNReal.ofReal ‖rgrad (E := 𝔼 (m + 1)) φ y‖ ∂μ := by
  have hb : 0 < b := ha.trans hab
  set Ω := openAnnulus p a b with hΩdef
  set B := eball p (ENNReal.ofReal b) with hB
  set Ba := eball p (ENNReal.ofReal a) with hBa
  have hz : ∀ y, y ∉ Ω → φ y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun h' ↦ hy (hφ.2.2 h')
  have hΩB : Ω ⊆ B := fun y hy ↦ mem_eball_ofReal_iff.2 hy.2
  have hBaB : Ba ⊆ B := eball_subset_eball (ENNReal.ofReal_le_ofReal hab.le)
  have hBaz : ∀ y ∈ Ba, φ y = 0 := fun y hy ↦ hz y fun h' ↦ by
    have := mem_eball_ofReal_iff.1 hy; linarith [h'.1]
  have hφm : Measurable fun y ↦ ENNReal.ofReal |φ y| :=
    (continuous_abs.comp hφ.1.continuous).measurable.ennreal_ofReal
  have h := lintegral_lintegral_abs_sub_le_of_connected hμ hκ hRic hφ.1 p hb
  have hL : μ Ba * ∫⁻ y in Ω, ENNReal.ofReal |φ y| ∂μ ≤
      ∫⁻ x in B, ∫⁻ y in B, ENNReal.ofReal |φ x - φ y| ∂μ ∂μ := by
    calc μ Ba * ∫⁻ y in Ω, ENNReal.ofReal |φ y| ∂μ ≤
          μ Ba * ∫⁻ y in B, ENNReal.ofReal |φ y| ∂μ := by gcongr
      _ = ∫⁻ x in B, ∫⁻ y in Ba, ENNReal.ofReal |φ x - φ y| ∂μ ∂μ := by
          rw [← lintegral_const_mul _ hφm]
          refine lintegral_congr fun x ↦ ?_
          rw [setLIntegral_congr_fun isOpen_eball.measurableSet (fun y hy ↦ by
            rw [hBaz y hy, sub_zero]), setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ x in B, ∫⁻ y in B, ENNReal.ofReal |φ x - φ y| ∂μ ∂μ :=
          lintegral_mono fun x ↦ lintegral_mono_set hBaB
  have hR : ∫⁻ y in eball p (ENNReal.ofReal (2 * b)),
      ENNReal.ofReal ‖rgrad (E := 𝔼 (m + 1)) φ y‖ ∂μ ≤
      ∫⁻ y in Ω, ENNReal.ofReal ‖rgrad (E := 𝔼 (m + 1)) φ y‖ ∂μ := by
    rw [setLIntegral_eq_of_support_subset (s := Ω) ?_]
    · exact setLIntegral_le_lintegral _ _
    · intro y hy
      by_contra hyΩ
      apply hy
      simp [rgrad_eq_zero_of_notMem_tsupport (fun h' ↦ hyΩ (hφ.2.2 h'))]
  calc _ ≤ _ := hL
    _ ≤ _ := h
    _ ≤ _ := by gcongr

/-- **Poincaré on the annulus** for `H¹₀(Ω)` functions continuous on `Ω`
(the form of (γ) used for Lemma 18.9):
`|B_a| ∫_Ω |w| ≤ S(m, κb²) b (2|B_b|) ∫_Ω |∇w|`. -/
theorem annulus_poincare (hμ : IsRiemannianVolume (m + 1) M μ) {κ : ℝ} (hκ : κ ≤ 0)
    (hRic : RicciGE (m + 1) M (m * κ)) (p : M) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {w : M → ℝ} (hwc : ContinuousOn w (openAnnulus p a b))
    (hw : PDE.IsH10Limit (n := m + 1) μ (openAnnulus p a b) w) :
    μ.real (eball p (ENNReal.ofReal a)) * ∫ y in openAnnulus p a b, |w y| ∂μ ≤
      segConst m (κ * b ^ 2) * b * (2 * μ.real (eball p (ENNReal.ofReal b))) *
        ∫ y in openAnnulus p a b, ‖rgrad (E := 𝔼 (m + 1)) w y‖ ∂μ := by
  have hb : 0 < b := ha.trans hab
  set Ω := openAnnulus p a b with hΩdef
  set B := eball p (ENNReal.ofReal b) with hB
  set Ba := eball p (ENNReal.ofReal a) with hBa
  have hΩo : IsOpen Ω := isOpen_openAnnulus p a b
  have hΩm : MeasurableSet Ω := hΩo.measurableSet
  have hΩc : IsCompact (closure Ω) := isCompact_closure_openAnnulus (m + 1) p a hb.le
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hμΩ : μ Ω < ⊤ := (measure_mono subset_closure).trans_lt hΩc.measure_lt_top
  have hBc : IsCompact (closedEBall p (ENNReal.ofReal b)) :=
    isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) p ENNReal.ofReal_ne_top
  have hμB : μ B < ⊤ := (measure_mono eball_subset_closedEBall).trans_lt hBc.measure_lt_top
  have hμBa : μ Ba < ⊤ := (measure_mono (eball_subset_eball (ENNReal.ofReal_le_ofReal hab.le))).trans_lt hμB
  set Cp := segConst m (κ * b ^ 2) * b * (2 * μ.real B) with hCp
  have hCp0 : 0 ≤ Cp := by
    have := segConst_pos m (κ * b ^ 2); positivity
  -- the real form for test functions
  have htest : ∀ φ : M → ℝ, PDE.IsTestFnOn (𝔼 (m + 1)) Ω φ →
      μ.real Ba * ∫ y in Ω, |φ y| ∂μ ≤ Cp * ∫ y in Ω, ‖rgrad (E := 𝔼 (m + 1)) φ y‖ ∂μ := by
    intro φ hφ
    have hE := annulus_poincare_test hμ hκ hRic p ha hab hφ
    obtain ⟨Kφ, hKφ⟩ := exists_lipschitzWith_of_contMDiff hφ.1 hφ.2.1
    have hfin : ∫⁻ y in Ω, ENNReal.ofReal ‖rgrad (E := 𝔼 (m + 1)) φ y‖ ∂μ ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμΩ.ne)
        ((setLIntegral_mono' hΩm fun y _ ↦ ENNReal.ofReal_le_ofReal
          (norm_rgrad_le_of_lipschitzWith hKφ y)).trans_eq (setLIntegral_const _ _))
    have hE' := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨hμB.ne, hμB.ne⟩)) hfin) hE
    have i1 : ∫ y in Ω, |φ y| ∂μ = (∫⁻ y in Ω, ENNReal.ofReal |φ y| ∂μ).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (hφ.1.continuous.abs.aestronglyMeasurable)
    have i2 : ∫ y in Ω, ‖rgrad (E := 𝔼 (m + 1)) φ y‖ ∂μ =
        (∫⁻ y in Ω, ENNReal.ofReal ‖rgrad (E := 𝔼 (m + 1)) φ y‖ ∂μ).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (aestronglyMeasurable_norm_rgrad (n := m + 1) φ (ν := μ.restrict Ω))
    have hS0 : 0 ≤ segConst m (κ * b ^ 2) * b := by
      have := segConst_pos m (κ * b ^ 2); positivity
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_add hμB.ne hμB.ne, ENNReal.toReal_ofReal hS0, ← i1, ← i2] at hE'
    have e1 : μ.real Ba = (μ Ba).toReal := rfl
    have e3 : segConst m (κ * b ^ 2) * b * ((μ B).toReal + (μ B).toReal) *
        ∫ y in Ω, ‖rgrad (E := 𝔼 (m + 1)) φ y‖ ∂μ =
        Cp * ∫ y in Ω, ‖rgrad (E := 𝔼 (m + 1)) φ y‖ ∂μ := by
      rw [hCp, show μ.real B = (μ B).toReal from rfl]; ring
    rw [e1]
    linarith
  have hw' := hw
  obtain ⟨φ₀, hφt, hi1, hi2, hl1, hl2⟩ := hw'
  have hwI := (PDE.IsH10Limit.integrableOn hμ hΩo hΩc hwc hw).2
  have hgwI : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 (m + 1)) w y‖) Ω μ :=
    integrableOn_of_sq hμΩ (aestronglyMeasurable_norm_rgrad w) (PDE.IsH10Limit.integrableOn_norm_rgrad_sq hμ hw)
  have hf : Tendsto (fun k ↦ ∫ y in Ω, |φ₀ k y - w y| ∂μ) atTop (𝓝 0) :=
    tendsto_setIntegral_abs_of_sq hμΩ hi1 hl1
  have he : Tendsto (fun k ↦ ∫ y in Ω,
      |‖rgrad (E := 𝔼 (m + 1)) (φ₀ k) y - rgrad (E := 𝔼 (m + 1)) w y‖| ∂μ) atTop (𝓝 0) :=
    tendsto_setIntegral_abs_of_sq hμΩ
      (F := fun k y ↦ ‖rgrad (E := 𝔼 (m + 1)) (φ₀ k) y - rgrad (E := 𝔼 (m + 1)) w y‖) hi2 hl2
  have hμa0 : 0 ≤ μ.real Ba := measureReal_nonneg
  have hstep : ∀ k, μ.real Ba * ∫ y in Ω, |w y| ∂μ ≤
      Cp * ∫ y in Ω, ‖rgrad (E := 𝔼 (m + 1)) w y‖ ∂μ +
        (Cp * ∫ y in Ω, |‖rgrad (E := 𝔼 (m + 1)) (φ₀ k) y - rgrad (E := 𝔼 (m + 1)) w y‖| ∂μ +
          μ.real Ba * ∫ y in Ω, |φ₀ k y - w y| ∂μ) := by
    intro k
    have hT := htest _ (hφt k)
    obtain ⟨Kφ, hKφ⟩ := exists_lipschitzWith_of_contMDiff (hφt k).1 (hφt k).2.1
    have hφI : IntegrableOn (fun y ↦ |φ₀ k y|) Ω μ :=
      ((hφt k).1.continuous.integrable_of_hasCompactSupport (hφt k).2.1).abs.integrableOn
    have hdI : IntegrableOn (fun y ↦ |φ₀ k y - w y|) Ω μ :=
      (integrableOn_of_sq hμΩ (((hφt k).1.continuous.aestronglyMeasurable).sub
        (hwc.aestronglyMeasurable hΩm)) (hi1 k)).abs
    have hgφI : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 (m + 1)) (φ₀ k) y‖) Ω μ :=
      integrableOn_of_sq hμΩ (aestronglyMeasurable_norm_rgrad _)
        (integrable_norm_rgrad_sq_of_lipschitzWith hμ hKφ (hφt k).2.1).integrableOn
    have hgdI : IntegrableOn (fun y ↦
        |‖rgrad (E := 𝔼 (m + 1)) (φ₀ k) y - rgrad (E := 𝔼 (m + 1)) w y‖|) Ω μ :=
      (integrableOn_of_sq hμΩ (aestronglyMeasurable_norm_rgrad_sub _ _) (hi2 k)).abs
    have h1 : ∫ y in Ω, |w y| ∂μ ≤ ∫ y in Ω, |φ₀ k y| ∂μ + ∫ y in Ω, |φ₀ k y - w y| ∂μ := by
      rw [← integral_add hφI hdI]
      refine setIntegral_mono_on hwI.abs (hφI.add hdI) hΩm fun y _ ↦ ?_
      have := abs_add_le (φ₀ k y) (w y - φ₀ k y)
      rw [add_sub_cancel, abs_sub_comm] at this
      exact this
    have h2 : ∫ y in Ω, ‖rgrad (E := 𝔼 (m + 1)) (φ₀ k) y‖ ∂μ ≤
        ∫ y in Ω, ‖rgrad (E := 𝔼 (m + 1)) w y‖ ∂μ + ∫ y in Ω,
          |‖rgrad (E := 𝔼 (m + 1)) (φ₀ k) y - rgrad (E := 𝔼 (m + 1)) w y‖| ∂μ := by
      rw [← integral_add hgwI hgdI]
      refine setIntegral_mono_on hgφI (hgwI.add hgdI) hΩm fun y _ ↦ ?_
      have := norm_add_le (rgrad (E := 𝔼 (m + 1)) w y)
        (rgrad (E := 𝔼 (m + 1)) (φ₀ k) y - rgrad (E := 𝔼 (m + 1)) w y)
      rw [add_sub_cancel] at this
      rw [abs_norm]
      exact this
    have h3 := mul_le_mul_of_nonneg_left h1 hμa0
    have h4 := mul_le_mul_of_nonneg_left h2 hCp0
    nlinarith
  have hlim : Tendsto (fun k ↦ Cp * ∫ y in Ω, ‖rgrad (E := 𝔼 (m + 1)) w y‖ ∂μ +
      (Cp * ∫ y in Ω, |‖rgrad (E := 𝔼 (m + 1)) (φ₀ k) y - rgrad (E := 𝔼 (m + 1)) w y‖| ∂μ +
        μ.real Ba * ∫ y in Ω, |φ₀ k y - w y| ∂μ)) atTop
      (𝓝 (Cp * ∫ y in Ω, ‖rgrad (E := 𝔼 (m + 1)) w y‖ ∂μ + (Cp * 0 + μ.real Ba * 0))) :=
    tendsto_const_nhds.add ((he.const_mul Cp).add (hf.const_mul _))
  have := ge_of_tendsto' hlim hstep
  simpa using this

end RicciGeometry
