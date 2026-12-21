module

public import RicciGeometry.Cone.AnnulusPoincare
public import IntermediateCurvature.Analysis.LipCalculus

/-!
# Proposition 18.8: the integral estimates (γ), (b) and the a.e. gradient calculus of `d_p²`

Lecture notes, proof of Proposition 18.8, pp. 124–125.

* `ae_norm_rgrad_distFn_sq` — `d_p` is differentiable and `|∇d_p²| = 2 d_p` a.e.;
* `ae_rgrad_sub_distFn_sq` — `∇(h − d_p²) = ∇h − ∇d_p²` a.e. on an open set where `h` is smooth;
* `setIntegral_abs_norm_rgrad_sq_sub_le` — (b) on a set `S` (p. 125): with `|∇h| ≤ G`, `d_p ≤ R`
  on `S`, `∫_S ||∇h|² − 4h| ≤ (G + 2R) ∫_S |∇h − ∇d_p²| + 4 ∫_S |h − d_p²|`;
* `annulus_L1_bound` — (γ) (p. 124, "Poincaré inequality and (c)"), in the `L¹` form consumed by
  Lemma 18.9: for the annulus problem with smoothed data `g` (`|g − d_p²| ≤ η`,
  `∫ |∇g − ∇d_p²|² ≤ η`) and `∫ |∇h − ∇d_p²|² ≤ e`:
  `|B_a| (∫_Ω |h − d_p²| − η |Ω|) ≤ S(m, −δb²) b (2|B_b|) (√e + √η)(1 + |Ω|)/2`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter Function
open scoped ENNReal NNReal Manifold ContDiff Real Topology RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- `d_p` is differentiable and `|∇d_p²| = 2 d_p` almost everywhere (`n ≥ 1`). -/
theorem ae_norm_rgrad_distFn_sq (hn : 0 < n) (hμ : IsRiemannianVolume n M μ) (p : M) :
    ∀ᵐ y ∂μ, MDiffAt (distFn p) y ∧
      ‖rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y‖ = 2 * distFn p y := by
  filter_upwards [ae_norm_rgrad_distFn hn hμ p,
    ae_mdifferentiableAt_of_lipschitzWith hμ (lipschitzWith_distFn p)] with y h1 hd
  refine ⟨hd, ?_⟩
  have e := rgrad_comp (E := 𝔼 n) (h := fun t : ℝ ↦ t ^ 2) (g := distFn p) (y := y)
    (differentiableAt_pow 2) hd
  have hder : deriv (fun t : ℝ ↦ t ^ 2) (distFn p y) = 2 * distFn p y := by simp
  rw [e, hder, norm_smul, h1, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg zero_le_two (distFn_nonneg p y))]

/-- `∇(h − d_p²) = ∇h − ∇d_p²` almost everywhere on an open set where `h` is `C¹`. -/
theorem ae_rgrad_sub_distFn_sq (hn : 0 < n) (hμ : IsRiemannianVolume n M μ) (p : M)
    {h : M → ℝ} {O : Set M} (hO : IsOpen O) (hh : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 1 h O) :
    ∀ᵐ y ∂μ, y ∈ O → rgrad (E := 𝔼 n) (fun z ↦ h z - distFn p z ^ 2) y =
      rgrad (E := 𝔼 n) h y - rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y := by
  filter_upwards [ae_norm_rgrad_distFn_sq hn hμ p] with y hy hyO
  have hhd : MDiffAt h y := ((hh y hyO).contMDiffAt (hO.mem_nhds hyO)).mdifferentiableAt
    one_ne_zero
  have hd2 : MDiffAt (fun z ↦ distFn p z ^ 2) y :=
    (differentiableAt_pow 2).comp_mdifferentiableAt hy.1
  exact PDE.rgrad_sub hhd hd2

/-- **(b) on a set** (p. 125): `∫_S ||∇h|² − 4h| ≤ (G + 2R) ∫_S |∇h − ∇d_p²| + 4 ∫_S |h − d_p²|`
when `|∇h| ≤ G` and `d_p ≤ R` on `S`. -/
theorem setIntegral_abs_norm_rgrad_sq_sub_le (hn : 0 < n) (hμ : IsRiemannianVolume n M μ)
    (p : M) {h : M → ℝ} {S : Set M} (hS : MeasurableSet S) (hhS : ContinuousOn h S) {G R : ℝ}
    (hG : ∀ y ∈ S, ‖rgrad (E := 𝔼 n) h y‖ ≤ G) (hR : ∀ y ∈ S, distFn p y ≤ R)
    (i1 : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) h y -
      rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y‖) S μ)
    (i2 : IntegrableOn (fun y ↦ |h y - distFn p y ^ 2|) S μ) :
    IntegrableOn (fun y ↦ |‖rgrad (E := 𝔼 n) h y‖ ^ 2 - 4 * h y|) S μ ∧
      ∫ y in S, |‖rgrad (E := 𝔼 n) h y‖ ^ 2 - 4 * h y| ∂μ ≤
        (G + 2 * R) * ∫ y in S, ‖rgrad (E := 𝔼 n) h y -
          rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y‖ ∂μ +
        4 * ∫ y in S, |h y - distFn p y ^ 2| ∂μ := by
  have hpt : ∀ᵐ y ∂(μ.restrict S), |‖rgrad (E := 𝔼 n) h y‖ ^ 2 - 4 * h y| ≤
      (G + 2 * R) * ‖rgrad (E := 𝔼 n) h y - rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y‖ +
        4 * |h y - distFn p y ^ 2| := by
    filter_upwards [ae_restrict_of_ae (ae_norm_rgrad_distFn_sq hn hμ p), ae_restrict_mem hS]
      with y hy hyS
    set u := rgrad (E := 𝔼 n) h y
    set v := rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y
    have hv : ‖v‖ = 2 * distFn p y := hy.2
    have e : ‖u‖ ^ 2 - 4 * h y = (‖u‖ - ‖v‖) * (‖u‖ + ‖v‖) + 4 * (distFn p y ^ 2 - h y) := by
      rw [hv]; ring
    have h1 : |‖u‖ - ‖v‖| ≤ ‖u - v‖ := abs_norm_sub_norm_le u v
    have h2 : ‖u‖ + ‖v‖ ≤ G + 2 * R := by
      rw [hv]; linarith [hG y hyS, hR y hyS]
    have h3 : 0 ≤ ‖u‖ + ‖v‖ := by positivity
    rw [e]
    calc |(‖u‖ - ‖v‖) * (‖u‖ + ‖v‖) + 4 * (distFn p y ^ 2 - h y)|
        ≤ |(‖u‖ - ‖v‖) * (‖u‖ + ‖v‖)| + |4 * (distFn p y ^ 2 - h y)| := abs_add_le _ _
      _ = |‖u‖ - ‖v‖| * (‖u‖ + ‖v‖) + 4 * |h y - distFn p y ^ 2| := by
          rw [abs_mul, abs_of_nonneg h3, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
            abs_sub_comm (distFn p y ^ 2) (h y)]
      _ ≤ ‖u - v‖ * (G + 2 * R) + 4 * |h y - distFn p y ^ 2| := by
          have := (mul_le_mul_of_nonneg_right h1 h3).trans
            (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
          linarith
      _ = _ := by ring
  have ib : IntegrableOn (fun y ↦ (G + 2 * R) * ‖rgrad (E := 𝔼 n) h y -
      rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y‖ + 4 * |h y - distFn p y ^ 2|) S μ :=
    (i1.const_mul _).add (i2.const_mul _)
  have hm : AEStronglyMeasurable (fun y ↦ |‖rgrad (E := 𝔼 n) h y‖ ^ 2 - 4 * h y|)
      (μ.restrict S) :=
    (((aestronglyMeasurable_norm_rgrad h).pow 2).sub
      ((hhS.aestronglyMeasurable hS).const_mul 4)).norm.congr
      (Eventually.of_forall fun y ↦ Real.norm_eq_abs _)
  have iL : IntegrableOn (fun y ↦ |‖rgrad (E := 𝔼 n) h y‖ ^ 2 - 4 * h y|) S μ :=
    Integrable.mono' ib hm (hpt.mono fun y hy ↦ by rwa [Real.norm_eq_abs, abs_abs])
  refine ⟨iL, ?_⟩
  calc ∫ y in S, |‖rgrad (E := 𝔼 n) h y‖ ^ 2 - 4 * h y| ∂μ
      ≤ ∫ y in S, ((G + 2 * R) * ‖rgrad (E := 𝔼 n) h y -
          rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y‖ + 4 * |h y - distFn p y ^ 2|) ∂μ :=
        integral_mono_ae iL ib hpt
    _ = _ := by rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul,
        integral_const_mul]

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **(γ)** (p. 124), `L¹` form: Poincaré on the annulus applied to `h − g ∈ H¹₀(Ω)`, with the
energy bound `∫_Ω |∇h − ∇d_p²|² ≤ e` and the smoothed data `g`. -/
theorem annulus_L1_bound (hμ : IsRiemannianVolume (m + 1) M μ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hRic : RicciGE (m + 1) M (m * (-δ))) (p : M) {a b η e : ℝ} (ha : 0 < a) (hab : a < b)
    (hη : 0 < η) (he : 0 < e) {g h : M → ℝ} (hg : ContMDiff 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ g)
    (hgd : ∀ y, distFn p y ≤ b → |g y - distFn p y ^ 2| ≤ η)
    (hgi : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 (m + 1)) g y -
      rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖ ^ 2) (openAnnulus p a b) μ)
    (hgη : ∫ y in openAnnulus p a b, ‖rgrad (E := 𝔼 (m + 1)) g y -
      rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖ ^ 2 ∂μ ≤ η)
    (hh : ContMDiffOn 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ h (openAnnulus p a b))
    (hH : PDE.IsH10Limit (n := m + 1) μ (openAnnulus p a b) (h - g))
    (hhi : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 (m + 1)) h y -
      rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖ ^ 2) (openAnnulus p a b) μ)
    (hen : ∫ y in openAnnulus p a b, ‖rgrad (E := 𝔼 (m + 1)) h y -
      rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖ ^ 2 ∂μ ≤ e) :
    IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 (m + 1)) h y -
      rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖) (openAnnulus p a b) μ ∧
    ∫ y in openAnnulus p a b, ‖rgrad (E := 𝔼 (m + 1)) h y -
      rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖ ∂μ ≤
        √e * (1 + μ.real (openAnnulus p a b)) / 2 ∧
    IntegrableOn (fun y ↦ |h y - distFn p y ^ 2|) (openAnnulus p a b) μ ∧
    μ.real (eball p (ENNReal.ofReal a)) *
      (∫ y in openAnnulus p a b, |h y - distFn p y ^ 2| ∂μ - η * μ.real (openAnnulus p a b)) ≤
      segConst m (-δ * b ^ 2) * b * (2 * μ.real (eball p (ENNReal.ofReal b))) *
        ((√e + √η) * (1 + μ.real (openAnnulus p a b)) / 2) := by
  have hb : 0 < b := ha.trans hab
  set Ω := openAnnulus p a b with hΩdef
  have hΩo : IsOpen Ω := isOpen_openAnnulus p a b
  have hΩm : MeasurableSet Ω := hΩo.measurableSet
  have hΩc : IsCompact (closure Ω) := isCompact_closure_openAnnulus (m + 1) p a hb.le
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hμΩ : μ Ω < ⊤ := (measure_mono subset_closure).trans_lt hΩc.measure_lt_top
  set w : M → ℝ := h - g with hw
  have hwc : ContinuousOn w Ω := hh.continuousOn.sub hg.continuous.continuousOn
  have hP := annulus_poincare hμ (κ := -δ) (by linarith) hRic p ha hab hwc hH
  -- `L¹` bounds of the gradient differences
  have i1 : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 (m + 1)) h y -
      rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖) Ω μ :=
    integrableOn_of_sq hμΩ (aestronglyMeasurable_norm_rgrad_sub _ _) hhi
  have i2 : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 (m + 1)) g y -
      rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖) Ω μ :=
    integrableOn_of_sq hμΩ (aestronglyMeasurable_norm_rgrad_sub _ _) hgi
  have b1 : ∫ y in Ω, ‖rgrad (E := 𝔼 (m + 1)) h y -
      rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖ ∂μ ≤ √e * (1 + μ.real Ω) / 2 := by
    have := setIntegral_abs_le_of_sq hμΩ hhi he hen
    simpa only [abs_norm] using this
  have b2 : ∫ y in Ω, ‖rgrad (E := 𝔼 (m + 1)) g y -
      rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖ ∂μ ≤ √η * (1 + μ.real Ω) / 2 := by
    have := setIntegral_abs_le_of_sq hμΩ hgi hη hgη
    simpa only [abs_norm] using this
  -- `∫_Ω |∇w| ≤ ∫_Ω |∇h − ∇d²| + ∫_Ω |∇g − ∇d²|`
  have hgw : ∀ y ∈ Ω, ‖rgrad (E := 𝔼 (m + 1)) w y‖ ≤
      ‖rgrad (E := 𝔼 (m + 1)) h y - rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖ +
      ‖rgrad (E := 𝔼 (m + 1)) g y - rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖ := by
    intro y hy
    have hhd : MDiffAt h y := ((hh y hy).contMDiffAt (hΩo.mem_nhds hy)).mdifferentiableAt
      (by simp)
    have hgd' : MDiffAt g y := (hg y).mdifferentiableAt (by simp)
    rw [hw, PDE.rgrad_sub hhd hgd']
    have e1 : rgrad (E := 𝔼 (m + 1)) h y - rgrad (E := 𝔼 (m + 1)) g y =
        (rgrad (E := 𝔼 (m + 1)) h y - rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y) -
        (rgrad (E := 𝔼 (m + 1)) g y - rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y) := by
      abel
    rw [e1]
    exact norm_sub_le _ _
  have iw : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 (m + 1)) w y‖) Ω μ :=
    Integrable.mono' (i1.add i2) (aestronglyMeasurable_norm_rgrad w)
      ((ae_restrict_iff' hΩm).2 (Eventually.of_forall fun y hy ↦ by
        rw [Real.norm_eq_abs, abs_norm]; exact hgw y hy))
  have bw : ∫ y in Ω, ‖rgrad (E := 𝔼 (m + 1)) w y‖ ∂μ ≤
      √e * (1 + μ.real Ω) / 2 + √η * (1 + μ.real Ω) / 2 := by
    calc ∫ y in Ω, ‖rgrad (E := 𝔼 (m + 1)) w y‖ ∂μ
        ≤ ∫ y in Ω, (‖rgrad (E := 𝔼 (m + 1)) h y -
            rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖ +
          ‖rgrad (E := 𝔼 (m + 1)) g y -
            rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖) ∂μ :=
          setIntegral_mono_on iw (i1.add i2) hΩm hgw
      _ = _ := integral_add i1 i2
      _ ≤ _ := add_le_add b1 b2
  -- `∫_Ω |h − d²| ≤ ∫_Ω |w| + η |Ω|`
  have iwa : IntegrableOn w Ω μ := (PDE.IsH10Limit.integrableOn hμ hΩo hΩc hwc hH).2
  have hdc : Continuous fun y ↦ distFn p y ^ 2 := (continuous_distFn p).pow 2
  have hptd : ∀ y ∈ Ω, |h y - distFn p y ^ 2| ≤ |w y| + η := fun y hy ↦ by
    have := hgd y hy.2.le
    have e2 : h y - distFn p y ^ 2 = w y + (g y - distFn p y ^ 2) := by
      simp only [hw, Pi.sub_apply]; ring
    rw [e2]
    exact (abs_add_le _ _).trans (by linarith)
  have iwη : IntegrableOn (fun y ↦ |w y| + η) Ω μ :=
    iwa.abs.add (integrableOn_const (C := η) hμΩ.ne)
  have iD : IntegrableOn (fun y ↦ |h y - distFn p y ^ 2|) Ω μ :=
    Integrable.mono' iwη
      ((hh.continuousOn.sub hdc.continuousOn).aestronglyMeasurable hΩm).norm
      ((ae_restrict_iff' hΩm).2 (Eventually.of_forall fun y hy ↦ by
        rw [Real.norm_eq_abs, abs_abs]; exact hptd y hy))
  have bd : ∫ y in Ω, |h y - distFn p y ^ 2| ∂μ ≤ ∫ y in Ω, |w y| ∂μ + η * μ.real Ω := by
    calc ∫ y in Ω, |h y - distFn p y ^ 2| ∂μ ≤ ∫ y in Ω, (|w y| + η) ∂μ :=
          setIntegral_mono_on iD iwη hΩm hptd
      _ = _ := by
          rw [integral_add iwa.abs (integrableOn_const (C := η) hμΩ.ne), setIntegral_const, smul_eq_mul,
            mul_comm]
  refine ⟨i1, b1, iD, ?_⟩
  have hBa : 0 ≤ μ.real (eball p (ENNReal.ofReal a)) := measureReal_nonneg
  have hS0 : 0 ≤ segConst m (-δ * b ^ 2) * b * (2 * μ.real (eball p (ENNReal.ofReal b))) := by
    have := segConst_pos m (-δ * b ^ 2)
    have : 0 ≤ μ.real (eball p (ENNReal.ofReal b)) := measureReal_nonneg
    positivity
  have k1 : μ.real (eball p (ENNReal.ofReal a)) *
      (∫ y in Ω, |h y - distFn p y ^ 2| ∂μ - η * μ.real Ω) ≤
      μ.real (eball p (ENNReal.ofReal a)) * ∫ y in Ω, |w y| ∂μ :=
    mul_le_mul_of_nonneg_left (by linarith) hBa
  have k2 := mul_le_mul_of_nonneg_left bw hS0
  calc _ ≤ _ := k1
    _ ≤ _ := hP
    _ ≤ _ := k2
    _ = _ := by ring

end RicciGeometry
