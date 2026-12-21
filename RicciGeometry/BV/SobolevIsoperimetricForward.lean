module

public import RicciGeometry.Analysis.SobolevDensity
public import RicciGeometry.BV.RelativeIsoperimetricAux

/-!
# Exercise 15.11, direction "Sobolev ⇒ isoperimetric"

If `(∫ |f|^{n/(n-1)})^{(n-1)/n} ≤ C ∫ |∇f|` for all `f ∈ C_c^∞(M)`, then
`P(E) ≥ C⁻¹ |E|^{(n-1)/n}` for every set `E ⋐ M` of finite perimeter (`isoperimetric_of_sobolev`).
No curvature and no completeness (only connectedness).

Proof (as for Corollary 15.10, with a smooth cutoff): `ψ` smooth, `ψ = 1` near `closure E`,
supported in a compact `S`; for a Definition 6.8 approximant `u` of `χ_E` with `∫|∇u| < T`, `ramp ∘ u` is
locally Lipschitz and `w = ψ · ramp(u)` is Lipschitz with compact support. The density lemma
(`sobolev_density`) transfers the Sobolev inequality to `w`; the a.e. product rule gives
`∫|∇w| ≤ T + L δ` with `δ = ∫_S |ramp(u) - χ_E|`, and `|E| ≤ ∫|w|^q + q δ`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace RicciGeometry

/-- A measurable function bounded by `c` and vanishing outside a set of finite measure is integrable. -/
theorem integrable_of_bound_of_zero_off {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}
    (hSm : MeasurableSet S) (hS : μ S ≠ ⊤) {F : X → ℝ} (hm : AEStronglyMeasurable F μ) {c : ℝ}
    (hb : ∀ x, ‖F x‖ ≤ c) (hz : ∀ x ∉ S, F x = 0) : Integrable F μ := by
  have h : Integrable (S.indicator fun _ ↦ c) μ :=
    (integrable_indicator_iff hSm).2 (integrableOn_const hS)
  refine h.mono' hm (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ S
  · simpa [hx] using hb x
  · simp [hx, hz x hx]

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]

/-- One approximant in the proof of `isoperimetric_of_sobolev`: for `E ⊆ S` measurable with a smooth
cutoff `ψ` (`ψ = 1` on `closure E`, `ψ = 0` off the compact `S`, `‖∇ψ‖ ≤ L`) and `u` locally Lipschitz
with `∫|∇u| < T`, with `δ = ∫_S |ramp ∘ u - χ_E|`:
`|E| ≤ (C (T + L δ))^q + q δ`. -/
theorem isoperimetric_step_of_sobolev (hn : 2 ≤ n) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {C : ℝ} (hC : 0 < C)
    (hsob : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
        (∫ x, |f x| ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ) ^ (((n : ℝ) - 1) / n) ≤
          C * ∫ x, ‖rgrad (E := 𝔼 n) f x‖ ∂μ)
    {E S : Set M} (hEm : MeasurableSet E) (hS : IsCompact S) (hES : E ⊆ S) {ψ : M → ℝ} {Kψ : ℝ≥0}
    (hψ : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ ψ) (hψL : LipschitzWith Kψ ψ) (hψ0 : ∀ x ∉ S, ψ x = 0)
    (hψI : ∀ x, ψ x ∈ Icc (0 : ℝ) 1) (hψ1 : ∀ x ∈ closure E, ψ x = 1)
    (hgψ1 : ∀ x ∈ closure E, rgrad (E := 𝔼 n) ψ x = 0) (hgψ0 : ∀ x ∉ S, rgrad (E := 𝔼 n) ψ x = 0)
    {L : ℝ} (hL : ∀ x, ‖rgrad (E := 𝔼 n) ψ x‖ ≤ L) {u : M → ℝ} (hu : LocallyLipschitzOn univ u)
    {T : ℝ} (hT : ∫⁻ x, ENNReal.ofReal ‖rgrad (E := 𝔼 n) u x‖ ∂μ < ENNReal.ofReal T)
    (hEfin : μ E ≠ ⊤) :
    μ.real E ≤ (C * (T + L * ∫ x in S, ‖ramp 1 0 (u x) - E.indicator (1 : M → ℝ) x‖ ∂μ)) ^
        ((n : ℝ) / ((n : ℝ) - 1)) +
      (n : ℝ) / ((n : ℝ) - 1) * ∫ x in S, ‖ramp 1 0 (u x) - E.indicator (1 : M → ℝ) x‖ ∂μ := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have hlf : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hq : (1 : ℝ) ≤ (n : ℝ) / ((n : ℝ) - 1) := one_le_hedbergExp hn
  have hq0 : 0 < (n : ℝ) / ((n : ℝ) - 1) := by linarith
  set q := (n : ℝ) / ((n : ℝ) - 1) with hqd
  set r := ((n : ℝ) - 1) / n with hrd
  have hr0 : 0 ≤ r := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_nonneg (by linarith) (by linarith)
  have hrq : r * q = 1 := by
    have : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [hrd, hqd]; field_simp
  have hSm : MeasurableSet S := hS.measurableSet
  have hSfin : μ S ≠ ⊤ := hS.measure_lt_top.ne
  set χ : M → ℝ := E.indicator (1 : M → ℝ) with hχ
  set v : M → ℝ := fun x ↦ ramp 1 0 (u x) with hvd
  set w : M → ℝ := fun x ↦ ψ x * v x with hwd
  have hχ0 : ∀ x, 0 ≤ χ x := fun x ↦ by by_cases h : x ∈ E <;> simp [hχ, h]
  have hχ1 : ∀ x, χ x ≤ 1 := fun x ↦ by by_cases h : x ∈ E <;> simp [hχ, h]
  have hχm : Measurable χ := measurable_one.indicator hEm
  have hχS : ∀ x ∉ S, χ x = 0 := fun x hx ↦ Set.indicator_of_notMem (fun h ↦ hx (hES h)) _
  have hv_loc : LocallyLipschitzOn univ v := locallyLipschitzOn_ramp_comp one_pos 0 hu
  have hv0 : ∀ x, 0 ≤ v x := fun x ↦ ramp_nonneg _ _ _
  have hv1 : ∀ x, v x ≤ 1 := fun x ↦ ramp_le_one _ _ _
  have hvc : Continuous v := continuousOn_univ.1 hv_loc.continuousOn
  have hw_loc : LocallyLipschitzOn univ w :=
    locallyLipschitzOn_mul_of_bounded (a := 1) (b := 1) hψL
      (fun x ↦ by rw [abs_of_nonneg (hψI x).1]; exact (hψI x).2) hv_loc
      (fun x ↦ by rw [abs_of_nonneg (hv0 x)]; exact hv1 x)
  have hwc : Continuous w := continuousOn_univ.1 hw_loc.continuousOn
  have hwS : ∀ x ∉ S, w x = 0 := fun x hx ↦ by simp [hwd, hψ0 x hx]
  have hwcs : HasCompactSupport w := HasCompactSupport.intro hS hwS
  have hw0 : ∀ x, 0 ≤ w x := fun x ↦ mul_nonneg (hψI x).1 (hv0 x)
  have hw1 : ∀ x, w x ≤ 1 := fun x ↦ by
    have := (hψI x).2; have := (hψI x).1; have := hv1 x; have := hv0 x
    nlinarith
  obtain ⟨Kw, hKw⟩ := exists_lipschitzWith_of_locallyLipschitzOn_of_hasCompactSupport hw_loc hwcs
  -- the Sobolev inequality for `w`
  have hsobw : (∫ x, |w x| ^ q ∂μ) ^ r ≤ C * ∫ x, ‖rgrad (E := 𝔼 n) w x‖ ∂μ := by
    have := sobolev_density (A := C) (B := 0) hμ hq0 hr0
      (fun g hg hgc ↦ by simpa using hsob g hg hgc) hKw hwcs
    simpa using this
  -- the function `b = ‖v - χ‖`
  set b : M → ℝ := fun x ↦ ‖v x - χ x‖ with hbd_def
  have hb1 : ∀ x, ‖b x‖ ≤ 1 := fun x ↦ by
    have e : ‖b x‖ = |v x - χ x| := by simp [hbd_def]
    rw [e, abs_le]
    have := hv0 x; have := hv1 x; have := hχ0 x; have := hχ1 x
    constructor <;> linarith
  have hbm : AEStronglyMeasurable b (μ.restrict S) :=
    (hvc.aestronglyMeasurable.sub hχm.aestronglyMeasurable).norm
  haveI : IsFiniteMeasure (μ.restrict S) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hSfin.lt_top⟩
  have hbi : IntegrableOn b S μ :=
    Integrable.of_bound (μ := μ.restrict S) (C := 1) hbm
      (ae_of_all _ hb1)
  set δ := ∫ x in S, b x ∂μ with hδ
  have hδ0 : 0 ≤ δ := setIntegral_nonneg hSm fun x _ ↦ norm_nonneg _
  have hbind : Integrable (S.indicator b) μ := hbi.integrable_indicator hSm
  -- gradient of `u`
  have hT0 : 0 < T := by
    have : 0 < ENNReal.ofReal T := lt_of_le_of_lt zero_le hT
    exact ENNReal.ofReal_pos.1 this
  have hga : Integrable (fun x ↦ ‖rgrad (E := 𝔼 n) u x‖) μ :=
    ⟨aestronglyMeasurable_norm_rgrad _, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun x ↦ norm_nonneg _)).2 (hT.trans ENNReal.ofReal_lt_top)⟩
  have hgu : ∫ x, ‖rgrad (E := 𝔼 n) u x‖ ∂μ ≤ T := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hga
      (Eventually.of_forall fun x ↦ norm_nonneg _)
    have := hT.le
    rw [← h1, ENNReal.ofReal_le_ofReal_iff hT0.le] at this
    exact this
  -- a.e. gradient bound for `w`
  set g : M → ℝ := fun x ↦ ‖rgrad (E := 𝔼 n) u x‖ + L * S.indicator b x with hg
  have hgi : Integrable g μ := hga.add (hbind.const_mul _)
  have hpsi : ∀ x, v x * ‖rgrad (E := 𝔼 n) ψ x‖ ≤ L * S.indicator b x := fun x ↦ by
    have hnn : 0 ≤ L * S.indicator b x := by
      have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL (Classical.arbitrary M))
      exact mul_nonneg hL0 (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
    by_cases hxE : x ∈ closure E
    · rw [hgψ1 x hxE, norm_zero, mul_zero]; exact hnn
    · by_cases hxS : x ∈ S
      · have hxE' : x ∉ E := fun h ↦ hxE (subset_closure h)
        rw [Set.indicator_of_mem hxS]
        simp only [hbd_def, hχ, Set.indicator_of_notMem hxE', sub_zero, Real.norm_eq_abs,
          abs_of_nonneg (hv0 x)]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hL x) (hv0 x)
      · rw [hgψ0 x hxS, norm_zero, mul_zero]; exact hnn
  have hae : ∀ᵐ x ∂μ, ‖rgrad (E := 𝔼 n) w x‖ ≤ g x := by
    have h1 := ae_norm_rgrad_mul_le hμ isOpen_univ hψL hv_loc
    have h2 := ae_mdifferentiableAt_of_locallyLipschitzOn hμ isOpen_univ hu
    rw [Measure.restrict_univ] at h1 h2
    filter_upwards [h1, h2] with x hx1 hx2
    have hc : ContinuousAt u x := hu.continuousOn.continuousAt Filter.univ_mem
    have hr := norm_rgrad_ramp_le (n := n) one_pos 0 hc hx2
    have hvr : ‖rgrad (E := 𝔼 n) v x‖ ≤ ‖rgrad (E := 𝔼 n) u x‖ := by
      refine hr.trans ?_
      split_ifs
      · simp
      · exact norm_nonneg _
    have hφ : |ψ x| ≤ 1 := by rw [abs_of_nonneg (hψI x).1]; exact (hψI x).2
    have h3 := hpsi x
    have hvabs : |v x| = v x := abs_of_nonneg (hv0 x)
    refine hx1.trans ?_
    rw [hvabs]
    have : |ψ x| * ‖rgrad (E := 𝔼 n) v x‖ ≤ ‖rgrad (E := 𝔼 n) u x‖ :=
      calc _ ≤ 1 * ‖rgrad (E := 𝔼 n) v x‖ := mul_le_mul_of_nonneg_right hφ (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hvr
    simp only [hg]
    linarith
  have hwgi : Integrable (fun x ↦ ‖rgrad (E := 𝔼 n) w x‖) μ :=
    Integrable.mono' hgi (aestronglyMeasurable_norm_rgrad _)
      (hae.mono fun x hx ↦ by rwa [norm_norm])
  have hG : ∫ x, ‖rgrad (E := 𝔼 n) w x‖ ∂μ ≤ T + L * δ := by
    calc ∫ x, ‖rgrad (E := 𝔼 n) w x‖ ∂μ ≤ ∫ x, g x ∂μ := integral_mono_ae hwgi hgi hae
      _ = ∫ x, ‖rgrad (E := 𝔼 n) u x‖ ∂μ + L * ∫ x, S.indicator b x ∂μ := by
          rw [hg]; rw [integral_add hga (hbind.const_mul _), integral_const_mul]
      _ ≤ T + L * δ := by
          rw [integral_indicator hSm]
          have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL (Classical.arbitrary M))
          nlinarith
  -- the bound `I ≤ (C (T + L δ))^q`
  set I := ∫ x, |w x| ^ q ∂μ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hI' : I ≤ (C * (T + L * δ)) ^ q := by
    have hY : I ^ r ≤ C * (T + L * δ) := hsobw.trans (mul_le_mul_of_nonneg_left hG hC.le)
    have := Real.rpow_le_rpow (Real.rpow_nonneg hI0 _) hY hq0.le
    rwa [← Real.rpow_mul hI0, hrq, Real.rpow_one] at this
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
  have hwχ : Integrable (fun x ↦ ‖w x - χ x‖) μ :=
    integrable_of_bound_of_zero_off hSm hSfin
      (hwc.aestronglyMeasurable.sub hχm.aestronglyMeasurable).norm (c := 1)
      (fun x ↦ by
        have : ‖w x - χ x‖ = |w x - χ x| := Real.norm_eq_abs _
        rw [norm_norm, this, abs_le]
        have := hw0 x; have := hw1 x; have := hχ0 x; have := hχ1 x
        constructor <;> linarith)
      (fun x hx ↦ by simp [hwS x hx, hχS x hx])
  have hwi_q : Integrable (fun x ↦ |w x| ^ q) μ :=
    integrable_of_bound_of_zero_off hSm hSfin
      (hwc.abs.rpow_const fun _ ↦ Or.inr hq0.le).aestronglyMeasurable (c := 1)
      (fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        calc |w x| ^ q ≤ 1 ^ q := Real.rpow_le_rpow (abs_nonneg _) (by
              rw [abs_of_nonneg (hw0 x)]; exact hw1 x) hq0.le
          _ = 1 := Real.one_rpow _)
      (fun x hx ↦ by simp [hwS x hx, Real.zero_rpow hq0.ne'])
  have hχi : Integrable χ μ :=
    integrable_of_bound_of_zero_off hSm hSfin hχm.aestronglyMeasurable (c := 1)
      (fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hχ0 x)]; exact hχ1 x) hχS
  have hint_chi : ∫ x, χ x ∂μ = μ.real E := integral_indicator_one hEm
  have hdiff : ∫ x, ‖w x - χ x‖ ∂μ ≤ δ := by
    calc ∫ x, ‖w x - χ x‖ ∂μ ≤ ∫ x, S.indicator b x ∂μ := by
          refine integral_mono hwχ hbind fun x ↦ ?_
          by_cases hxE : x ∈ E
          · have h1 : ψ x = 1 := hψ1 x (subset_closure hxE)
            rw [Set.indicator_of_mem (hES hxE)]
            simp [hwd, h1, hbd_def]
          · have hxχ : χ x = 0 := Set.indicator_of_notMem hxE _
            by_cases hxS : x ∈ S
            · rw [Set.indicator_of_mem hxS]
              have e1 : ‖w x - χ x‖ = w x := by
                rw [hxχ, sub_zero, Real.norm_eq_abs, abs_of_nonneg (hw0 x)]
              have e2 : b x = v x := by
                simp only [hbd_def, hxχ, sub_zero, Real.norm_eq_abs, abs_of_nonneg (hv0 x)]
              rw [e1, e2]
              show ψ x * v x ≤ v x
              nlinarith [(hψI x).2, hv0 x]
            · rw [Set.indicator_of_notMem hxS]
              simp [hwS x hxS, hxχ]
      _ = δ := integral_indicator hSm
  have hlow : μ.real E ≤ I + q * δ := by
    rw [← hint_chi]
    calc ∫ x, χ x ∂μ ≤ ∫ x, (|w x| ^ q + q * ‖w x - χ x‖) ∂μ :=
          integral_mono hχi (hwi_q.add (hwχ.const_mul q)) hpt
      _ = I + q * ∫ x, ‖w x - χ x‖ ∂μ := by
          rw [integral_add hwi_q (hwχ.const_mul q), integral_const_mul]
      _ ≤ I + q * δ := by nlinarith
  linarith

/-- **Exercise 15.11, "Sobolev ⇒ isoperimetric"** (`C̃ = C⁻¹`): if
`(∫ |f|^{n/(n-1)})^{(n-1)/n} ≤ C ∫ |∇f|` for all `f ∈ C_c^∞(M)` then
`C⁻¹ |E|^{(n-1)/n} ≤ P(E)` for every `E ⋐ M` of finite perimeter. -/
theorem isoperimetric_of_sobolev (hn : 2 ≤ n) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {C : ℝ} (hC : 0 < C)
    (hsob : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
        (∫ x, |f x| ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ) ^ (((n : ℝ) - 1) / n) ≤
          C * ∫ x, ‖rgrad (E := 𝔼 n) f x‖ ∂μ) :
    ∀ E : Set M, HasFinitePerimeter n μ E → IsCompact (closure E) →
        C⁻¹ * μ.real E ^ (((n : ℝ) - 1) / n) ≤ (perimeter n μ E).toReal := by
  intro E hE hEc
  classical
  have hlf : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  obtain ⟨hEm, hEfin, hPfin⟩ := hasFinitePerimeter_iff.1 hE
  have hq : (1 : ℝ) ≤ (n : ℝ) / ((n : ℝ) - 1) := one_le_hedbergExp hn
  have hq0 : 0 < (n : ℝ) / ((n : ℝ) - 1) := by linarith
  set q := (n : ℝ) / ((n : ℝ) - 1) with hqd
  set r := ((n : ℝ) - 1) / n with hrd
  have hr0 : 0 ≤ r := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_nonneg (by linarith) (by linarith)
  have hqr : q * r = 1 := by
    have : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [hrd, hqd]; field_simp
  obtain ⟨ψ, S, hS, hKS, hψ, hψ0, hψ1, hψI⟩ := exists_smooth_cutoff (n := n) hEc
  have hψc : HasCompactSupport ψ := HasCompactSupport.intro hS hψ0
  obtain ⟨L, hL0, hL⟩ := exists_bound_norm_rgrad hψ hψc
  obtain ⟨Kψ, hKψ⟩ := exists_lipschitzWith_of_contMDiff hψ hψc
  have hES : E ⊆ S := fun x hx ↦ interior_subset (hKS (subset_closure hx))
  have hψ1' : ∀ x ∈ closure E, ψ x = 1 := fun x hx ↦ hψ1.self_of_nhdsSet x hx
  have hgψ1 : ∀ x ∈ closure E, rgrad (E := 𝔼 n) ψ x = 0 := fun x hx ↦ by
    have hev := eventually_nhdsSet_iff_forall.1 hψ1 x hx
    rw [rgrad_congr (g := fun _ ↦ (1 : ℝ)) hev]; exact rgrad_const 1 x
  have hgψ0 : ∀ x ∉ S, rgrad (E := 𝔼 n) ψ x = 0 := fun x hx ↦ by
    have hev : ψ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hS.isClosed.isOpen_compl.mem_nhds hx) fun z hz ↦ hψ0 z hz
    rw [rgrad_congr hev]; exact rgrad_const 0 x
  set P := (perimeter n μ E).toReal with hPd
  set m := μ.real E with hmd
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  have hm0 : 0 ≤ m := measureReal_nonneg
  set χ : M → ℝ := E.indicator (1 : M → ℝ) with hχ
  have hχm : Measurable χ := measurable_one.indicator hEm
  have key : ∀ T : ℝ, P < T → m ≤ (C * T) ^ q := by
    intro T hT
    have hPT : perimeter n μ E < ENNReal.ofReal T := by
      rw [← ENNReal.ofReal_toReal hPfin.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hT
    obtain ⟨u, hu, hlt⟩ := exists_isLipApprox_lt (A := Set.univ) hPT
    simp only [Measure.restrict_univ] at hlt
    set δ : ℕ → ℝ := fun j ↦ ∫ x in S, ‖ramp 1 0 (u j x) - χ x‖ ∂μ with hδd
    have hvc : ∀ j, Continuous fun x ↦ ramp 1 0 (u j x) := fun j ↦
      continuousOn_univ.1 (locallyLipschitzOn_ramp_comp one_pos 0 (hu.1 j)).continuousOn
    have hδ : Tendsto δ atTop (𝓝 0) := by
      have h1 : Tendsto (fun j ↦ ∫⁻ x in S, ‖ramp 1 0 (u j x) - χ x‖ₑ ∂μ) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (hu.2 S (Set.subset_univ _) hS) (fun _ ↦ zero_le) fun j ↦ lintegral_mono fun x ↦ ?_
        have h := (lipschitzWith_ramp one_pos 0).dist_le_mul (u j x) (χ x)
        have hrampχ : ramp 1 0 (χ x) = χ x := by
          by_cases h : x ∈ E <;> simp [hχ, h, ramp]
        rw [hrampχ] at h
        simp only [inv_one, Real.toNNReal_one, NNReal.coe_one, one_mul, Real.dist_eq] at h
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using h)
      have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
      rw [ENNReal.toReal_zero] at h2
      refine h2.congr fun j ↦ ?_
      exact (integral_norm_eq_lintegral_enorm
        ((hvc j).aestronglyMeasurable.sub hχm.aestronglyMeasurable)).symm
    have hstep : ∀ j, m ≤ (C * (T + L * δ j)) ^ q + q * δ j := fun j ↦
      isoperimetric_step_of_sobolev hn hμ hC hsob hEm hS hES hψ hKψ hψ0 hψI hψ1' hgψ1 hgψ0 hL
        (hu.1 j) (hlt j) hEfin.ne
    have hlim : Tendsto (fun j ↦ (C * (T + L * δ j)) ^ q + q * δ j) atTop
        (𝓝 ((C * (T + L * 0)) ^ q + q * 0)) := by
      refine Tendsto.add ?_ (hδ.const_mul _)
      exact Tendsto.rpow_const (tendsto_const_nhds.mul
        (tendsto_const_nhds.add (hδ.const_mul _))) (Or.inr hq0.le)
    have := ge_of_tendsto hlim (Eventually.of_forall hstep)
    simpa using this
  have hmr : m ^ r ≤ C * P := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hεC : 0 < ε / C := div_pos hε hC
    have h1 := key (P + ε / C) (by linarith)
    have h2 := Real.rpow_le_rpow hm0 h1 hr0
    have h3 : 0 ≤ C * (P + ε / C) := mul_nonneg hC.le (add_nonneg hP0 hεC.le)
    rw [← Real.rpow_mul h3, hqr, Real.rpow_one] at h2
    calc m ^ r ≤ C * (P + ε / C) := h2
      _ = C * P + ε := by field_simp
  calc C⁻¹ * m ^ r ≤ C⁻¹ * (C * P) := mul_le_mul_of_nonneg_left hmr (inv_nonneg.2 hC.le)
    _ = P := by field_simp

end RicciGeometry
