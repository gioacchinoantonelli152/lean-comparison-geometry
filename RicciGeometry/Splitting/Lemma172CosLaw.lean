module

public import IntermediateCurvature.Splitting.CosLawAvg
public import RicciGeometry.Analysis.SegmentInequality

/-!
# The averaged cosine law in every dimension `m + 1 ≥ 1`

The averaged cosine law of the source (`IntermediateCurvature.lintegral_cosLawErr_le`) assumes
`0 < m` only through the segment inequality of the source. This repository's segment inequality
`RicciGeometry.segment_inequality_all` holds for every `m` (dimension `m + 1 ≥ 1`); the proof
below is the source's proof (pinned `intermediate_curvature`, `Splitting/CosLawAvg.lean`) with
that one replacement, so that Lemma 17.2 also covers `n = 1`.

* `lintegral_cosLawErr_le_split_all`, **`lintegral_cosLawErr_le_all`**.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M]
  {w : M → ℝ} {Φ : ℝ → M → M} {μ : Measure M}

/-- **The averaged cosine law**, Hessian and gradient terms apart, every `m`. -/
theorem lintegral_cosLawErr_le_split_all (hμ : IsRiemannianVolume (m + 1) M μ)
    {κ : ℝ} (hκ : κ ≤ 0) (hRic : RicciGE (m + 1) M (m * κ)) (hw : CMDiff ∞ w)
    (hΦ : IsGradFlow (n := m + 1) w Φ) {U : Set M} (hU : IsOpen U)
    (harm : ∀ y ∈ U, rlap (𝔼 (m + 1)) w y = 0) {q : M} {R S : ℝ} (hR : 0 < R) (hS : 0 ≤ S)
    (hRU : eball q (ENNReal.ofReal R) ⊆ U) {S₁ S₂ : Set M} (hS₁ : MeasurableSet S₁)
    (hS₂ : MeasurableSet S₂) (h₁ : S₁ ⊆ eball q (ENNReal.ofReal R))
    (h₂ : ∀ s ∈ Icc 0 S, Φ s '' S₂ ⊆ eball q (ENNReal.ofReal R)) :
    ∫⁻ p in S₁ ×ˢ S₂, cosLawErr w Φ S p.1 p.2 ∂(μ.prod μ) ≤
      2 * (ENNReal.ofReal (2 * R) * ENNReal.ofReal S *
          ENNReal.ofReal (segConst m (κ * R ^ 2) * R)) * (μ S₁ + μ S₂) *
        ∫⁻ z in eball q (ENNReal.ofReal (2 * R)), hessNormE (𝔼 (m + 1)) w z ∂μ +
      2 * (ENNReal.ofReal S * ENNReal.ofReal S) * μ S₁ *
        ∫⁻ z in eball q (ENNReal.ofReal (2 * R)),
          ENNReal.ofReal |‖rgrad (E := 𝔼 (m + 1)) w z‖ ^ 2 - 1| ∂μ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 (m + 1)) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hK : ∀ (x : M) (R : ℝ≥0∞), R ≠ ⊤ → IsCompact (closedEBall x R) := fun x _ hR ↦
    isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) x hR
  set I : Set ℝ := Icc 0 S with hI
  set B₁ := eball q (ENNReal.ofReal R) with hB₁
  set B₂ := eball q (ENNReal.ofReal (2 * R)) with hB₂
  have hB₁₂ : B₁ ⊆ B₂ := eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith))
  have hsU : ∀ s ∈ I, ∀ τ ∈ uIcc 0 s, Φ τ '' S₂ ⊆ U := fun s hs τ hτ ↦ by
    rw [uIcc_of_le hs.1] at hτ
    exact (h₂ τ ⟨hτ.1, hτ.2.trans hs.2⟩).trans hRU
  -- the integrands
  set H := hessNormE (𝔼 (m + 1)) w with hHdef
  set g : M → ℝ≥0∞ := fun z ↦ ENNReal.ofReal |‖rgrad (E := 𝔼 (m + 1)) w z‖ ^ 2 - 1| with hgdef
  have hHc : Continuous H := continuous_hessNormE (hw.of_le (by simp))
  have hgc : Continuous g := by
    have h2 : Continuous fun z ↦ ‖rgrad (E := 𝔼 (m + 1)) w z‖ ^ 2 :=
      (PDE.continuous_inner_rgrad hw hw).congr fun z ↦ real_inner_self_eq_norm_sq _
    exact ENNReal.continuous_ofReal.comp (continuous_abs.comp (h2.sub continuous_const))
  set F : M × M → ℝ≥0∞ := fun p ↦ segmentIntegral H p.1 p.2 with hFdef
  have hF : Measurable F := by
    have e : F = fun z ↦ segPartInf H 0 1 z.1 z.2 :=
      funext fun z ↦ segmentIntegral_eq_segPartInf H _ _
    rw [e]
    exact (lowerSemicontinuous_segPartInf hK hHc.lowerSemicontinuous le_rfl le_rfl).measurable
  have hψ : Continuous fun r : (M × M) × ℝ ↦ ((r.1.1, Φ r.2 r.1.2) : M × M) :=
    continuous_fst.fst.prodMk (hΦ.continuous.comp (continuous_snd.prodMk continuous_fst.snd))
  set h : (M × M) × ℝ → ℝ≥0∞ := fun r ↦
    ENNReal.ofReal (edist r.1.1 (Φ r.2 r.1.2)).toReal * F (r.1.1, Φ r.2 r.1.2) with hhdef
  have hh : Measurable h :=
    ((ENNReal.measurable_ofReal.comp measurable_edist.ennreal_toReal).mul hF).comp hψ.measurable
  set k : (M × M) × ℝ → ℝ≥0∞ := fun r ↦ g (Φ r.2 r.1.2) with hkdef
  have hk : Measurable k :=
    hgc.measurable.comp (hΦ.continuous.comp (continuous_snd.prodMk continuous_fst.snd)).measurable
  set ν := (μ.restrict S₁).prod (μ.restrict S₂) with hν
  set Bd : M × M → ℝ≥0∞ := fun p ↦
    2 * ((∫⁻ s in I, h (p, s)) + ENNReal.ofReal S * ∫⁻ τ in I, k (p, τ)) with hBd
  have hA' : Measurable fun p ↦ ∫⁻ s in I, h (p, s) := hh.lintegral_prod_right'
  have hG' : Measurable fun p ↦ ∫⁻ τ in I, k (p, τ) := hk.lintegral_prod_right'
  have hBd' : Measurable fun p ↦
      (∫⁻ s in I, h (p, s)) + ENNReal.ofReal S * ∫⁻ τ in I, k (p, τ) :=
    hA'.add (hG'.const_mul (ENNReal.ofReal S))
  have hBdm : Measurable Bd := hBd'.const_mul 2
  -- step 1: the pointwise cosine law
  have hpt : ∀ x, ∀ᵐ y ∂μ.restrict S₂, cosLawErr w Φ S x y ≤ Bd (x, y) := by
    intro x
    filter_upwards [ae_ae_mdifferentiableAt_distFn_flow hμ hw hΦ hU harm hS₂ hsU x] with y hy
    refine (abs_cosLaw_sub_le hw hΦ hS hy).trans ?_
    refine mul_le_mul_right ?_ 2
    calc ∫⁻ s in I, (h ((x, y), s) + ∫⁻ τ in Icc (0 : ℝ) s, k ((x, y), τ))
        ≤ ∫⁻ s in I, (h ((x, y), s) + ∫⁻ τ in I, k ((x, y), τ)) :=
          setLIntegral_mono' measurableSet_Icc fun s hs ↦
            add_le_add le_rfl (lintegral_mono_set (Icc_subset_Icc le_rfl hs.2))
      _ = (∫⁻ s in I, h ((x, y), s)) + ENNReal.ofReal S * ∫⁻ τ in I, k ((x, y), τ) := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Icc,
            sub_zero, mul_comm]
  have step1 : ∫⁻ p in S₁ ×ˢ S₂, cosLawErr w Φ S p.1 p.2 ∂(μ.prod μ) ≤ ∫⁻ p, Bd p ∂ν := by
    rw [← Measure.prod_restrict]
    refine (lintegral_prod_le _).trans ?_
    rw [lintegral_prod _ hBdm.aemeasurable]
    exact lintegral_mono fun x ↦ lintegral_mono_ae (hpt x)
  -- step 2: split and swap
  have step2 : ∫⁻ p, Bd p ∂ν = 2 * ((∫⁻ s in I, ∫⁻ p, h (p, s) ∂ν) +
      ENNReal.ofReal S * ∫⁻ τ in I, ∫⁻ p, k (p, τ) ∂ν) := by
    rw [lintegral_const_mul 2 hBd', lintegral_add_left hA',
      lintegral_const_mul (ENNReal.ofReal S) hG', lintegral_lintegral_swap (f := fun p s ↦ h (p, s)) hh.aemeasurable,
      lintegral_lintegral_swap (f := fun p τ ↦ k (p, τ)) hk.aemeasurable]
  -- step 3: the Hessian term (segment inequality)
  set c := segConst m (κ * R ^ 2) * R with hc
  set ITH := ∫⁻ z in B₂, H z ∂μ with hITH
  set ITg := ∫⁻ z in B₂, g z ∂μ with hITg
  have hmem : ∀ᵐ p ∂ν, p ∈ S₁ ×ˢ S₂ := by
    rw [hν, Measure.prod_restrict]; exact ae_restrict_mem (hS₁.prod hS₂)
  have hA : ∀ s ∈ I, ∫⁻ p, h (p, s) ∂ν ≤
      ENNReal.ofReal (2 * R) * (ENNReal.ofReal c * (μ S₁ + μ S₂) * ITH) := by
    intro s hs
    have hS₂s : MeasurableSet (Φ s '' S₂) := by
      have e : Φ s '' S₂ = Φ (-s) ⁻¹' S₂ := by
        ext z; constructor
        · rintro ⟨y, hy, rfl⟩; show Φ (-s) (Φ s y) ∈ S₂; rwa [hΦ.neg_apply]
        · intro hz; exact ⟨Φ (-s) z, hz, hΦ.apply_neg s z⟩
      rw [e]; exact (hΦ.contMDiff_apply (-s)).continuous.measurable hS₂
    calc ∫⁻ p, h (p, s) ∂ν ≤ ∫⁻ p, ENNReal.ofReal (2 * R) * F (p.1, Φ s p.2) ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [hmem] with p hp
          refine mul_le_mul_left ?_ _
          have hx : edist p.1 q < ENNReal.ofReal R := h₁ hp.1
          have hz : edist (Φ s p.2) q < ENNReal.ofReal R := h₂ s hs ⟨p.2, hp.2, rfl⟩
          have hd : edist p.1 (Φ s p.2) ≤ ENNReal.ofReal (2 * R) := by
            calc edist p.1 (Φ s p.2) ≤ edist p.1 q + edist (Φ s p.2) q := by
                  rw [edist_comm (Φ s p.2) q]; exact edist_triangle _ _ _
              _ ≤ ENNReal.ofReal R + ENNReal.ofReal R := add_le_add hx.le hz.le
              _ = ENNReal.ofReal (2 * R) := by
                  rw [← ENNReal.ofReal_add hR.le hR.le, two_mul]
          exact ENNReal.ofReal_toReal_le.trans hd
      _ = ENNReal.ofReal (2 * R) * ∫⁻ p in S₁ ×ˢ (Φ s '' S₂), F p ∂(μ.prod μ) := by
          rw [lintegral_const_mul (f := fun p : M × M ↦ F (p.1, Φ s p.2)) _ (hF.comp
              (measurable_fst.prodMk ((hΦ.contMDiff_apply s).continuous.measurable.comp
                measurable_snd))),
            lintegral_prod_flow_eq hμ hw hΦ hU harm hS₂ (hsU s hs) hF]
      _ ≤ ENNReal.ofReal (2 * R) * (ENNReal.ofReal c * (μ S₁ + μ S₂) * ITH) := by
          refine mul_le_mul_right ?_ _
          have hseg := segment_inequality_all hμ hκ hRic hHc.lowerSemicontinuous q hR hS₁ hS₂s h₁
            (h₂ s hs)
          rw [hΦ.measure_image_eq hμ hw hU harm hS₂ (hsU s hs)] at hseg
          exact hseg
  -- step 4: the gradient term (Liouville)
  have hG : ∀ τ ∈ I, ∫⁻ p, k (p, τ) ∂ν ≤ μ S₁ * ITg := by
    intro τ hτ
    have e := lintegral_prod_flow_eq hμ hw hΦ hU harm (S₁ := S₁) hS₂ (hsU τ hτ)
      (hgc.measurable.comp measurable_snd)
    calc ∫⁻ p, k (p, τ) ∂ν = ∫⁻ p in S₁ ×ˢ (Φ τ '' S₂), g p.2 ∂(μ.prod μ) := e
      _ ≤ ∫⁻ p in S₁ ×ˢ B₂, g p.2 ∂(μ.prod μ) :=
          lintegral_mono_set (prod_mono le_rfl ((h₂ τ hτ).trans hB₁₂))
      _ = μ S₁ * ∫⁻ z in B₂, g z ∂μ := by
          rw [← Measure.prod_restrict, lintegral_prod (fun p : M × M ↦ g p.2) (hgc.measurable.comp
            measurable_snd).aemeasurable]
          simp only [setLIntegral_const]
          rw [mul_comm]
  -- assembly
  have hvol : volume I = ENNReal.ofReal S := by rw [hI, Real.volume_Icc, sub_zero]
  calc ∫⁻ p in S₁ ×ˢ S₂, cosLawErr w Φ S p.1 p.2 ∂(μ.prod μ)
      ≤ ∫⁻ p, Bd p ∂ν := step1
    _ = _ := step2
    _ ≤ 2 * ((∫⁻ _ in I, ENNReal.ofReal (2 * R) * (ENNReal.ofReal c * (μ S₁ + μ S₂) * ITH)) +
          ENNReal.ofReal S * ∫⁻ _ in I, μ S₁ * ITg) := by
        gcongr 2 * (?_ + ENNReal.ofReal S * ?_)
        · exact setLIntegral_mono' measurableSet_Icc hA
        · exact setLIntegral_mono' measurableSet_Icc hG
    _ = _ := by
        rw [setLIntegral_const, setLIntegral_const, hvol]
        ring

/-- **The averaged cosine law** (Q2). -/
theorem lintegral_cosLawErr_le_all (hμ : IsRiemannianVolume (m + 1) M μ) {κ : ℝ}
    (hκ : κ ≤ 0) (hRic : RicciGE (m + 1) M (m * κ)) (hw : CMDiff ∞ w)
    (hΦ : IsGradFlow (n := m + 1) w Φ) {U : Set M} (hU : IsOpen U)
    (harm : ∀ y ∈ U, rlap (𝔼 (m + 1)) w y = 0) {q : M} {R S : ℝ} (hR : 0 < R) (hS : 0 ≤ S)
    (hRU : eball q (ENNReal.ofReal R) ⊆ U) {S₁ S₂ : Set M} (hS₁ : MeasurableSet S₁)
    (hS₂ : MeasurableSet S₂) (h₁ : S₁ ⊆ eball q (ENNReal.ofReal R))
    (h₂ : ∀ s ∈ Icc 0 S, Φ s '' S₂ ⊆ eball q (ENNReal.ofReal R)) :
    ∫⁻ p in S₁ ×ˢ S₂, cosLawErr w Φ S p.1 p.2 ∂(μ.prod μ) ≤
      ENNReal.ofReal (cosAvgConst m κ R S) * (μ S₁ + μ S₂) *
        ∫⁻ z in eball q (ENNReal.ofReal (2 * R)),
          (hessNormE (𝔼 (m + 1)) w z + ENNReal.ofReal |‖rgrad (E := 𝔼 (m + 1)) w z‖ ^ 2 - 1|) ∂μ := by
  set c := segConst m (κ * R ^ 2) * R with hc
  set B₂ := eball q (ENNReal.ofReal (2 * R))
  set ITH := ∫⁻ z in B₂, hessNormE (𝔼 (m + 1)) w z ∂μ
  set ITg := ∫⁻ z in B₂, ENNReal.ofReal |‖rgrad (E := 𝔼 (m + 1)) w z‖ ^ 2 - 1| ∂μ
  set IT := ∫⁻ z in B₂, (hessNormE (𝔼 (m + 1)) w z +
    ENNReal.ofReal |‖rgrad (E := 𝔼 (m + 1)) w z‖ ^ 2 - 1|) ∂μ
  have h1 : ITH ≤ IT := lintegral_mono fun z ↦ le_self_add
  have h2 : ITg ≤ IT := lintegral_mono fun z ↦ le_add_self
  have hC : ENNReal.ofReal (cosAvgConst m κ R S) = 2 * (ENNReal.ofReal (2 * R) *
      ENNReal.ofReal S * ENNReal.ofReal c + ENNReal.ofReal S * ENNReal.ofReal S) := by
    have hc0 : 0 ≤ c := mul_nonneg (segConst_pos _ _).le hR.le
    rw [cosAvgConst, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hS]
  have hP : μ S₁ ≤ μ S₁ + μ S₂ := le_self_add
  refine (lintegral_cosLawErr_le_split_all hμ hκ hRic hw hΦ hU harm hR hS hRU hS₁ hS₂ h₁
    h₂).trans ?_
  calc 2 * (ENNReal.ofReal (2 * R) * ENNReal.ofReal S * ENNReal.ofReal c) * (μ S₁ + μ S₂) * ITH +
        2 * (ENNReal.ofReal S * ENNReal.ofReal S) * μ S₁ * ITg
      ≤ 2 * (ENNReal.ofReal (2 * R) * ENNReal.ofReal S * ENNReal.ofReal c) * (μ S₁ + μ S₂) * IT +
        2 * (ENNReal.ofReal S * ENNReal.ofReal S) * (μ S₁ + μ S₂) * IT := by gcongr
    _ = _ := by rw [hC]; ring


end RicciGeometry
