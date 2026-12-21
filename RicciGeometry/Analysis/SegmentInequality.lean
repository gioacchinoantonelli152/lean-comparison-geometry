module

public import IntermediateCurvature.Geometry.SegmentInequality4
public import RicciGeometry.Comparison.DoublingManifold

/-!
# The segment inequality in every dimension `n ≥ 1` (connected `M`)

Lecture notes, Theorem 14.2 (pp. 82–83), inequality (7), in the arclength form of the source
project (the form consumed by Corollary 14.3).

The source theorems `IntermediateCurvature.lintegral_segPartInf_upper_le`,
`IntermediateCurvature.segment_inequality` and `IntermediateCurvature.segment_inequality_of_continuous`
(`intermediate_curvature` at `66f98e17`, `Geometry/SegmentInequality3.lean:213`,
`Geometry/SegmentInequality4.lean:61,138`) assume `0 < m`, i.e. dimension `n = m + 1 ≥ 2`; the
hypothesis is used only through the polar-density comparison `polarDensity_comparison`. This file
reproduces their proofs verbatim with that single step split: for `m > 0` the source comparison is
used, for `m = 0` the polar density is identically `1` (`polarDensity_eq_one_of_dim_one'`) and the
ratio bound `J(t) ≤ Λ J(s)` holds with `Λ = (2 cosh …)^0 = 1`. All other hypotheses are those of the
source theorems (complete, connected `M`, `Ric ≥ m κ` globally, `κ ≤ 0`, `f` lower semicontinuous,
`A₁, A₂ ⊆ B_r(p)`).

* `lintegral_segPartInf_upper_le_all`, `segment_inequality_all`,
  `segment_inequality_of_continuous_all`: the source statements without `0 < m`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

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

/-- **The upper half of the segment inequality at a fixed point, every dimension `m + 1 ≥ 1`.**
For `x ∈ B(p, r)` and measurable `A ⊆ B(p, r)`:
`∫_A F_{[½,1]}(x, y) dμ(y) ≤ (2 cosh √(-κ (2r)²))^m · 2r · ∫_{B(p, 2r)} f dμ`
(`IntermediateCurvature.lintegral_segPartInf_upper_le` without `0 < m`). -/
theorem lintegral_segPartInf_upper_le_all [CompleteSpace M] [ConnectedSpace M]
    {μ : Measure M} (hμ : IsRiemannianVolume (m + 1) M μ) {κ : ℝ} (hκ : κ ≤ 0)
    (hRic : RicciGE (m + 1) M (m * κ)) {f : M → ℝ≥0∞} (hf : Measurable f) {x p : M}
    (hU : Measurable fun y ↦ segPartInf f (1 / 2) 1 x y) {r : ℝ} (hr : 0 < r)
    (hx : x ∈ Metric.eball p (ENNReal.ofReal r)) {A : Set M} (hA : MeasurableSet A)
    (hAp : A ⊆ Metric.eball p (ENNReal.ofReal r)) :
    ∫⁻ y in A, segPartInf f (1 / 2) 1 x y ∂μ ≤
      ENNReal.ofReal ((2 * Real.cosh √(-κ * (2 * r) ^ 2)) ^ m * (2 * r)) *
        ∫⁻ y in Metric.eball p (ENNReal.ofReal (2 * r)), f y ∂μ := by
  set R := 2 * r with hR
  have hR0 : 0 ≤ R := by positivity
  set Λ := (2 * Real.cosh √(-κ * R ^ 2)) ^ m with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  set B := Metric.eball p (ENNReal.ofReal R) with hB
  set φ : M → ℝ≥0∞ := B.indicator f with hφ
  have hφm : Measurable φ := hf.indicator Metric.isOpen_eball.measurableSet
  set U : M → ℝ≥0∞ := fun y ↦ segPartInf f (1 / 2) 1 x y with hUdef
  set N : (𝔼 (m + 1)) → ℝ := fun v ↦ @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x) _ v with hN
  have hNm : Measurable N := (continuous_tnorm x).measurable
  set ex : (𝔼 (m + 1)) → M := fun v ↦ expMap (E := 𝔼 (m + 1)) x v with hex
  have hexc : Continuous ex := continuous_expMap_fiber x
  set g : (𝔼 (m + 1)) → ℝ≥0∞ := fun v ↦
    ∫⁻ s in Ioo (N v / 2) (N v), φ (ex (s • ((N v)⁻¹ • v))) with hg
  have hgm : Measurable g := by
    have hPm : MeasurableSet {q : (𝔼 (m + 1)) × ℝ | N q.1 / 2 < q.2 ∧ q.2 < N q.1} :=
      (measurableSet_lt ((hNm.comp measurable_fst).div_const 2) measurable_snd).inter
        (measurableSet_lt measurable_snd (hNm.comp measurable_fst))
    have hΨ : Measurable ({q : (𝔼 (m + 1)) × ℝ | N q.1 / 2 < q.2 ∧ q.2 < N q.1}.indicator
        fun q ↦ φ (ex (q.2 • ((N q.1)⁻¹ • q.1)))) :=
      (hφm.comp (hexc.measurable.comp
        (measurable_snd.smul ((hNm.comp measurable_fst).inv.smul measurable_fst)))).indicator hPm
    have := hΨ.lintegral_prod_right' (ν := (volume : Measure ℝ))
    convert this using 1
    funext v
    simp only [hg]
    rw [← lintegral_indicator measurableSet_Ioo]
    rfl
  have hrr : ENNReal.ofReal r + ENNReal.ofReal r = ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_add hr.le hr.le, hR, two_mul]
  have hAx : A ⊆ Metric.eball x (ENNReal.ofReal R) := fun y hy ↦ by
    rw [Metric.mem_eball] at hx ⊢
    calc edist y x ≤ edist y p + edist p x := edist_triangle _ _ _
      _ < ENNReal.ofReal r + ENNReal.ofReal r :=
        ENNReal.add_lt_add (Metric.mem_eball.mp (hAp hy)) (by rwa [edist_comm])
      _ = _ := hrr
  -- pointwise bound by the radial upper half
  have hpt : ∀ v ∈ segDom (𝔼 (m + 1)) x, A.indicator U (ex v) ≤ g v := by
    intro v hv
    by_cases hA' : ex v ∈ A
    swap
    · rw [indicator_of_notMem hA']
      exact bot_le
    rw [indicator_of_mem hA']
    have hseg : IsUnitSegment x (ex v) (fun t ↦ ex (t • ((N v)⁻¹ • v))) := isUnitSegment_expMap hv
    have hDt : (edist x (ex v)).toReal = N v := toReal_edist_expMap_of_mem_segDom hv
    have hDR : N v < R := by
      rw [← hDt]
      have h1 := hAx hA'
      rw [Metric.mem_eball, edist_comm] at h1
      exact ((ENNReal.toReal_lt_toReal h1.ne_top ENNReal.ofReal_ne_top).mpr h1).trans_eq
        (ENNReal.toReal_ofReal hR0)
    refine (segPartInf_le (f := f) (a := 1 / 2) (b := 1) hseg).trans (le_of_eq ?_)
    obtain ⟨-, h1, h2⟩ := hseg
    rw [hDt] at h1 h2
    rw [hDt, one_mul, show (1 / 2 : ℝ) * N v = N v / 2 by ring]
    show ∫⁻ t in Ioo (N v / 2) (N v), f (ex (t • ((N v)⁻¹ • v))) =
      ∫⁻ t in Ioo (N v / 2) (N v), φ (ex (t • ((N v)⁻¹ • v)))
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hN0 : 0 ≤ N v := tnorm_nonneg x v
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have hγ : edist (ex (t • ((N v)⁻¹ • v))) (ex v) = ENNReal.ofReal (N v - t) := by
      have := h2 t ⟨ht0, ht.2.le⟩ (N v) ⟨hN0, le_rfl⟩
      rw [h1, abs_sub_comm, abs_of_nonneg (by linarith [ht.2] : (0 : ℝ) ≤ N v - t)] at this
      exact this
    have hmemB : ex (t • ((N v)⁻¹ • v)) ∈ B := by
      rw [hB, Metric.mem_eball]
      calc edist (ex (t • ((N v)⁻¹ • v))) p
          ≤ edist (ex (t • ((N v)⁻¹ • v))) (ex v) + edist (ex v) p := edist_triangle _ _ _
        _ < ENNReal.ofReal r + ENNReal.ofReal r := by
          refine ENNReal.add_lt_add ?_ (Metric.mem_eball.mp (hAp hA'))
          rw [hγ]
          exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith [ht.1])
        _ = _ := hrr
    exact (indicator_of_mem hmemB f).symm
  -- polar coordinates at `x`
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := m + 1) x
  set S := segInt (𝔼 (m + 1)) x ∩ tangentBall (𝔼 (m + 1)) x R with hS
  have hSm : MeasurableSet S :=
    (measurableSet_segInt x).inter (isOpen_tangentBall x R).measurableSet
  have hray : ∀ θ : sphere (0 : 𝔼 (m + 1)) 1,
      ∫⁻ t in Ioo 0 (truncCutTime x (L θ) R),
          g (t • L θ) * ENNReal.ofReal (polarDensity x L θ t) ≤
        ENNReal.ofReal (Λ * R) * ∫⁻ s in Ioo 0 (truncCutTime x (L θ) R),
          φ (ex (s • L θ)) * ENNReal.ofReal (polarDensity x L θ s) := by
    intro θ
    have hθ : ‖(θ : 𝔼 (m + 1))‖ = 1 := by simp
    set c := truncCutTime x (L θ) R with hc
    have hcR : c ≤ R := truncCutTime_le x (L θ) hR0
    have hJ0 : ∀ t ∈ Ioo 0 c, 0 ≤ polarDensity x L θ t := fun t ht ↦
      polarDensity_nonneg x L θ ht.1.le
    have hJ : ∀ s ∈ Ioo 0 c, ∀ t ∈ Ioo 0 c, s ≤ t → t ≤ 2 * s →
        polarDensity x L θ t ≤ Λ * polarDensity x L θ s := by
      rcases Nat.eq_zero_or_pos m with hm | hm
      · -- dimension one: the polar density is `1`
        intro s hs t ht _ _
        have h1 : m + 1 = 1 := by omega
        rw [polarDensity_eq_one_of_dim_one' h1 hL hθ ht.1,
          polarDensity_eq_one_of_dim_one' h1 hL hθ hs.1, hΛ, hm, pow_zero, one_mul]
      · obtain ⟨hsn, hanti, -⟩ := polarDensity_comparison hm hRic hL hθ R
        exact fun s hs t ht hst hts ↦ le_mul_of_antitoneOn_div_sn hκ hsn hanti hJ0 hs ht hst hts
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le (ht.2.le.trans hcR) 2)
            (neg_nonneg.mpr hκ))
    have hu : N (L θ) = 1 := (hL.tnorm θ).trans hθ
    have hgeq : ∀ t ∈ Ioo 0 c, g (t • L θ) = ∫⁻ s in Ioo (t / 2) t, φ (ex (s • L θ)) := by
      intro t ht
      have hNt : N (t • L θ) = t := tnorm_unit_smul x hu ht.1.le
      show ∫⁻ s in Ioo (N (t • L θ) / 2) (N (t • L θ)),
          φ (ex (s • ((N (t • L θ))⁻¹ • (t • L θ)))) = _
      rw [hNt, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul]
    calc ∫⁻ t in Ioo 0 c, g (t • L θ) * ENNReal.ofReal (polarDensity x L θ t)
        = ∫⁻ t in Ioo 0 c, (∫⁻ s in Ioo (t / 2) t, φ (ex (s • L θ))) *
            ENNReal.ofReal (polarDensity x L θ t) :=
          setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [hgeq t ht]
      _ ≤ _ := lintegral_upper_half_le hcR hΛ0
          (hφm.comp (hexc.comp (continuous_id.smul continuous_const)).measurable)
          (continuous_polarDensity x L θ).measurable hJ
  calc ∫⁻ y in A, segPartInf f (1 / 2) 1 x y ∂μ
      = ∫⁻ y in Metric.eball x (ENNReal.ofReal R), A.indicator U y ∂μ := by
        rw [setLIntegral_indicator hA, inter_eq_left.mpr hAx]
    _ = ∫⁻ v in S, ENNReal.ofReal √(expGram x v).det * A.indicator U (ex v) :=
        lintegral_eball_eq_lintegral_segInt hμ x (hU.indicator hA) R
    _ ≤ ∫⁻ v in S, ENNReal.ofReal √(expGram x v).det * g v :=
        setLIntegral_mono' hSm fun v hv ↦ by
          gcongr
          exact hpt v (segInt_subset_segDom hv.1)
    _ = ∫⁻ θ : sphere (0 : 𝔼 (m + 1)) 1, (∫⁻ t in Ioo 0 (truncCutTime x (L θ) R),
          g (t • L θ) * ENNReal.ofReal (polarDensity x L θ t))
            ∂(volume : Measure (𝔼 (m + 1))).toSphere :=
        lintegral_segInt_eq_polar (Nat.succ_pos m) hL hgm R
    _ ≤ ∫⁻ θ : sphere (0 : 𝔼 (m + 1)) 1, ENNReal.ofReal (Λ * R) *
          (∫⁻ s in Ioo 0 (truncCutTime x (L θ) R),
            φ (ex (s • L θ)) * ENNReal.ofReal (polarDensity x L θ s))
            ∂(volume : Measure (𝔼 (m + 1))).toSphere := lintegral_mono hray
    _ = ENNReal.ofReal (Λ * R) * ∫⁻ θ : sphere (0 : 𝔼 (m + 1)) 1,
          (∫⁻ s in Ioo 0 (truncCutTime x (L θ) R),
            φ (ex (s • L θ)) * ENNReal.ofReal (polarDensity x L θ s))
            ∂(volume : Measure (𝔼 (m + 1))).toSphere :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Λ * R) * ∫⁻ v in S, ENNReal.ofReal √(expGram x v).det * φ (ex v) := by
        congr 1
        exact (lintegral_segInt_eq_polar (h := fun v ↦ φ (ex v)) (Nat.succ_pos m) hL
          (hφm.comp hexc.measurable) R).symm
    _ = ENNReal.ofReal (Λ * R) * ∫⁻ y in Metric.eball x (ENNReal.ofReal R), φ y ∂μ := by
        congr 1
        exact (lintegral_eball_eq_lintegral_segInt hμ x hφm R).symm
    _ ≤ ENNReal.ofReal (Λ * R) * ∫⁻ y in B, f y ∂μ := by
        refine mul_le_mul_right ?_ _
        calc ∫⁻ y in Metric.eball x (ENNReal.ofReal R), φ y ∂μ ≤ ∫⁻ y, φ y ∂μ :=
              setLIntegral_le_lintegral _ _
          _ = ∫⁻ y in B, f y ∂μ := lintegral_indicator Metric.isOpen_eball.measurableSet _

/-- **The Cheeger–Colding segment inequality, every dimension `m + 1 ≥ 1`** (lecture notes,
Theorem 14.2 (7), arclength form; `IntermediateCurvature.segment_inequality` without `0 < m`).
On a complete, connected `M^{m+1}` with `Ric ≥ m κ` (`κ ≤ 0`) globally, for `f` lower
semicontinuous and measurable `A₁, A₂ ⊆ B_r(p)`:
`∫_{A₁ × A₂} F_f ≤ segConst m (κ r²) · r · (μ A₁ + μ A₂) · ∫_{B_{2r}(p)} f`. -/
theorem segment_inequality_all [CompleteSpace M] [ConnectedSpace M]
    {μ : Measure M} (hμ : IsRiemannianVolume (m + 1) M μ) {κ : ℝ} (hκ : κ ≤ 0)
    (hRic : RicciGE (m + 1) M (m * κ)) {f : M → ℝ≥0∞} (hf : LowerSemicontinuous f) (p : M)
    {r : ℝ} (hr : 0 < r) {A₁ A₂ : Set M} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
    (h₁ : A₁ ⊆ Metric.eball p (ENNReal.ofReal r)) (h₂ : A₂ ⊆ Metric.eball p (ENNReal.ofReal r)) :
    ∫⁻ z in A₁ ×ˢ A₂, segmentIntegral f z.1 z.2 ∂(μ.prod μ) ≤
      ENNReal.ofReal (segConst m (κ * r ^ 2) * r) * (μ A₁ + μ A₂) *
        ∫⁻ y in Metric.eball p (ENNReal.ofReal (2 * r)), f y ∂μ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 (m + 1)) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hK : ∀ (x : M) (R : ℝ≥0∞), R ≠ ⊤ → IsCompact (closedEBall x R) := fun x _ hR ↦
    isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) x hR
  have hfm : Measurable f := hf.measurable
  set Up : M × M → ℝ≥0∞ := fun z ↦ segPartInf f (1 / 2) 1 z.1 z.2 with hUpdef
  set Lo : M × M → ℝ≥0∞ := fun z ↦ segPartInf f 0 (1 / 2) z.1 z.2 with hLodef
  set F : M × M → ℝ≥0∞ := fun z ↦ segmentIntegral f z.1 z.2 with hFdef
  have hUp : Measurable Up :=
    (lowerSemicontinuous_segPartInf hK hf (by norm_num) le_rfl).measurable
  have hLo : Measurable Lo :=
    (lowerSemicontinuous_segPartInf hK hf le_rfl (by norm_num)).measurable
  have hF : Measurable F := by
    have e : F = fun z ↦ segPartInf f 0 1 z.1 z.2 :=
      funext fun z ↦ segmentIntegral_eq_segPartInf f _ _
    rw [e]
    exact (lowerSemicontinuous_segPartInf hK hf le_rfl le_rfl).measurable
  -- `F ≤ F_low + F_up` almost everywhere
  have hae : ∀ᵐ z ∂(μ.prod μ), F z ≤ Lo z + Up z := by
    rw [ae_iff]
    have hbad : MeasurableSet {z : M × M | ¬ F z ≤ Lo z + Up z} := by
      simp only [not_le]
      exact measurableSet_lt (hLo.add hUp) hF
    rw [Measure.prod_apply hbad]
    have hzero : ∀ x : M, μ (Prod.mk x ⁻¹' {z : M × M | ¬ F z ≤ Lo z + Up z}) = 0 := by
      intro x
      refine measure_mono_null (fun y hy ↦ ?_) (measure_compl_expMap_segInt hμ x)
      rintro ⟨v, hv, rfl⟩
      exact hy (segmentIntegral_le_add_of_mem_segInt f hv)
    simp only [hzero, lintegral_zero]
  -- the upper half, integrated
  set C := ENNReal.ofReal ((2 * Real.cosh √(-κ * (2 * r) ^ 2)) ^ m * (2 * r)) with hC
  set I := ∫⁻ y in Metric.eball p (ENNReal.ofReal (2 * r)), f y ∂μ with hI
  have hslice : ∀ {B₁ B₂ : Set M}, MeasurableSet B₁ → MeasurableSet B₂ →
      B₁ ⊆ Metric.eball p (ENNReal.ofReal r) → B₂ ⊆ Metric.eball p (ENNReal.ofReal r) →
      ∫⁻ z, Up z ∂((μ.restrict B₁).prod (μ.restrict B₂)) ≤ C * I * μ B₁ := by
    intro B₁ B₂ hB₁ hB₂ hB₁p hB₂p
    rw [lintegral_prod _ hUp.aemeasurable]
    calc ∫⁻ x in B₁, ∫⁻ y in B₂, Up (x, y) ∂μ ∂μ ≤ ∫⁻ _ in B₁, C * I ∂μ := by
          refine setLIntegral_mono' hB₁ fun x hx ↦ ?_
          have hUx : Measurable fun y ↦ segPartInf f (1 / 2) 1 x y :=
            hUp.comp (measurable_prodMk_left (m := inferInstance))
          have key := lintegral_segPartInf_upper_le_all (μ := μ) hμ hκ hRic hfm hUx hr (hB₁p hx)
            hB₂ hB₂p
          exact key
      _ = C * I * μ B₁ := setLIntegral_const _ _
  have hconst : (2 * Real.cosh √(-κ * (2 * r) ^ 2)) ^ m * (2 * r) = segConst m (κ * r ^ 2) * r := by
    unfold segConst
    rw [show -κ * (2 * r) ^ 2 = -4 * (κ * r ^ 2) by ring]
    ring
  calc ∫⁻ z in A₁ ×ˢ A₂, segmentIntegral f z.1 z.2 ∂(μ.prod μ)
      ≤ ∫⁻ z in A₁ ×ˢ A₂, Lo z + Up z ∂(μ.prod μ) := lintegral_mono_ae (ae_restrict_of_ae hae)
    _ = (∫⁻ z in A₁ ×ˢ A₂, Lo z ∂(μ.prod μ)) + ∫⁻ z in A₁ ×ˢ A₂, Up z ∂(μ.prod μ) :=
      lintegral_add_left hLo _
    _ ≤ (∫⁻ z in A₁ ×ˢ A₂, Up z.swap ∂(μ.prod μ)) + ∫⁻ z in A₁ ×ˢ A₂, Up z ∂(μ.prod μ) := by
      gcongr with z
      exact segPartInf_lower_le f z.1 z.2
    _ = (∫⁻ z, Up z ∂((μ.restrict A₂).prod (μ.restrict A₁))) +
          ∫⁻ z, Up z ∂((μ.restrict A₁).prod (μ.restrict A₂)) := by
      rw [← Measure.prod_restrict, lintegral_prod_swap Up]
    _ ≤ C * I * μ A₂ + C * I * μ A₁ := add_le_add (hslice hA₂ hA₁ h₂ h₁) (hslice hA₁ hA₂ h₁ h₂)
    _ = ENNReal.ofReal (segConst m (κ * r ^ 2) * r) * (μ A₁ + μ A₂) * I := by
      rw [hC, hconst]
      ring

/-- **The segment inequality for continuous real functions** (`f ≥ 0` is not needed: the
integrands are `ENNReal.ofReal ∘ f`). -/
theorem segment_inequality_of_continuous_all [CompleteSpace M] [ConnectedSpace M]
    {μ : Measure M} (hμ : IsRiemannianVolume (m + 1) M μ) {κ : ℝ} (hκ : κ ≤ 0)
    (hRic : RicciGE (m + 1) M (m * κ)) {f : M → ℝ} (hf : Continuous f) (p : M)
    {r : ℝ} (hr : 0 < r) {A₁ A₂ : Set M} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
    (h₁ : A₁ ⊆ Metric.eball p (ENNReal.ofReal r)) (h₂ : A₂ ⊆ Metric.eball p (ENNReal.ofReal r)) :
    ∫⁻ z in A₁ ×ˢ A₂, segmentIntegral (fun y ↦ ENNReal.ofReal (f y)) z.1 z.2 ∂(μ.prod μ) ≤
      ENNReal.ofReal (segConst m (κ * r ^ 2) * r) * (μ A₁ + μ A₂) *
        ∫⁻ y in Metric.eball p (ENNReal.ofReal (2 * r)), ENNReal.ofReal (f y) ∂μ :=
  segment_inequality_all hμ hκ hRic (ENNReal.continuous_ofReal.comp hf).lowerSemicontinuous p hr
    hA₁ hA₂ h₁ h₂

end RicciGeometry
