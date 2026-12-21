module

public import RicciGeometry.Analysis.WeakSobolevBasic

/-!
# `H^{1,2}_loc` limits: basic API

* `IsH12LocLimit.of_smooth`, `IsH12LocLimit.add_const`;
* `IsH12LocLimit.hasWeakGradOn`: a strong `H^{1,2}_loc(Ω)` limit has the weak gradient `V` (Green for
  the smooth approximants and an `L²` limit), under the measurability of `u` and of the pairings
  `⟪V, X⟫` with test fields (which the definition of `IsH12LocLimit` cannot supply: a lower
  Lebesgue integral of a non-measurable function can vanish).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- If `∫⁻_K d_k² → 0` and `‖E_k‖ ≤ c d_k` on `K` with `c < ∞`, then `∫⁻_K ‖E_k‖² → 0`. -/
theorem tendsto_lintegral_sq_of_le {μ : Measure M} {K : Set M} (hK : MeasurableSet K)
    {d : ℕ → M → ℝ≥0∞} {E : ℕ → M → ℝ} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hd : Tendsto (fun k ↦ ∫⁻ x in K, d k x ^ 2 ∂μ) atTop (𝓝 0))
    (hle : ∀ k, ∀ x ∈ K, ‖E k x‖ₑ ≤ c * d k x) :
    Tendsto (fun k ↦ ∫⁻ x in K, ‖E k x‖ₑ ^ 2 ∂μ) atTop (𝓝 0) := by
  have h2 : Tendsto (fun k ↦ c ^ 2 * ∫⁻ x in K, d k x ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hd (Or.inr (ENNReal.pow_ne_top hc))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ bot_le)
    fun k ↦ ?_
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc)]
  refine setLIntegral_mono' hK fun x hx ↦ ?_
  calc ‖E k x‖ₑ ^ 2 ≤ (c * d k x) ^ 2 := by gcongr; exact hle k x hx
    _ = c ^ 2 * d k x ^ 2 := by ring

/-- `L²(K)` convergence of integrands vanishing outside a compact set gives convergence of the
integrals (and integrability of the limit). -/
theorem integrable_tendsto_integral_of_lintegral_sq {μ : Measure M} [IsLocallyFiniteMeasure μ]
    {K : Set M} (hK : IsCompact K) {F : ℕ → M → ℝ} {G : M → ℝ} (hF : ∀ k, Integrable (F k) μ)
    (hG : AEStronglyMeasurable G (μ.restrict K)) (hFK : ∀ k, ∀ x ∉ K, F k x = 0)
    (hGK : ∀ x ∉ K, G x = 0)
    (h : Tendsto (fun k ↦ ∫⁻ x in K, ‖F k x - G x‖ₑ ^ 2 ∂μ) atTop (𝓝 0)) :
    Integrable G μ ∧ Tendsto (fun k ↦ ∫ x, F k x ∂μ) atTop (𝓝 (∫ x, G x ∂μ)) := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hKfin : μ K ≠ ⊤ := hK.measure_lt_top.ne
  have hDm : ∀ k, AEMeasurable (fun x ↦ ‖F k x - G x‖ₑ) (μ.restrict K) := fun k ↦
    (((hF k).aestronglyMeasurable.mono_measure Measure.restrict_le_self).sub hG).enorm
  have hsupp : ∀ k, Function.support (fun x ↦ ‖F k x - G x‖ₑ) ⊆ K := fun k x hx ↦ by
    by_contra hxK
    exact hx (by simp [hFK k x hxK, hGK x hxK])
  -- Cauchy–Schwarz
  have hCS : ∀ k, ∫⁻ x, ‖F k x - G x‖ₑ ∂μ ≤
      (∫⁻ x in K, ‖F k x - G x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) * μ K ^ (1 / 2 : ℝ) := by
    intro k
    rw [← setLIntegral_eq_of_support_subset (hsupp k)]
    have := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict K)
      (Real.HolderConjugate.two_two) (hDm k) (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simpa [ENNReal.rpow_two, Measure.restrict_apply_univ] using this
  have hL1 : Tendsto (fun k ↦ ∫⁻ x, ‖F k x - G x‖ₑ ∂μ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ (∫⁻ x in K, ‖F k x - G x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) * μ K ^ (1 / 2 : ℝ))
        atTop (𝓝 0) := by
      have := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp h
      rw [ENNReal.zero_rpow_of_pos (by norm_num)] at this
      simpa using ENNReal.Tendsto.mul_const this (Or.inr (ENNReal.rpow_ne_top_of_nonneg
        (by norm_num) hKfin))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ bot_le) hCS
  have hGm : AEStronglyMeasurable G μ := by
    have := (aestronglyMeasurable_indicator_iff hKm).2 hG
    convert this using 1
    funext x
    by_cases hx : x ∈ K <;> simp [hx, hGK]
  obtain ⟨k, hk⟩ := (hL1.eventually (gt_mem_nhds (ENNReal.zero_lt_top))).exists
  have hDi : Integrable (fun x ↦ F k x - G x) μ := by
    refine ⟨((hF k).aestronglyMeasurable.sub hGm), ?_⟩
    exact hk
  have hGi : Integrable G μ := by
    exact ((hF k).sub hDi).congr (Eventually.of_forall fun x ↦ by simp)
  exact ⟨hGi, tendsto_integral_of_L1 G hGm (Eventually.of_forall hF) hL1⟩

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
theorem IsH12LocLimit.of_smooth {μ : Measure M} {Ω : Set M} {w : M → ℝ} (hw : CMDiff ∞ w) :
    IsH12LocLimit μ Ω w (rgrad (E := 𝔼 n) w) :=
  ⟨fun _ ↦ w, fun _ ↦ hw, fun K _ _ ↦ by simp⟩

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
/-- Adding a constant keeps the class and the gradient. -/
theorem IsH12LocLimit.add_const {μ : Measure M} {Ω : Set M} {u : M → ℝ}
    {V : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} (h : IsH12LocLimit μ Ω u V) (c : ℝ) :
    IsH12LocLimit μ Ω (fun x ↦ u x + c) V := by
  obtain ⟨w, hw, hlim⟩ := h
  refine ⟨fun k x ↦ w k x + c, fun k ↦ (hw k).add contMDiff_const, fun K hK hKΩ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hlim K hK hKΩ
  refine ⟨by simpa using h1, ?_⟩
  have : ∀ k x, rgrad (E := 𝔼 n) (fun x ↦ w k x + c) x = rgrad (E := 𝔼 n) (w k) x := fun k x ↦
    rgrad_add_const c ((((hw k).of_le (by simp) : CMDiff 1 (w k)) x).mdifferentiableAt one_ne_zero)
  simpa [this] using h2

/-- A strong `H^{1,2}_loc(Ω)` limit has `V` as weak gradient on `Ω`. -/
theorem IsH12LocLimit.hasWeakGradOn [SigmaCompactSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {Ω : Set M} {u : M → ℝ}
    {V : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} (h : IsH12LocLimit μ Ω u V)
    (hu : AEStronglyMeasurable u (μ.restrict Ω))
    (hV : ∀ X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x, IsTestFieldOn Ω X →
      AEStronglyMeasurable (fun x ↦ ⟪V x, X x⟫) (μ.restrict Ω)) :
    HasWeakGradOn μ Ω u V := by
  have hfin := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  obtain ⟨w, hw, hlim⟩ := h
  intro X hX
  have hX' := hX
  obtain ⟨hX1, -⟩ := hX
  obtain ⟨K, hK, hKΩ, hXK, hdK⟩ := hX'.rdiv_eq_zero
  obtain ⟨h1, h2⟩ := hlim K hK hKΩ
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hX1' : CMDiff 1 (T% X) := hX1.of_le (by simp)
  have hrd : Continuous (rdiv X) := hX'.continuous_rdiv
  have hwX : ∀ k, CMDiff 1 (T% (rgrad (E := 𝔼 n) (w k))) := fun k ↦
    (cmdiff_infty_rgrad (hw k)).of_le (by simp)
  have hmK : ∀ {f : M → ℝ}, AEStronglyMeasurable f (μ.restrict Ω) →
      AEStronglyMeasurable f (μ.restrict K) := fun hf ↦
    hf.mono_measure (Measure.restrict_mono hKΩ le_rfl)
  -- bounds on `K`
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn hrd.continuousOn
  have hXn : Continuous fun x ↦ ‖X x‖ := by
    have e : (fun x ↦ ‖X x‖) = fun x ↦ √⟪X x, X x⟫ := funext fun x ↦ norm_eq_sqrt_real_inner _
    rw [e]
    exact (continuous_inner_sections hX1' hX1').sqrt
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn hXn.continuousOn
  -- the `u` side
  have hFi : ∀ k, Integrable (fun x ↦ w k x * rdiv X x) μ := fun k ↦
    ((hw k).continuous.mul hrd).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun z hz ↦ by simp [hdK z hz])
  have hUl : Tendsto (fun k ↦ ∫⁻ x in K, ‖w k x * rdiv X x - u x * rdiv X x‖ₑ ^ 2 ∂μ) atTop
      (𝓝 0) := by
    refine tendsto_lintegral_sq_of_le hKm (c := ENNReal.ofReal C1) ENNReal.ofReal_ne_top
      (d := fun k x ↦ ‖w k x - u x‖ₑ) h1 fun k x hx ↦ ?_
    rw [← sub_mul, enorm_mul, mul_comm]
    gcongr
    rw [← ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal (hC1 x hx)
  obtain ⟨hUi, hUt⟩ := integrable_tendsto_integral_of_lintegral_sq hK hFi
    (hmK (hu.mul hrd.aestronglyMeasurable)) (fun k x hx ↦ by simp [hdK x hx])
    (fun x hx ↦ by simp [hdK x hx]) hUl
  -- the `V` side
  have hGi : ∀ k, Integrable (fun x ↦ ⟪rgrad (E := 𝔼 n) (w k) x, X x⟫) μ := fun k ↦
    (continuous_inner_sections (hwX k) hX1').integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun z hz ↦ by simp [hXK z hz])
  have hVl : Tendsto (fun k ↦ ∫⁻ x in K, ‖⟪rgrad (E := 𝔼 n) (w k) x, X x⟫ - ⟪V x, X x⟫‖ₑ ^ 2 ∂μ)
      atTop (𝓝 0) := by
    refine tendsto_lintegral_sq_of_le hKm (c := ENNReal.ofReal C2) ENNReal.ofReal_ne_top
      (d := fun k x ↦ ‖rgrad (E := 𝔼 n) (w k) x - V x‖ₑ) h2 fun k x hx ↦ ?_
    rw [← inner_sub_left]
    have hC : 0 ≤ C2 := (norm_nonneg _).trans (hC2 x hx)
    have hx2 : ‖X x‖ ≤ C2 := by simpa using hC2 x hx
    calc ‖⟪rgrad (E := 𝔼 n) (w k) x - V x, X x⟫‖ₑ
        = ENNReal.ofReal ‖⟪rgrad (E := 𝔼 n) (w k) x - V x, X x⟫‖ :=
          (ofReal_norm_eq_enorm _).symm
      _ ≤ ENNReal.ofReal (C2 * ‖rgrad (E := 𝔼 n) (w k) x - V x‖) :=
          ENNReal.ofReal_le_ofReal ((norm_inner_le_norm _ _).trans (by
            nlinarith [norm_nonneg (rgrad (E := 𝔼 n) (w k) x - V x), norm_nonneg (X x)]))
      _ = ENNReal.ofReal C2 * ‖rgrad (E := 𝔼 n) (w k) x - V x‖ₑ := by
          rw [ENNReal.ofReal_mul hC, ofReal_norm_eq_enorm]
  obtain ⟨hVi, hVt⟩ := integrable_tendsto_integral_of_lintegral_sq hK hGi (hmK (hV X hX'))
    (fun k x hx ↦ by simp [hXK x hx]) (fun x hx ↦ by simp [hXK x hx]) hVl
  refine ⟨hVi, ?_⟩
  have e : (fun k ↦ ∫ x, w k x * rdiv X x ∂μ) =
      fun k ↦ -∫ x, ⟪rgrad (E := 𝔼 n) (w k) x, X x⟫ ∂μ := funext fun k ↦
    integral_mul_rdiv hμ (hw k) hX1' hK hXK
  rw [e] at hUt
  exact tendsto_nhds_unique hUt hVt.neg

/-- Gradient form of the distributional inequality for the strong class. -/
theorem IsH12LocLimit.inner_rgrad_le [SigmaCompactSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {Ω : Set M} {u : M → ℝ}
    {V : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} (h : IsH12LocLimit μ Ω u V)
    (hu : AEStronglyMeasurable u (μ.restrict Ω))
    (hV : ∀ X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x, IsTestFieldOn Ω X →
      AEStronglyMeasurable (fun x ↦ ⟪V x, X x⟫) (μ.restrict Ω))
    {lam : ℝ} (hs : IsWeakSubsolution (n := n) μ Ω u lam) {φ : M → ℝ} (hφ : CMDiff ∞ φ)
    (hc : HasCompactSupport φ) (hΩ : tsupport φ ⊆ Ω) (hφ0 : ∀ x, 0 ≤ φ x) :
    ∫ x, ⟪V x, rgrad (E := 𝔼 n) φ x⟫ ∂μ ≤ lam * ∫ x, u x * φ x ∂μ :=
  (h.hasWeakGradOn hμ hu hV).inner_rgrad_le_of_isWeakSubsolution hs hφ hc hΩ hφ0

end RicciGeometry
