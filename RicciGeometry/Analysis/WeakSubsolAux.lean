module

public import RicciGeometry.Analysis.WeakSobolevChain

/-!
# Auxiliary `L²`-pairing lemmas for the test-class extension

* `IsTestFieldOn.smul_of_zero_off`: a smooth function vanishing off a compact `K ⊆ Ω` times a smooth
  section is a test field;
* `integrable_of_enorm_le_mul`, `tendsto_integral_of_enorm_le_mul`: Cauchy–Schwarz convergence of
  integrals of products of `L²(K)` functions;
* `lintegral_sq_lt_top_of_tendsto_smooth`: the limit function of a smooth `L²(K)` approximation is
  in `L²(K)`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] in
/-- A smooth function vanishing off a compact `K ⊆ Ω` times a smooth section is a test field. -/
theorem IsTestFieldOn.smul_of_zero_off {Ω K : Set M} {ψ : M → ℝ}
    {Y : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hψ : CMDiff ∞ ψ) (hY : CMDiff ∞ (T% Y)) (hψK : ∀ x ∉ K, ψ x = 0) :
    IsTestFieldOn Ω (ψ • Y) :=
  ⟨fun z ↦ (hψ z).smul_section (hY z), K, hK, hKΩ, fun x hx ↦ by simp [hψK x hx]⟩

/-- A function a.e. strongly measurable on a measurable `K` and vanishing off `K` is a.e. strongly
measurable. -/
theorem aestronglyMeasurable_of_vanishing {μ : Measure M} {K : Set M}
    (hKm : MeasurableSet K) {f : M → ℝ} (hf : AEStronglyMeasurable f (μ.restrict K))
    (hfK : ∀ x ∉ K, f x = 0) : AEStronglyMeasurable f μ := by
  have := (aestronglyMeasurable_indicator_iff hKm).2 hf
  convert this using 1
  funext x
  by_cases hx : x ∈ K <;> simp [hx, hfK]

/-- Integrability of a function dominated by `c · d` on a compact set, `d ∈ L²(K)`. -/
theorem integrable_of_enorm_le_mul 
    {μ : Measure M} {K : Set M} (hK : IsCompact K) [IsLocallyFiniteMeasure μ]
    {f : M → ℝ} {d : M → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hd : ∫⁻ x in K, d x ^ 2 ∂μ < ⊤) 
    (hf : AEStronglyMeasurable f (μ.restrict K))
    (hfK : ∀ x ∉ K, f x = 0) (hle : ∀ x ∈ K, ‖f x‖ₑ ≤ c * d x) : Integrable f μ := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  refine ⟨aestronglyMeasurable_of_vanishing hKm hf hfK, ?_⟩
  have hsupp : Function.support (fun x ↦ ‖f x‖ₑ) ⊆ K := fun x hx ↦ by
    by_contra hxK; exact hx (by simp [hfK x hxK])
  show ∫⁻ x, ‖f x‖ₑ ∂μ < ⊤
  rw [← setLIntegral_eq_of_support_subset hsupp]
  have hd1 : ∀ x, d x ≤ 1 + d x ^ 2 := fun x ↦ by
    rcases le_total (d x) 1 with h | h
    · exact h.trans le_self_add
    · have h2 : d x ≤ d x ^ 2 := by
        calc d x = d x * 1 := (mul_one _).symm
          _ ≤ d x * d x := by gcongr
          _ = d x ^ 2 := (sq _).symm
      exact h2.trans le_add_self
  have hKfin : μ K < ⊤ := hK.measure_lt_top
  calc ∫⁻ x in K, ‖f x‖ₑ ∂μ ≤ ∫⁻ x in K, c * (1 + d x ^ 2) ∂μ :=
        setLIntegral_mono' hKm fun x hx ↦ (hle x hx).trans (by gcongr; exact hd1 x)
    _ = c * (1 * μ K + ∫⁻ x in K, d x ^ 2 ∂μ) := by
        rw [lintegral_const_mul' _ _ hc, lintegral_add_left measurable_const, setLIntegral_const]
    _ < ⊤ := ENNReal.mul_lt_top hc.lt_top (ENNReal.add_lt_top.2 ⟨by simpa using hKfin, hd⟩)

/-- **Cauchy–Schwarz convergence of integrals.** If `|P_k - Q| ≤ d · e_k` on a compact `K` (all
vanishing off `K`), `d ∈ L²(K)` and `e_k → 0` in `L²(K)`, then `Q` is integrable and `∫ P_k → ∫ Q`. -/
theorem tendsto_integral_of_enorm_le_mul 
    {μ : Measure M} {K : Set M} (hK : IsCompact K) [IsLocallyFiniteMeasure μ]
    {d : M → ℝ≥0∞} {e : ℕ → M → ℝ≥0∞} (hd : AEMeasurable d (μ.restrict K))
    (hd2 : ∫⁻ x in K, d x ^ 2 ∂μ < ⊤) (he : ∀ k, AEMeasurable (e k) (μ.restrict K))
    (hlim : Tendsto (fun k ↦ ∫⁻ x in K, e k x ^ 2 ∂μ) atTop (𝓝 0))
    {P : ℕ → M → ℝ} {Q : M → ℝ} (hP : ∀ k, Integrable (P k) μ)
    (hQ : AEStronglyMeasurable Q μ) (hPK : ∀ k, ∀ x ∉ K, P k x = 0) (hQK : ∀ x ∉ K, Q x = 0)
    (hle : ∀ k, ∀ x ∈ K, ‖P k x - Q x‖ₑ ≤ d x * e k x) :
    Integrable Q μ ∧ Tendsto (fun k ↦ ∫ x, P k x ∂μ) atTop (𝓝 (∫ x, Q x ∂μ)) := by
  have hsupp : ∀ k, Function.support (fun x ↦ ‖P k x - Q x‖ₑ) ⊆ K := fun k x hx ↦ by
    by_contra hxK; exact hx (by simp [hPK k x hxK, hQK x hxK])
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hCS : ∀ k, ∫⁻ x, ‖P k x - Q x‖ₑ ∂μ ≤
      (∫⁻ x in K, d x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x in K, e k x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
    intro k
    rw [← setLIntegral_eq_of_support_subset (hsupp k)]
    refine (setLIntegral_mono' hKm (hle k)).trans ?_
    have := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict K)
      (Real.HolderConjugate.two_two) hd (he k)
    simpa [ENNReal.rpow_two] using this
  have hL1 : Tendsto (fun k ↦ ∫⁻ x, ‖P k x - Q x‖ₑ ∂μ) atTop (𝓝 0) := by
    have h1 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hlim
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h1
    have h2 := ENNReal.Tendsto.const_mul h1
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (y := 1 / 2) (by norm_num) hd2.ne))
    rw [mul_zero] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ bot_le) hCS
  refine ⟨?_, tendsto_integral_of_L1 Q hQ (Eventually.of_forall hP) hL1⟩
  obtain ⟨k, hk⟩ := (hL1.eventually (gt_mem_nhds (ENNReal.zero_lt_top))).exists
  have hDi : Integrable (fun x ↦ P k x - Q x) μ := ⟨(hP k).aestronglyMeasurable.sub hQ, hk⟩
  exact ((hP k).sub hDi).congr (Eventually.of_forall fun x ↦ by simp)

/-- A constant multiple of an `L²(K)`-null sequence is `L²(K)`-null. -/
theorem tendsto_lintegral_const_mul_sq {μ : Measure M} {K : Set M} {d : ℕ → M → ℝ≥0∞}
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (h : Tendsto (fun k ↦ ∫⁻ x in K, d k x ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫⁻ x in K, (c * d k x) ^ 2 ∂μ) atTop (𝓝 0) := by
  have := ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.pow_ne_top hc : c ^ 2 ≠ ⊤))
  rw [mul_zero] at this
  refine this.congr fun k ↦ ?_
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc)]
  exact lintegral_congr fun x ↦ by ring

/-- The `L²(K)`-limit of continuous functions lies in `L²(K)`. -/
theorem lintegral_sq_lt_top_of_tendsto_continuous {μ : Measure M} [IsLocallyFiniteMeasure μ]
    {K : Set M} (hK : IsCompact K) {w : ℕ → M → ℝ} (hw : ∀ k, Continuous (w k)) {u : M → ℝ}
    (h : Tendsto (fun k ↦ ∫⁻ x in K, ‖w k x - u x‖ₑ ^ 2 ∂μ) atTop (𝓝 0)) :
    ∫⁻ x in K, ‖u x‖ₑ ^ 2 ∂μ < ⊤ := by
  obtain ⟨k, hk⟩ := (h.eventually (gt_mem_nhds (zero_lt_one' ℝ≥0∞))).exists
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hw k).continuousOn
  have hpt : ∀ x ∈ K, ‖u x‖ₑ ^ 2 ≤ 2 * ‖w k x - u x‖ₑ ^ 2 + 2 * (ENNReal.ofReal C) ^ 2 := by
    intro x hx
    have h1 : ‖u x‖ₑ ≤ ‖w k x - u x‖ₑ + ENNReal.ofReal C := by
      calc ‖u x‖ₑ = ‖w k x - (w k x - u x)‖ₑ := by rw [sub_sub_cancel]
        _ ≤ ‖w k x‖ₑ + ‖w k x - u x‖ₑ := enorm_sub_le
        _ ≤ _ := by
          rw [add_comm]
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hC x hx)
    calc ‖u x‖ₑ ^ 2 ≤ (‖w k x - u x‖ₑ + ENNReal.ofReal C) ^ 2 := by gcongr
      _ ≤ _ := by
        have := ennreal_add_sq_le ‖w k x - u x‖ₑ (ENNReal.ofReal C)
        simpa [mul_add] using this
  calc ∫⁻ x in K, ‖u x‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ x in K, (2 * ‖w k x - u x‖ₑ ^ 2 + 2 * (ENNReal.ofReal C) ^ 2) ∂μ :=
        setLIntegral_mono' hKm hpt
    _ = 2 * ∫⁻ x in K, ‖w k x - u x‖ₑ ^ 2 ∂μ + 2 * (ENNReal.ofReal C) ^ 2 * μ K := by
      rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by simp),
        setLIntegral_const]
    _ < ⊤ := by
        refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
        · exact ENNReal.mul_lt_top (by simp) (hk.trans ENNReal.one_lt_top)
        · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp)
            (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)) hK.measure_lt_top

/-- From a norm bound to an extended-norm bound. -/
theorem enorm_le_ofReal_mul_enorm {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {a : E} {b : F} {C : ℝ} (h : ‖a‖ ≤ C * ‖b‖) :
    ‖a‖ₑ ≤ ENNReal.ofReal C * ‖b‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul' (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

/-- A nonnegative bound for a continuous real function on a compact set. -/
theorem exists_nonneg_bound_of_continuous {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {f : X → ℝ} (hf : Continuous f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun x hx ↦ (hC x hx).trans (le_max_left _ _)⟩

/-- A smooth function equal to `1` on a compact `K ⊆ Ω` (`Ω` open) and vanishing off a compact
subset of `Ω`. -/
theorem exists_cutoff_of_compact [SigmaCompactSpace M] {K Ω : Set M} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    ∃ ζ : M → ℝ, CMDiff ∞ ζ ∧ (∀ x ∈ K, ζ x = 1) ∧
      ∃ K' : Set M, IsCompact K' ∧ K' ⊆ Ω ∧ ∀ x ∉ K', ζ x = 0 := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  obtain ⟨K', hK', hKint, hK'Ω⟩ := exists_compact_between hK hΩ hKΩ
  obtain ⟨f, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓘(ℝ, 𝔼 n)) (n := (⊤ : ℕ∞)) hK.isClosed hKint
  exact ⟨f, f.contMDiff, fun x hx ↦ h1.self_of_nhdsSet x hx, K', hK', hK'Ω, h0⟩

/-- Measurability of `‖Y - c V‖` on a compact `K ⊆ Ω` for a smooth section `Y`, a measurable real
function `c`, and a field `V` whose pairings with test fields are measurable. -/
theorem aemeasurable_enorm_sub_smul [SigmaCompactSpace M] {μ : Measure M} {Ω K : Set M}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {V : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x}
    (hV : ∀ X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x, IsTestFieldOn Ω X →
      AEStronglyMeasurable (fun x ↦ ⟪V x, X x⟫) (μ.restrict Ω))
    (hVn : AEMeasurable (fun x ↦ ‖V x‖ₑ) (μ.restrict K))
    {Y : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} (hY : CMDiff ∞ (T% Y)) {c : M → ℝ}
    (hc : AEStronglyMeasurable c (μ.restrict K)) :
    AEMeasurable (fun x ↦ ‖Y x - c x • V x‖ₑ) (μ.restrict K) := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  obtain ⟨ζ, hζ, hζ1, K', hK', hK'Ω, hζ0⟩ := exists_cutoff_of_compact (n := n) hK hΩ hKΩ
  have tf := IsTestFieldOn.smul_of_zero_off hK' hK'Ω hζ hY hζ0
  have hm1 : AEStronglyMeasurable (fun x ↦ ⟪V x, Y x⟫) (μ.restrict K) :=
    ((hV _ tf).mono_measure (Measure.restrict_mono hKΩ le_rfl)).congr
      ((ae_restrict_iff' hKm).2 (Eventually.of_forall fun x hx ↦ by
        simp [hζ1 x hx]))
  have hVr : AEStronglyMeasurable (fun x ↦ ‖V x‖) (μ.restrict K) := by
    simpa using hVn.ennreal_toReal.aestronglyMeasurable
  have hY1 : CMDiff 1 (T% Y) := hY.of_le (by simp)
  have hYn : Continuous fun x ↦ ‖Y x‖ := by
    have e : (fun x ↦ ‖Y x‖) = fun x ↦ √⟪Y x, Y x⟫ := funext fun x ↦ norm_eq_sqrt_real_inner _
    rw [e]; exact (continuous_inner_sections hY1 hY1).sqrt
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖Y x - c x • V x‖) (μ.restrict K) := by
    have h0 : AEStronglyMeasurable
        (fun x ↦ √(‖Y x‖ ^ 2 - 2 * c x * ⟪V x, Y x⟫ + c x ^ 2 * ‖V x‖ ^ 2)) (μ.restrict K) :=
      Real.continuous_sqrt.comp_aestronglyMeasurable
        (((hYn.pow 2).aestronglyMeasurable.sub
          ((aestronglyMeasurable_const.mul hc).mul hm1)).add ((hc.pow 2).mul (hVr.pow 2)))
    refine h0.congr (Eventually.of_forall fun x ↦ ?_)
    show √(‖Y x‖ ^ 2 - 2 * c x * ⟪V x, Y x⟫ + c x ^ 2 * ‖V x‖ ^ 2) = ‖Y x - c x • V x‖
    rw [← Real.sqrt_sq (norm_nonneg (Y x - c x • V x)), norm_sub_sq_real, real_inner_smul_right,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_comm]
    ring_nf
  simpa using hmeas.enorm

end RicciGeometry
