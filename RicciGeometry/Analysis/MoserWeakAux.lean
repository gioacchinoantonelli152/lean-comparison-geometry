module

public import RicciGeometry.Analysis.WeakSubsolTest

/-!
# Auxiliary lemmas for the weak Moser step

* `integrable_of_le_lintegral`: integrability from a pointwise `ℝ≥0∞` bound with finite integral;
* `tendsto_lintegral_add_sq`: a sum of two `L²(K)`-null sequences is `L²(K)`-null;
* `aemeasurable_enorm_smul_add_smul`: measurability of `‖a Y + c V‖`;
* `IsH12LocLimit.lintegral_sq_lt_top`, `IsH12LocLimit.locallyIntegrableOn`.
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

/-- Integrability of a function vanishing off a compact `K`, a.e. strongly measurable on `K` and
bounded by a function with finite integral over `K`. -/
theorem integrable_of_le_lintegral {μ : Measure M} {K : Set M} (hK : IsCompact K) {f : M → ℝ}
    {D : M → ℝ≥0∞} (hf : AEStronglyMeasurable f (μ.restrict K)) (hfK : ∀ x ∉ K, f x = 0)
    (hle : ∀ᵐ x ∂μ.restrict K, ‖f x‖ₑ ≤ D x) (hD : ∫⁻ x in K, D x ∂μ < ⊤) : Integrable f μ := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  refine ⟨aestronglyMeasurable_of_vanishing hKm hf hfK, ?_⟩
  have hsupp : Function.support (fun x ↦ ‖f x‖ₑ) ⊆ K := fun x hx ↦ by
    by_contra hxK; exact hx (by simp [hfK x hxK])
  show ∫⁻ x, ‖f x‖ₑ ∂μ < ⊤
  rw [← setLIntegral_eq_of_support_subset hsupp]
  exact (lintegral_mono_ae hle).trans_lt hD

theorem ofReal_norm_sq {E : Type*} [SeminormedAddCommGroup E] (a : E) :
    ENNReal.ofReal (‖a‖ ^ 2) = ‖a‖ₑ ^ 2 := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]

theorem ofReal_sq_real (a : ℝ) : ENNReal.ofReal (a ^ 2) = ‖a‖ₑ ^ 2 := by
  rw [← ofReal_norm_sq a, Real.norm_eq_abs, sq_abs]

/-- A sum of two `L²(K)`-null sequences (the first measurable) is `L²(K)`-null. -/
theorem tendsto_lintegral_add_sq {μ : Measure M} {K : Set M} {a b : ℕ → M → ℝ≥0∞}
    (ha : ∀ j, AEMeasurable (a j) (μ.restrict K))
    (h1 : Tendsto (fun j ↦ ∫⁻ x in K, a j x ^ 2 ∂μ) atTop (𝓝 0))
    (h2 : Tendsto (fun j ↦ ∫⁻ x in K, b j x ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫⁻ x in K, (a j x + b j x) ^ 2 ∂μ) atTop (𝓝 0) := by
  have h3 : Tendsto (fun j ↦ 2 * (∫⁻ x in K, a j x ^ 2 ∂μ + ∫⁻ x in K, b j x ^ 2 ∂μ)) atTop
      (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (h1.add h2) (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ⊤))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ ↦ bot_le)
    fun j ↦ ?_
  calc ∫⁻ x in K, (a j x + b j x) ^ 2 ∂μ ≤ ∫⁻ x in K, 2 * (a j x ^ 2 + b j x ^ 2) ∂μ :=
        lintegral_mono fun x ↦ ennreal_add_sq_le _ _
    _ = _ := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left' ((ha j).pow_const 2)]

/-- Measurability of `‖a Y + c V‖` on a compact `K ⊆ Ω` for a smooth section `Y`, measurable real
functions `a, c`, and a field `V` whose pairings with test fields are measurable. -/
theorem aemeasurable_enorm_smul_add_smul [SigmaCompactSpace M] {μ : Measure M} {Ω K : Set M}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {V : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x}
    (hV : ∀ X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x, IsTestFieldOn Ω X →
      AEStronglyMeasurable (fun x ↦ ⟪V x, X x⟫) (μ.restrict Ω))
    (hVn : AEMeasurable (fun x ↦ ‖V x‖ₑ) (μ.restrict K))
    {Y : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} (hY : CMDiff ∞ (T% Y)) {a c : M → ℝ}
    (ha : AEStronglyMeasurable a (μ.restrict K)) (hc : AEStronglyMeasurable c (μ.restrict K)) :
    AEMeasurable (fun x ↦ ‖a x • Y x + c x • V x‖ₑ) (μ.restrict K) := by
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
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖a x • Y x + c x • V x‖) (μ.restrict K) := by
    have h0 : AEStronglyMeasurable
        (fun x ↦ √(a x ^ 2 * ‖Y x‖ ^ 2 + 2 * a x * c x * ⟪V x, Y x⟫ + c x ^ 2 * ‖V x‖ ^ 2))
        (μ.restrict K) :=
      Real.continuous_sqrt.comp_aestronglyMeasurable
        (((ha.pow 2).mul (hYn.pow 2).aestronglyMeasurable).add
          (((aestronglyMeasurable_const.mul ha).mul hc).mul hm1) |>.add ((hc.pow 2).mul (hVr.pow 2)))
    refine h0.congr (Eventually.of_forall fun x ↦ ?_)
    show √(a x ^ 2 * ‖Y x‖ ^ 2 + 2 * a x * c x * ⟪V x, Y x⟫ + c x ^ 2 * ‖V x‖ ^ 2) =
      ‖a x • Y x + c x • V x‖
    rw [← Real.sqrt_sq (norm_nonneg (a x • Y x + c x • V x)), norm_add_sq_real, norm_smul,
      norm_smul, real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, real_inner_comm]
    ring_nf
  simpa using hmeas.enorm

/-- If `v ∈ L²(K)` and `|H'| ≤ L` then `H ∘ v ∈ L²(K)`. -/
theorem lintegral_comp_sq_lt_top {μ : Measure M} {K : Set M} (hK : IsCompact K) [IsLocallyFiniteMeasure μ]
    {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) {L : ℝ≥0} (hL : ∀ t, ‖deriv H t‖ ≤ L) {v : M → ℝ}
    (hv2 : ∫⁻ x in K, ‖v x‖ₑ ^ 2 ∂μ < ⊤) : ∫⁻ x in K, ‖H (v x)‖ₑ ^ 2 ∂μ < ⊤ := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hpt : ∀ x, ‖H (v x)‖ₑ ^ 2 ≤ 2 * (‖H 0‖ₑ ^ 2 + (L : ℝ≥0∞) ^ 2 * ‖v x‖ₑ ^ 2) := fun x ↦ by
    have h1 : ‖H (v x)‖ₑ ≤ ‖H 0‖ₑ + L * ‖v x‖ₑ := by
      have := enorm_sub_le_of_deriv_le hH hL (v x) 0
      simp only [sub_zero] at this
      calc ‖H (v x)‖ₑ = ‖(H (v x) - H 0) + H 0‖ₑ := by rw [sub_add_cancel]
        _ ≤ ‖H (v x) - H 0‖ₑ + ‖H 0‖ₑ := enorm_add_le _ _
        _ ≤ _ := by rw [add_comm]; gcongr
    calc ‖H (v x)‖ₑ ^ 2 ≤ (‖H 0‖ₑ + L * ‖v x‖ₑ) ^ 2 := by gcongr
      _ ≤ 2 * (‖H 0‖ₑ ^ 2 + (L * ‖v x‖ₑ) ^ 2) := ennreal_add_sq_le _ _
      _ = _ := by ring
  refine (lintegral_mono fun x ↦ hpt x).trans_lt ?_
  rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left measurable_const,
    lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.coe_ne_top), setLIntegral_const]
  exact ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top (ENNReal.pow_lt_top enorm_lt_top) hK.measure_lt_top,
      ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hv2⟩)

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
/-- The limit function of an `H^{1,2}_loc` limit lies in `L²(K)` for compact `K ⊆ Ω`. -/
theorem IsH12LocLimit.lintegral_sq_lt_top {μ : Measure M} [IsLocallyFiniteMeasure μ] {Ω : Set M}
    {u : M → ℝ} {V : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} (h : IsH12LocLimit μ Ω u V) {K : Set M}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∫⁻ x in K, ‖u x‖ₑ ^ 2 ∂μ < ⊤ := by
  obtain ⟨w, hw, hlim⟩ := h
  exact lintegral_sq_lt_top_of_tendsto_continuous hK (fun k ↦ (hw k).continuous)
    (hlim K hK hKΩ).1

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
/-- The limit function of an `H^{1,2}_loc` limit is integrable on compact subsets. -/
theorem IsH12LocLimit.integrableOn {μ : Measure M} [IsLocallyFiniteMeasure μ] {Ω : Set M}
    {u : M → ℝ} {V : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} (h : IsH12LocLimit μ Ω u V) {K : Set M}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hu : AEStronglyMeasurable u (μ.restrict Ω)) :
    IntegrableOn u K μ := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hu' : AEStronglyMeasurable u (μ.restrict K) :=
    hu.mono_measure (Measure.restrict_mono hKΩ le_rfl)
  have : Integrable (K.indicator u) μ := by
    refine integrable_of_enorm_le_mul hK (d := fun x ↦ ‖u x‖ₑ) (c := 1) (by simp)
      (h.lintegral_sq_lt_top hK hKΩ)
      ((aestronglyMeasurable_indicator_iff hKm).2 hu' |>.mono_measure Measure.restrict_le_self)
      (fun x hx ↦ indicator_of_notMem hx _) fun x hx ↦ by simp [indicator_of_mem hx]
  exact (integrable_indicator_iff hKm).1 this

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
/-- A strong `H^{1,2}_loc(Ω)` limit (a.e. strongly measurable) is locally integrable on `Ω`. -/
theorem IsH12LocLimit.locallyIntegrableOn {μ : Measure M} [IsLocallyFiniteMeasure μ] {Ω : Set M}
    (hΩ : IsOpen Ω) {u : M → ℝ} {V : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x}
    (h : IsH12LocLimit μ Ω u V) (hu : AEStronglyMeasurable u (μ.restrict Ω)) :
    LocallyIntegrableOn u Ω μ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  rw [locallyIntegrableOn_iff hΩ.isLocallyClosed]
  exact fun K hKΩ hK ↦ h.integrableOn hK hKΩ hu

end RicciGeometry
