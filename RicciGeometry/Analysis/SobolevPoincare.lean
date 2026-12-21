module

public import RicciGeometry.Analysis.Poincare
public import RicciGeometry.Analysis.SobolevFaberKrahn
public import IntermediateCurvature.Analysis.CurvatureIdentity
public import IntermediateCurvature.Analysis.BochnerPointwise
public import IntermediateCurvature.Analysis.LipCalculus

/-!
# The local Faber–Krahn inequality on a Riemannian manifold

Setting (as in `RicciGeometry.Analysis.Poincare`): `M` modelled on `𝔼 n`, `n ≥ 1`, complete and
**connected**, extended distance = Riemannian distance, `μ` the Riemannian volume,
`Ric ≥ (n − 1)k` (`RicciGE n M ((n − 1) * k)`), `k ≤ 0`, and a scale `R > 0` with `k R² ≥ −1`.

* `continuous_norm_rgrad_of_two`: `|∇u|` is continuous for `u` of class `C²`;
* `lintegral_lintegral_abs_sub_le_of_two`: the double-integral bound of Corollary 14.3 for `C²`
  functions (the proof of `RicciGeometry.lintegral_lintegral_abs_sub_le_of_connected`, which only
  uses `C¹` and the continuity of `|∇u|`);
* `sobDbl n`, `sobPoinc n`: doubling and Poincaré constants valid at the radii `t ≤ 4R`, resp.
  `t ≤ 2R`, when `k R² ≥ −1`;
* `integral_le_fk` (**local Faber–Krahn inequality**, supporting lemma): for `w ≥ 0` of class `C²`
  with compact support, vanishing off a measurable `Ω ⊆ B_R(p)`,
  `∫ w ≤ K (|Ω| / |B_R(p)|)^{1/ν} (R ∫ |∇w| + ∫ w)` with `K = fkConst (sobDbl n) (sobPoinc n)`,
  `ν = log₂ (sobDbl n)`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The doubling constant used for the Sobolev inequality (valid at the radii `t ≤ 4R` when
`k R² ≥ −1`). -/
def sobDbl (n : ℕ) : ℝ := max (2 ^ n * Real.cosh 8 ^ (n - 1)) 4

/-- The Poincaré constant used for the Sobolev inequality (valid at the radii `t ≤ 2R` when
`k R² ≥ −1`). -/
def sobPoinc (n : ℕ) : ℝ := 2 * (2 * (2 * Real.cosh 4) ^ (n - 1))

theorem four_le_sobDbl (n : ℕ) : 4 ≤ sobDbl n := le_max_right _ _

theorem sobPoinc_nonneg (n : ℕ) : 0 ≤ sobPoinc n := by
  unfold sobPoinc; have := Real.cosh_pos 4; positivity

theorem cosh_sqrt_le {a b : ℝ} (hb : 0 ≤ b) (h : a ≤ b ^ 2) : Real.cosh √a ≤ Real.cosh b := by
  rw [Real.cosh_le_cosh, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hb]
  exact Real.sqrt_le_iff.2 ⟨hb, h⟩

theorem doublingConst_le_sobDbl (n : ℕ) {k R : ℝ} (hkR : -1 ≤ k * R ^ 2) :
    doublingConst n k (4 * R) ≤ sobDbl n := by
  refine le_trans ?_ (le_max_left _ _)
  unfold doublingConst
  gcongr
  exact cosh_sqrt_le (by norm_num) (by nlinarith)

theorem segConst_le_sobPoinc {m : ℕ} {κ t R : ℝ} (hκ : κ ≤ 0) (ht : 0 ≤ t) (htR : t ≤ 2 * R)
    (hkR : -1 ≤ κ * R ^ 2) : 2 * segConst m (κ * t ^ 2) ≤ sobPoinc (m + 1) := by
  unfold segConst sobPoinc
  rw [Nat.add_sub_cancel]
  gcongr
  refine cosh_sqrt_le (by norm_num) ?_
  have : t ^ 2 ≤ (2 * R) ^ 2 := by gcongr
  nlinarith [mul_le_mul_of_nonpos_left this hκ]

section Manifold

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- `|∇u|` is continuous for `u` of class `C²`. -/
theorem continuous_norm_rgrad_of_two [T2Space M] {u : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) 2 u) :
    Continuous fun y ↦ ‖rgrad (E := 𝔼 n) u y‖ := by
  have h : Continuous fun y ↦ ⟪rgrad (E := 𝔼 n) u y, rgrad (E := 𝔼 n) u y⟫ :=
    continuous_iff_continuousAt.2 fun y ↦
      (contMDiffAt_inner_two (contMDiffAt_rgrad (k := 1) le_rfl (hu y))
        (contMDiffAt_rgrad (k := 1) le_rfl (hu y))).continuousAt
  refine h.sqrt.congr fun y ↦ ?_
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n)
  (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- `∇u = 0` off the topological support of `u`. -/
theorem norm_rgrad_eq_zero_of_notMem_tsupport {u : M → ℝ} {y : M} (hy : y ∉ tsupport u) :
    ‖rgrad (E := 𝔼 n) u y‖ = 0 := by
  rw [IntermediateCurvature.rgrad_eq_zero_of_notMem_tsupport hy, norm_zero]

end Manifold

section Poincare

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]

/-- The double-integral bound of Corollary 14.3 for `C²` functions (connected `M`). -/
theorem lintegral_lintegral_abs_sub_le_of_two [CompleteSpace M] [ConnectedSpace M]
    {μ : Measure M} (hμ : IsRiemannianVolume (m + 1) M μ) {κ : ℝ} (hκ : κ ≤ 0)
    (hRic : RicciGE (m + 1) M (m * κ)) {u : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ, ℝ) 2 u) (p : M) {R : ℝ} (hR : 0 < R) :
    ∫⁻ x in eball p (ENNReal.ofReal R), ∫⁻ y in eball p (ENNReal.ofReal R),
        ENNReal.ofReal |u x - u y| ∂μ ∂μ ≤
      ENNReal.ofReal (segConst m (κ * R ^ 2) * R) *
        (μ (eball p (ENNReal.ofReal R)) + μ (eball p (ENNReal.ofReal R))) *
        ∫⁻ y in eball p (ENNReal.ofReal (2 * R)),
          ENNReal.ofReal ‖rgrad (E := 𝔼 (m + 1)) u y‖ ∂μ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 (m + 1)) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hseg := segment_inequality_of_continuous_all hμ hκ hRic (continuous_norm_rgrad_of_two hu)
    p hR isOpen_eball.measurableSet isOpen_eball.measurableSet subset_rfl subset_rfl
  refine le_trans (le_of_eq ?_) ((setLIntegral_mono' (isOpen_eball.measurableSet.prod
    isOpen_eball.measurableSet) fun z _ ↦
      ofReal_abs_sub_le_segmentIntegral (hu.of_le (by norm_num)) z.1 z.2).trans hseg)
  have hmeas : Measurable fun z : M × M ↦ ENNReal.ofReal |u z.1 - u z.2| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ((hu.continuous.measurable.comp measurable_fst).sub
        (hu.continuous.measurable.comp measurable_snd)))
  rw [← Measure.prod_restrict, lintegral_prod _ hmeas.aemeasurable]

end Poincare

section FaberKrahn

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M]

/-- Balls have positive finite volume (connected complete `M`). -/
theorem measure_eball_lt_top_of_connected {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    (x : M) (t : ℝ) : μ (eball x (ENNReal.ofReal t)) ≠ ⊤ := by
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  exact ((measure_mono eball_subset_closedEBall).trans_lt
    (isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) x
      ENNReal.ofReal_ne_top).measure_lt_top).ne

/-- The double-integral Poincaré inequality in the form consumed by the Faber–Krahn lemma, at the
radii `t ≤ 2R`, for `C²` functions. -/
theorem lintegral_lintegral_abs_sub_le_sobPoinc (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {R : ℝ} (hkR : -1 ≤ k * R ^ 2) {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) 2 u)
    (z : M) {t : ℝ} (ht : 0 < t) (htR : t ≤ 2 * R) :
    ∫⁻ x in eball z (ENNReal.ofReal t), ∫⁻ y in eball z (ENNReal.ofReal t),
        ENNReal.ofReal |u x - u y| ∂μ ∂μ ≤
      ENNReal.ofReal (sobPoinc n * t) * μ (eball z (ENNReal.ofReal t)) *
        ∫⁻ y in eball z (ENNReal.ofReal (2 * t)), ENNReal.ofReal ‖rgrad (E := 𝔼 n) u y‖ ∂μ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hRic' : RicciGE (m + 1) M (m * k) := by
    have e : (((m + 1 : ℕ) : ℝ) - 1) * k = m * k := by push_cast; ring
    rwa [e] at hRic
  have h := lintegral_lintegral_abs_sub_le_of_two hμ hk hRic' hu z ht
  refine h.trans ?_
  have hc := segConst_le_sobPoinc (m := m) hk ht.le htR hkR
  rw [← two_mul, ← mul_assoc]
  gcongr
  have := segConst_pos m (k * t ^ 2)
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (mul_nonneg this.le ht.le)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-- **Local Faber–Krahn inequality** on `M` (supporting lemma for the local Sobolev inequality).
Let `w ≥ 0` be `C²` with compact support, vanishing off a measurable `Ω ⊆ B_R(p)`. Then
`∫ w ≤ K (|Ω| / |B_R(p)|)^{1/ν} (R ∫ |∇w| + ∫ w)`, `K = fkConst (sobDbl n) (sobPoinc n)`,
`ν = log₂ (sobDbl n)`, provided `k R² ≥ −1`. -/
theorem integral_le_fk (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {p : M} {R : ℝ} (hR : 0 < R) (hkR : -1 ≤ k * R ^ 2) {w : M → ℝ}
    (hw : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) 2 w) (hw0 : ∀ x, 0 ≤ w x) (hwc : HasCompactSupport w)
    {Ω : Set M} (hΩ : MeasurableSet Ω) (hΩB : Ω ⊆ eball p (ENNReal.ofReal R))
    (hwΩ : ∀ x ∉ Ω, w x = 0) :
    ∫ x, w x ∂μ ≤ fkConst (sobDbl n) (sobPoinc n) *
      (μ.real Ω / μ.real (eball p (ENNReal.ofReal R))) ^ (1 / Real.logb 2 (sobDbl n)) *
        (R * ∫ x, ‖rgrad (E := 𝔼 n) w x‖ ∂μ + ∫ x, w x ∂μ) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hgc : Continuous fun y ↦ ‖rgrad (E := 𝔼 n) w y‖ := continuous_norm_rgrad_of_two hw
  have hgs : HasCompactSupport fun y ↦ ‖rgrad (E := 𝔼 n) w y‖ :=
    hwc.mono' fun y hy ↦ by
      by_contra h
      exact hy (norm_rgrad_eq_zero_of_notMem_tsupport h)
  have hwi : Integrable w μ := hw.continuous.integrable_of_hasCompactSupport hwc
  have hgi : Integrable (fun y ↦ ‖rgrad (E := 𝔼 n) w y‖) μ := hgc.integrable_of_hasCompactSupport hgs
  have hWe : ∫ x, w x ∂μ = (∫⁻ x, ENNReal.ofReal (w x) ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hw0) hwi.aestronglyMeasurable
  have hGe : ∫ x, ‖rgrad (E := 𝔼 n) w x‖ ∂μ =
      (∫⁻ x, ENNReal.ofReal ‖rgrad (E := 𝔼 n) w x‖ ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
      hgi.aestronglyMeasurable
  rw [hWe, hGe]
  have hDν := doublingConst_le_sobDbl n hkR
  refine toReal_lintegral_le_fk hw.continuous hw0
    (ENNReal.measurable_ofReal.comp hgc.measurable) hΩ hwΩ hR hΩB (four_le_sobDbl n)
    (sobPoinc_nonneg n) (fun x t ht htR ↦ ?_) (fun x t ht ↦ measure_eball_pos hμ x ht)
    (measure_eball_lt_top_of_connected hμ) (fun z t ht htR ↦
      lintegral_lintegral_abs_sub_le_sobPoinc hn hk hRic hμ hkR hw z ht htR)
    ?_ ?_
  · refine (measure_eball_two_mul_le_of_connected hn hk hRic hμ x ht htR).trans ?_
    gcongr
  · rw [← ofReal_integral_eq_lintegral_ofReal hwi (Eventually.of_forall hw0)]
    exact ENNReal.ofReal_ne_top
  · show ∫⁻ x, ENNReal.ofReal ‖rgrad (E := 𝔼 n) w x‖ ∂μ ≠ ⊤
    rw [← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall fun _ ↦ norm_nonneg _)]
    exact ENNReal.ofReal_ne_top

end FaberKrahn

end RicciGeometry
