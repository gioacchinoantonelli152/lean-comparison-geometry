module

public import IntermediateCurvature.Geometry.SegmentInequality3
public import IntermediateCurvature.Metric.LengthSpaceRiemannian
public import IntermediateCurvature.Foundations.RiemannianVolumeCover
public import IntermediateCurvature.Analysis.ChartIntegral

/-!
# The Cheeger–Colding segment inequality (P8; CC96 Thm 2.11, KW Thm 1.5, blueprint E-SEG)

Setting: `M` modelled on `𝔼 (m + 1)` (`n = m + 1 ≥ 2`), complete, connected, extended distance =
Riemannian distance, `μ` the Riemannian volume, `Ric ≥ m κ` (`RicciGE (m + 1) M (m * κ)`), `κ ≤ 0`.

**`segment_inequality`**: for a lower semicontinuous `f : M → ℝ≥0∞`, `p : M`, `r > 0` and
measurable `A₁, A₂ ⊆ B(p, r)`,
`∫_{A₁ × A₂} F_f ≤ c(n, κ r²) · r · (μ A₁ + μ A₂) · ∫_{B(p, 2r)} f`,
where `F_f(y₁, y₂) = segmentIntegral f y₁ y₂` is the infimum over unit-speed minimizing segments
`γ` from `y₁` to `y₂` of `∫_0^{d(y₁,y₂)} f(γ t) dt`, and `c(n, a) = segConst m a = 2 (2 cosh √(-4a))^m`.
`segment_inequality_of_continuous` is the form for continuous `f : M → ℝ` (via `ENNReal.ofReal`).

Proof: `F ≤ F_{[0,½]} + F_{[½,1]}` off a `μ ⊗ μ`-null set (uniqueness of segments off the cut locus;
all three functionals are lower semicontinuous, hence Borel); `F_{[0,½]}(y₁,y₂) ≤ F_{[½,1]}(y₂,y₁)`;
Tonelli and the upper-half estimate `lintegral_segPartInf_upper_le` (polar coordinates at `y₁`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The constant of the segment inequality in dimension `n = m + 1`, as a function of `a = κ r²`:
`2 (2 cosh √(-4a))^m`. -/
def segConst (m : ℕ) (a : ℝ) : ℝ := 2 * (2 * Real.cosh √(-4 * a)) ^ m

lemma segConst_pos (m : ℕ) (a : ℝ) : 0 < segConst m a := by
  unfold segConst
  have := Real.cosh_pos √(-4 * a)
  positivity

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]

/-- **The Cheeger–Colding segment inequality.** On a complete, connected `M^{m+1}` with
`Ric ≥ m κ` (`κ ≤ 0`) **globally**, for open-ball subsets `A₁, A₂ ⊆ B_r(p)`.

Deviation from Cheeger–Colding: `f` is assumed **lower semicontinuous** (CC96 allow
any nonnegative measurable `f`); this is used for the measurability of the segment integral. For a
function `g ≥ 0` continuous on an open ball `B`, apply it to `indicator B g`, which is LSC. -/
theorem segment_inequality [CompleteSpace M] [ConnectedSpace M] (hm : 0 < m)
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
          have key := lintegral_segPartInf_upper_le (μ := μ) hm hμ hκ hRic hfm hUx hr (hB₁p hx)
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
theorem segment_inequality_of_continuous [CompleteSpace M] [ConnectedSpace M] (hm : 0 < m)
    {μ : Measure M} (hμ : IsRiemannianVolume (m + 1) M μ) {κ : ℝ} (hκ : κ ≤ 0)
    (hRic : RicciGE (m + 1) M (m * κ)) {f : M → ℝ} (hf : Continuous f) (p : M)
    {r : ℝ} (hr : 0 < r) {A₁ A₂ : Set M} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
    (h₁ : A₁ ⊆ Metric.eball p (ENNReal.ofReal r)) (h₂ : A₂ ⊆ Metric.eball p (ENNReal.ofReal r)) :
    ∫⁻ z in A₁ ×ˢ A₂, segmentIntegral (fun y ↦ ENNReal.ofReal (f y)) z.1 z.2 ∂(μ.prod μ) ≤
      ENNReal.ofReal (segConst m (κ * r ^ 2) * r) * (μ A₁ + μ A₂) *
        ∫⁻ y in Metric.eball p (ENNReal.ofReal (2 * r)), ENNReal.ofReal (f y) ∂μ :=
  segment_inequality hm hμ hκ hRic (ENNReal.continuous_ofReal.comp hf).lowerSemicontinuous p hr
    hA₁ hA₂ h₁ h₂

end IntermediateCurvature
