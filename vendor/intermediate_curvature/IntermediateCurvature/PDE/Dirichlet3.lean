module

public import IntermediateCurvature.PDE.Dirichlet2
public import IntermediateCurvature.Analysis.BochnerPointwise

/-!
# Gluing the chart representatives; harmonicity

* `IsChartRep U F ũ`: for every `x₀`, `ũ x₀` is smooth on `φ(U ∩ dom φ)` and Lebesgue-a.e. equal
  there to `F ∘ φ⁻¹` (`φ = extChartAt x₀`).
* `glueFn ũ z = ũ z (φ_z z)`: the glued function. It agrees with `ũ x₀ ∘ φ_{x₀}` on
  `U ∩ dom φ_{x₀}` (`glueFn_eqOn`), is smooth on `U` (`contMDiffOn_glueFn`), and equals `F`
  `μ`-a.e. on `U` (`ae_glueFn`).
* `rlap_eq_zero_of_weak`: a function smooth on `U`, a.e. equal on `U` to a weakly harmonic `F`
  (`∫ F Δf dμ = 0` for test functions `f` on `U`), is harmonic on `U`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- Smooth chart representatives `ũ x₀` of `F` on `U`. -/
def IsChartRep (U : Set M) (F : M → ℝ) (ũ : M → (𝔼 n) → ℝ) : Prop :=
  ∀ x₀ : M, ContDiffOn ℝ ∞ (ũ x₀) (chartΩ (n := n) x₀ U) ∧
    ∀ᵐ y, y ∈ chartΩ (n := n) x₀ U → ũ x₀ y = (F ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y

/-- The glued function `z ↦ ũ z (φ_z z)`. -/
def glueFn (ũ : M → (𝔼 n) → ℝ) (z : M) : ℝ := ũ z (extChartAt 𝓘(ℝ, 𝔼 n) z z)

section Glue

variable {U : Set M} {F : M → ℝ} {ũ : M → (𝔼 n) → ℝ}

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] in
theorem mem_chartΩ_of_mem {x₀ z : M} (hz : z ∈ U ∩ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source) :
    extChartAt 𝓘(ℝ, 𝔼 n) x₀ z ∈ chartΩ (n := n) x₀ U :=
  ⟨(extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_source hz.2, by
    rw [mem_preimage, (extChartAt 𝓘(ℝ, 𝔼 n) x₀).left_inv hz.2]; exact hz.1⟩

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] in
theorem IsChartRep.contMDiffAt (hR : IsChartRep U F ũ) (hU : IsOpen U) (x₀ : M) {z : M}
    (hz : z ∈ U ∩ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source) :
    ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (fun w ↦ ũ x₀ (extChartAt 𝓘(ℝ, 𝔼 n) x₀ w)) z := by
  have hzs : z ∈ (chartAt (𝔼 n) x₀).source := by rw [← extChartAt_source (I := 𝓘(ℝ, 𝔼 n))]; exact hz.2
  exact ((hR x₀).1.contDiffAt ((isOpen_chartΩ x₀ hU).mem_nhds
    (mem_chartΩ_of_mem hz))).comp_contMDiffAt (contMDiffAt_extChartAt' hzs)

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] in
theorem IsChartRep.continuousOn (hR : IsChartRep U F ũ) (hU : IsOpen U) (x₀ : M) :
    ContinuousOn (fun w ↦ ũ x₀ (extChartAt 𝓘(ℝ, 𝔼 n) x₀ w))
      (U ∩ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source) := fun _ hz ↦
  (hR.contMDiffAt hU x₀ hz).continuousAt.continuousWithinAt

theorem IsChartRep.ae_eq (hμ : IsRiemannianVolume n M μ) (hR : IsChartRep U F ũ) (x₀ : M) :
    ∀ᵐ z ∂μ, z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source → z ∈ U →
      ũ x₀ (extChartAt 𝓘(ℝ, 𝔼 n) x₀ z) = F z := by
  refine ae_source_of_ae_chart hμ x₀ (P := fun z ↦ z ∈ U → ũ x₀ (extChartAt 𝓘(ℝ, 𝔼 n) x₀ z) = F z) ?_
  filter_upwards [(hR x₀).2] with y hy hyT hyU
  rw [(extChartAt 𝓘(ℝ, 𝔼 n) x₀).right_inv hyT]
  exact hy ⟨hyT, hyU⟩

/-- Representatives in two charts agree on the overlap. -/
theorem IsChartRep.eqOn (hμ : IsRiemannianVolume n M μ) (hR : IsChartRep U F ũ) (hU : IsOpen U)
    (x₁ x₂ : M) :
    EqOn (fun z ↦ ũ x₁ (extChartAt 𝓘(ℝ, 𝔼 n) x₁ z)) (fun z ↦ ũ x₂ (extChartAt 𝓘(ℝ, 𝔼 n) x₂ z))
      (U ∩ (extChartAt 𝓘(ℝ, 𝔼 n) x₁).source ∩ (extChartAt 𝓘(ℝ, 𝔼 n) x₂).source) := by
  have := isOpenPosMeasure_of_isRiemannianVolume hμ
  have hO : IsOpen (U ∩ (extChartAt 𝓘(ℝ, 𝔼 n) x₁).source ∩ (extChartAt 𝓘(ℝ, 𝔼 n) x₂).source) :=
    (hU.inter (isOpen_extChartAt_source x₁)).inter (isOpen_extChartAt_source x₂)
  refine Measure.eqOn_open_of_ae_eq (μ := μ) ?_ hO ((hR.continuousOn hU x₁).mono inter_subset_left)
    ((hR.continuousOn hU x₂).mono fun z hz ↦ ⟨hz.1.1, hz.2⟩)
  refine (ae_restrict_iff' hO.measurableSet).2 ?_
  filter_upwards [hR.ae_eq hμ x₁, hR.ae_eq hμ x₂] with z h1 h2 hz
  rw [h1 hz.1.2 hz.1.1, h2 hz.2 hz.1.1]

theorem glueFn_eqOn (hμ : IsRiemannianVolume n M μ) (hR : IsChartRep U F ũ) (hU : IsOpen U)
    (x₀ : M) : EqOn (glueFn ũ) (fun z ↦ ũ x₀ (extChartAt 𝓘(ℝ, 𝔼 n) x₀ z))
      (U ∩ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source) := fun z hz ↦
  hR.eqOn hμ hU z x₀ ⟨⟨hz.1, mem_extChartAt_source z⟩, hz.2⟩

theorem contMDiffOn_glueFn (hμ : IsRiemannianVolume n M μ) (hR : IsChartRep U F ũ)
    (hU : IsOpen U) : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (glueFn ũ) U := by
  intro z hz
  have hz' : z ∈ U ∩ (extChartAt 𝓘(ℝ, 𝔼 n) z).source := ⟨hz, mem_extChartAt_source z⟩
  refine ((hR.contMDiffAt hU z hz').congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(hU.inter (isOpen_extChartAt_source z)).mem_nhds hz'] with w hw
  exact glueFn_eqOn hμ hR hU z hw

theorem ae_glueFn [SigmaCompactSpace M] (hμ : IsRiemannianVolume n M μ) (hR : IsChartRep U F ũ)
    (hU : IsOpen U) : ∀ᵐ z ∂μ, z ∈ U → glueFn ũ z = F z := by
  refine ae_of_forall_nhds fun z _ ↦ ⟨(extChartAt 𝓘(ℝ, 𝔼 n) z).source,
    (isOpen_extChartAt_source z).mem_nhds (mem_extChartAt_source z), ?_⟩
  filter_upwards [hR.ae_eq hμ z] with w hw hws hwU
  rw [glueFn_eqOn hμ hR hU z ⟨hwU, hws⟩]
  exact hw hws hwU

end Glue

/-! ### Harmonicity -/

omit [MeasurableSpace M] [BorelSpace M] in
theorem rlap_eq_zero_of_notMem_tsupport {f : M → ℝ} {x : M} (hx : x ∉ tsupport f) :
    rlap (𝔼 n) f x = 0 := by
  have h0 : rgrad (E := 𝔼 n) (fun _ : M ↦ (0 : ℝ)) = 0 :=
    funext fun y ↦ rgrad_eq_zero_of_notMem_tsupport (E := 𝔼 n) (f := fun _ : M ↦ (0 : ℝ))
      (by rw [show (fun _ : M ↦ (0 : ℝ)) = 0 from rfl, tsupport_zero]; exact notMem_empty y)
  rw [rlap_congr (contMDiffAt_const (c := (0 : ℝ))) (notMem_tsupport_iff_eventuallyEq.mp hx),
    rlap_eq, h0]
  exact rdiv_zero x

/-- A function smooth on `U`, a.e. equal on `U` to a weakly harmonic `F`, is harmonic on `U`. -/
theorem rlap_eq_zero_of_weak [SigmaCompactSpace M] (hμ : IsRiemannianVolume n M μ) {U : Set M}
    (hU : IsOpen U) {u F : M → ℝ} (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u U)
    (hae : ∀ᵐ z ∂μ, z ∈ U → u z = F z)
    (hweak : ∀ f, IsTestFnOn (𝔼 n) U f → ∫ z, F z * rlap (𝔼 n) f z ∂μ = 0) :
    ∀ z ∈ U, rlap (𝔼 n) u z = 0 := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have := isOpenPosMeasure_of_isRiemannianVolume hμ
  intro z hz
  obtain ⟨η, hη, hηc, hηU, -, W, hWo, hzW, hη1⟩ :=
    exists_cutoff_manifold (E := 𝔼 n) isCompact_singleton hU (singleton_subset_iff.2 hz)
  have hWU : W ⊆ U := fun x hx ↦ hηU (subset_tsupport _ (by simp [hη1 x hx]))
  set v : M → ℝ := fun x ↦ η x * u x with hvdef
  have hv : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ v := contMDiff_mul_of_tsupport hU hη hηU hu
  have hvc : HasCompactSupport v := hηc.mul_right
  have hvu : ∀ x ∈ W, v x = u x := fun x hx ↦ by simp [hvdef, hη1 x hx]
  -- `Δv = 0` a.e. on `W`
  have hW0 : ∀ᵐ x ∂μ, x ∈ W → rlap (𝔼 n) v x = 0 := by
    refine hWo.ae_eq_zero_of_integral_contMDiff_smul_eq_zero (I := 𝓘(ℝ, 𝔼 n))
      ((continuous_rlap (hv.of_le (by simp))).locallyIntegrable.locallyIntegrableOn _)
      fun g hg hgc hgW ↦ ?_
    have g1 := integral_mul_rlap hμ (hg.of_le (by simp)) (hv.of_le (by simp)) hgc
      fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
    have g2 := integral_mul_rlap hμ (hv.of_le (by simp)) (hg.of_le (by simp)) hvc
      fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
    have g3 : ∫ x, v x * rlap (𝔼 n) g x ∂μ = ∫ x, F x * rlap (𝔼 n) g x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      by_cases hxg : x ∈ tsupport g
      · rw [hvu x (hgW hxg), hx (hWU (hgW hxg))]
      · simp [rlap_eq_zero_of_notMem_tsupport hxg]
    have g4 := hweak g ⟨hg, hgc, hgW.trans hWU⟩
    show ∫ x, g x * rlap (𝔼 n) v x ∂μ = 0
    rw [g1]
    have g5 : ∫ x, ⟪rgrad (E := 𝔼 n) g x, rgrad (E := 𝔼 n) v x⟫ ∂μ =
        ∫ x, ⟪rgrad (E := 𝔼 n) v x, rgrad (E := 𝔼 n) g x⟫ ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_comm _ _)
    rw [g5, ← g2, g3, g4]
  have hWeq : EqOn (rlap (𝔼 n) v) 0 W :=
    Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hWo.measurableSet).2 hW0) hWo
      (continuous_rlap (hv.of_le (by simp))).continuousOn continuousOn_const
  have hloc : u =ᶠ[𝓝 z] v := by
    filter_upwards [hWo.mem_nhds (hzW (mem_singleton z))] with x hx
    exact (hvu x hx).symm
  rw [rlap_congr ((hv z).of_le (by simp)) hloc]
  exact hWeq (hzW (mem_singleton z))

end IntermediateCurvature.PDE
