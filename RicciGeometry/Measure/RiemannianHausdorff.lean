module

public import RicciGeometry.Measure.Hausdorff
public import RicciGeometry.Measure.ChartComparison
public import IntermediateCurvature.Foundations.RiemannianVolume
public import Mathlib.Geometry.Euclidean.Volume.Measure

/-!
# The Riemannian volume is a Hausdorff measure (lecture notes, Definition 6.3 and Proposition 6.5)

Lecture notes, Definition 6.3, p. 31: the Riemannian volume of `(M, g)` is `m = μ_g = Hⁿ_{d_g}`
(`notesVolume`, with `Hⁿ` the normalized Hausdorff measure of Definition 6.1). Proposition 6.5(1):
in a chart, `m|_U = √det(g_ij) Hⁿ_E = √det(g_ij) Lⁿ`.

This file proves the **intermediate form** of Proposition 6.5(1) with Mathlib's Euclidean-normalized
Hausdorff measure `μHE[n]` (`μH[n]` scaled so that it is Lebesgue measure on `𝔼 n`):

* `isRiemannianVolume_euclideanHausdorffMeasure`: `μHE[n]` of `(M, d_g)` satisfies the chart
  characterization `IsRiemannianVolume` in every preferred chart (no completeness, no
  connectedness; chart-local form);
* `euclideanHausdorffMeasure_eq_of_isRiemannianVolume`: on a connected `M`, every Riemannian volume
  equals `μHE[n]`.

The printed form (with `Hⁿ = hausdorffMeasureNotes n`) needs the identification
`μHE[n] = ω_n 2^{-n} μH[n]` on `𝔼 n` (the isodiametric inequality); it is proved in `Measure/Isodiametric.lean` and
`Measure/EuclideanHausdorff.lean` (`hausdorffMeasureNotes_eq_volume`).

Route: the sharp chart comparison (`exists_ball_sharp_chart_comparison`) makes the linearized chart
`Ψ = A ∘ φ` bi-Lipschitz with constants `1 ± η` near each point; Hausdorff measures scale by
`(1 ± η)ⁿ` (`LipschitzOnWith.hausdorffMeasure_image_le`), `μHE[n] = volume` on `𝔼 n`, the linear
`A` scales volume by `|det A| = √det g_ij(c)`, and the density `√det g_ij` is continuous; a
countable chart cover globalizes the local comparison (`measure_le_of_forall_local_le`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory Measure
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

/-- **Definition 6.3** (p. 31): the Riemannian volume measure of a Riemannian manifold `(M, g)` of
dimension `n` is `m = μ_g = Hⁿ_{d_g}`, the normalized Hausdorff measure (Definition 6.1) of the
Riemannian distance (the extended metric of `M`, under `IsRiemannianManifold`). -/
noncomputable def notesVolume (n : ℕ) (M : Type u) [EMetricSpace M] [MeasurableSpace M]
    [BorelSpace M] : Measure M :=
  hausdorffMeasureNotes n

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [MeasurableSpace M] [BorelSpace M]

/-! ### Globalizing a local comparison of two measures in a chart -/

omit [BorelSpace M] in
/-- If `ν₁ ≤ c ν₂` on measurable subsets of some neighbourhood of every point of the domain of the
chart at `x₀`, then `ν₁ A ≤ c ν₂ A` for every measurable `A` in that domain. -/
theorem measure_le_of_forall_local_le [OpensMeasurableSpace M] (x₀ : M) {ν₁ ν₂ : Measure M}
    {c : ℝ≥0∞}
    (h : ∀ p ∈ (chartAt (𝔼 n) x₀).source, ∃ W ∈ 𝓝 p, ∀ S ⊆ W, MeasurableSet S →
      ν₁ S ≤ c * ν₂ S)
    {A : Set M} (hA : MeasurableSet A) (hAs : A ⊆ (chartAt (𝔼 n) x₀).source) :
    ν₁ A ≤ c * ν₂ A := by
  classical
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) x₀ with hφ
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  choose! W hW hWle using h
  set V : A → Set M := fun p ↦ interior (W p) ∩ (chartAt (𝔼 n) x₀).source with hV
  have hVo : ∀ p, IsOpen (V p) := fun p ↦ isOpen_interior.inter (chartAt (𝔼 n) x₀).open_source
  have hpV : ∀ p : A, (p : M) ∈ V p := fun p ↦
    ⟨mem_interior_iff_mem_nhds.2 (hW p (hAs p.2)), hAs p.2⟩
  set U : A → Set (𝔼 n) := fun p ↦ φ.target ∩ φ.symm ⁻¹' V p with hU
  have hUo : ∀ p, IsOpen (U p) := fun p ↦
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
      (hVo p)
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable U hUo
  have hsrc : ∀ q ∈ A, q ∈ φ.source := fun q hq ↦ by rw [extChartAt_source]; exact hAs hq
  have hmemU : ∀ q (hq : q ∈ A), φ q ∈ U ⟨q, hq⟩ := fun q hq ↦
    ⟨φ.map_source (hsrc q hq), by
      simp only [mem_preimage, φ.left_inv (hsrc q hq)]; exact hpV ⟨q, hq⟩⟩
  have hTne : T.Nonempty := by
    obtain ⟨q, hq⟩ := hne
    have : φ q ∈ ⋃ i ∈ T, U i := by rw [hTU]; exact mem_iUnion.2 ⟨⟨q, hq⟩, hmemU q hq⟩
    obtain ⟨i, hi, -⟩ := mem_iUnion₂.1 this
    exact ⟨i, hi⟩
  obtain ⟨f, rfl⟩ := hTc.exists_eq_range hTne
  set Vk : ℕ → Set M := fun k ↦ V (f k) with hVk
  have hcover : A ⊆ ⋃ k, Vk k := by
    intro q hq
    have : φ q ∈ ⋃ i ∈ range f, U i := by rw [hTU]; exact mem_iUnion.2 ⟨⟨q, hq⟩, hmemU q hq⟩
    obtain ⟨i, ⟨k, rfl⟩, hiq⟩ := mem_iUnion₂.1 this
    refine mem_iUnion.2 ⟨k, ?_⟩
    have h2 := hiq.2
    simp only [mem_preimage, φ.left_inv (hsrc q hq)] at h2
    exact h2
  have hVm : ∀ k, MeasurableSet (Vk k) := fun k ↦ (hVo _).measurableSet
  have hA' : A = ⋃ k, A ∩ disjointed Vk k := by
    rw [← inter_iUnion, iUnion_disjointed, inter_eq_left.2 hcover]
  have hm : ∀ k, MeasurableSet (A ∩ disjointed Vk k) := fun k ↦
    hA.inter (MeasurableSet.disjointed hVm k)
  have hd : Pairwise (Disjoint on fun k ↦ A ∩ disjointed Vk k) := fun i j hij ↦
    ((disjoint_disjointed Vk) hij).mono inter_subset_right inter_subset_right
  rw [hA', measure_iUnion hd hm, measure_iUnion hd hm, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k ↦ hWle _ (hAs (f k).2) _ ?_ (hm k)
  intro q hq
  exact interior_subset (disjointed_subset Vk k hq.2).1

omit [BorelSpace M] in
/-- If, for every `ε > 0`, `ν₁ ≤ (1 + ε) ν₂` on measurable subsets of some neighbourhood of every
point of the domain of the chart at `x₀`, then `ν₁ A ≤ ν₂ A` for every measurable `A` in that
domain. -/
theorem measure_le_of_forall_local_le_one_add [OpensMeasurableSpace M] (x₀ : M)
    {ν₁ ν₂ : Measure M}
    (h : ∀ ε > (0 : ℝ), ∀ p ∈ (chartAt (𝔼 n) x₀).source, ∃ W ∈ 𝓝 p, ∀ S ⊆ W, MeasurableSet S →
      ν₁ S ≤ ENNReal.ofReal (1 + ε) * ν₂ S)
    {A : Set M} (hA : MeasurableSet A) (hAs : A ⊆ (chartAt (𝔼 n) x₀).source) :
    ν₁ A ≤ ν₂ A := by
  have h1 : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (1 + ε)) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (1 + ε)) (𝓝 0) (𝓝 (ENNReal.ofReal (1 + 0))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.add tendsto_id)
    simpa using this.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (1 + ε) * ν₂ A) (𝓝[>] 0) (𝓝 (ν₂ A)) := by
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inl one_ne_zero)
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε ↦
    measure_le_of_forall_local_le x₀ (h ε hε) hA hAs)

/-! ### The local comparison -/

variable [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

/-- **Local comparison of `μHE[n]` with the chart measure.** Near every point `p` of the domain of
the chart at `x₀`, for `0 < η < 1`, on measurable `S`:
`μHE[n] S ≤ (1 + η)ⁿ / (1 - η) · ν S` and `ν S ≤ (1 + η) / (1 - η)ⁿ · μHE[n] S`, where
`ν S = ∫_{φ(S)} √det g_ij` is the chart measure. -/
theorem exists_nhds_euclideanHausdorffMeasure_chartMeasure_le (x₀ : M) {p : M}
    (hp : p ∈ (chartAt (𝔼 n) x₀).source) {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    ∃ W ∈ 𝓝 p, ∀ S ⊆ W, MeasurableSet S →
      μHE[n] S ≤ ENNReal.ofReal ((1 + η) ^ n / (1 - η)) * chartMeasure (n := n) x₀ S ∧
      chartMeasure (n := n) x₀ S ≤ ENNReal.ofReal ((1 + η) / (1 - η) ^ n) * μHE[n] S := by
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) x₀ with hφ
  have hp' : p ∈ φ.source := by rwa [extChartAt_source]
  set c := φ p with hcdef
  have hc : c ∈ φ.target := φ.map_source hp'
  obtain ⟨A, hA, hdet⟩ := exists_chartLinearIsometry x₀ hc
  obtain ⟨ρ, hρ, hρsub, hcmp⟩ := exists_ball_sharp_chart_comparison x₀ hc hη
  set g₀ := √(chartGram x₀ c).det with hg₀
  have hg₀pos : 0 < g₀ := Real.sqrt_pos.2 (det_chartGram_pos hc)
  have hcont : ContinuousAt (fun y ↦ √(chartGram x₀ y).det) c :=
    ((contDiffOn_sqrt_det_chartGram x₀).contDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hc)).continuousAt
  obtain ⟨ρ', hρ', hρ'b⟩ := Metric.mem_nhds_iff.1
    (hcont.preimage_mem_nhds (ball_mem_nhds g₀ (mul_pos hη hg₀pos)))
  set ρ₂ := min ρ ρ' with hρ₂
  have hball : ball c ρ₂ ⊆ ball c ρ := ball_subset_ball (min_le_left _ _)
  set W := (chartAt (𝔼 n) x₀).source ∩ φ ⁻¹' ball c ρ₂ with hW
  have hWn : W ∈ 𝓝 p := inter_mem ((chartAt (𝔼 n) x₀).open_source.mem_nhds hp)
    ((continuousAt_extChartAt' hp').preimage_mem_nhds (ball_mem_nhds _ (lt_min hρ hρ')))
  refine ⟨W, hWn, fun S hSW hS ↦ ?_⟩
  have hSsrc : S ⊆ φ.source := fun q hq ↦ by rw [extChartAt_source]; exact (hSW hq).1
  have hWsrc : ∀ q ∈ W, q ∈ φ.source := fun q hq ↦ by rw [extChartAt_source]; exact hq.1
  set A' : (𝔼 n) →L[ℝ] (𝔼 n) := (A : (𝔼 n) →L[ℝ] (𝔼 n)) with hA'
  -- the sharp comparison on `W`
  have hsq : ∀ a b : 𝔼 n, √(chartMetric x₀ c (a - b) (a - b)) = ‖A' (a - b)‖ := fun a b ↦ by
    rw [← hA, Real.sqrt_sq (norm_nonneg _)]
    rfl
  have hcmpW : ∀ q₁ ∈ W, ∀ q₂ ∈ W,
      ENNReal.ofReal ((1 - η) * ‖A' (φ q₁ - φ q₂)‖) ≤ edist q₁ q₂ ∧
      edist q₁ q₂ ≤ ENNReal.ofReal ((1 + η) * ‖A' (φ q₁ - φ q₂)‖) := by
    intro q₁ h₁ q₂ h₂
    have := hcmp (φ q₁) (hball h₁.2) (φ q₂) (hball h₂.2)
    rwa [hsq, φ.left_inv (hWsrc q₁ h₁), φ.left_inv (hWsrc q₂ h₂)] at this
  set Ψ : M → 𝔼 n := fun q ↦ A' (φ q) with hΨ
  have h1η : 0 < 1 - η := by linarith
  -- `Ψ` is `(1 - η)⁻¹`-Lipschitz on `W`
  have hΨlip : LipschitzOnWith (Real.toNNReal (1 - η)⁻¹) Ψ W := by
    intro q₁ h₁ q₂ h₂
    rw [edist_eq_enorm_sub, ← ofReal_norm, hΨ]
    simp only
    rw [← map_sub]
    have h := (hcmpW q₁ h₁ q₂ h₂).1
    calc ENNReal.ofReal ‖A' (φ q₁ - φ q₂)‖
        = ENNReal.ofReal (1 - η)⁻¹ * ENNReal.ofReal ((1 - η) * ‖A' (φ q₁ - φ q₂)‖) := by
          rw [← ENNReal.ofReal_mul (inv_pos.2 h1η).le, ← mul_assoc, inv_mul_cancel₀ h1η.ne',
            one_mul]
      _ ≤ ENNReal.ofReal (1 - η)⁻¹ * edist q₁ q₂ := by gcongr
      _ = _ := rfl
  -- the inverse is `(1 + η)`-Lipschitz on `Ψ '' W`
  set G : (𝔼 n) → M := fun y ↦ φ.symm (A.symm y) with hG
  have hGΨ : ∀ q ∈ φ.source, G (Ψ q) = q := fun q hq ↦ by
    simp only [hG, hΨ, hA']
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, φ.left_inv hq]
  have hGlip : LipschitzOnWith (Real.toNNReal (1 + η)) G (Ψ '' W) := by
    rintro _ ⟨q₁, h₁, rfl⟩ _ ⟨q₂, h₂, rfl⟩
    rw [hGΨ q₁ (hWsrc q₁ h₁), hGΨ q₂ (hWsrc q₂ h₂)]
    have h := (hcmpW q₁ h₁ q₂ h₂).2
    calc edist q₁ q₂ ≤ ENNReal.ofReal ((1 + η) * ‖A' (φ q₁ - φ q₂)‖) := h
      _ = ENNReal.ofReal (1 + η) * edist (Ψ q₁) (Ψ q₂) := by
          rw [ENNReal.ofReal_mul (by linarith), edist_eq_enorm_sub, ← ofReal_norm, hΨ]
          simp only
          rw [← map_sub]
      _ = _ := rfl
  have hGimg : G '' (Ψ '' S) = S := by
    rw [image_image]
    conv_rhs => rw [← image_id S]
    exact image_congr fun q hq ↦ hGΨ q (hSsrc hq)
  -- Hausdorff measure comparisons
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hH1 : μH[n] (Ψ '' S) ≤ ENNReal.ofReal ((1 - η)⁻¹ ^ n) * μH[n] S := by
    have := (hΨlip.mono hSW).hausdorffMeasure_image_le hn0
    refine this.trans_eq ?_
    congr 1
    rw [ENNReal.rpow_natCast]
    exact (ENNReal.ofReal_pow (inv_pos.2 h1η).le _).symm
  have hH2 : μH[n] S ≤ ENNReal.ofReal ((1 + η) ^ n) * μH[n] (Ψ '' S) := by
    have := (hGlip.mono (image_mono hSW)).hausdorffMeasure_image_le hn0
    rw [hGimg] at this
    refine this.trans_eq ?_
    congr 1
    rw [ENNReal.rpow_natCast]
    exact (ENNReal.ofReal_pow (by linarith : (0:ℝ) ≤ 1 + η) _).symm
  -- `μHE` versions
  set κ := addHaarScalarFactor (volume : Measure (𝔼 n)) μH[n] with hκ
  have hEM : ∀ T : Set M, (μHE[n] : Measure M) T = (κ : ℝ≥0∞) * μH[n] T := fun T ↦ by
    rw [euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul]
  have hEE : ∀ T : Set (𝔼 n), (μHE[n] : Measure (𝔼 n)) T = (κ : ℝ≥0∞) * μH[n] T := fun T ↦ by
    rw [euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul]
  have hE1 : μHE[n] (Ψ '' S) ≤ ENNReal.ofReal ((1 - η)⁻¹ ^ n) * μHE[n] S := by
    rw [hEE, hEM, mul_left_comm]; gcongr
  have hE2 : μHE[n] S ≤ ENNReal.ofReal ((1 + η) ^ n) * μHE[n] (Ψ '' S) := by
    rw [hEE, hEM, mul_left_comm]; gcongr
  -- the Euclidean side
  have hφS : MeasurableSet (φ '' S) := measurableSet_extChartAt_image x₀ hS hSsrc
  have hvol : μHE[n] (Ψ '' S) = ENNReal.ofReal g₀ * volume (φ '' S) := by
    have h1 : Ψ '' S = A' '' (φ '' S) := by rw [image_image]
    rw [h1, EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
      addHaar_image_continuousLinearMap, ← ContinuousLinearMap.det, hA', hdet]
  -- the density side
  have hdens : ∀ y ∈ φ '' S, |√(chartGram x₀ y).det - g₀| < η * g₀ := by
    rintro _ ⟨q, hq, rfl⟩
    have := hρ'b (ball_subset_ball (min_le_right ρ ρ') (hSW hq).2)
    rwa [mem_preimage, mem_ball, Real.dist_eq] at this
  have hν : chartMeasure (n := n) x₀ S =
      ∫⁻ y in φ '' S, ENNReal.ofReal √(chartGram x₀ y).det := chartMeasure_apply x₀ hS hSsrc
  have hν1 : chartMeasure (n := n) x₀ S ≤ ENNReal.ofReal ((1 + η) * g₀) * volume (φ '' S) := by
    rw [hν, ← setLIntegral_const]
    refine setLIntegral_mono' hφS fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
    have := hdens y hy
    rw [abs_lt] at this
    nlinarith
  have hν2 : ENNReal.ofReal ((1 - η) * g₀) * volume (φ '' S) ≤ chartMeasure (n := n) x₀ S := by
    rw [hν, ← setLIntegral_const]
    refine setLIntegral_mono' hφS fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
    have := hdens y hy
    rw [abs_lt] at this
    nlinarith
  constructor
  · -- `μHE S ≤ (1+η)ⁿ μHE(Ψ S) = (1+η)ⁿ g₀ vol ≤ (1+η)ⁿ/(1-η) ν S`
    calc μHE[n] S ≤ ENNReal.ofReal ((1 + η) ^ n) * μHE[n] (Ψ '' S) := hE2
      _ = ENNReal.ofReal ((1 + η) ^ n) * (ENNReal.ofReal g₀ * volume (φ '' S)) := by rw [hvol]
      _ = ENNReal.ofReal ((1 + η) ^ n / (1 - η)) *
            (ENNReal.ofReal ((1 - η) * g₀) * volume (φ '' S)) := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          field_simp
      _ ≤ _ := by gcongr
  · -- `ν S ≤ (1+η) g₀ vol = (1+η) μHE(Ψ S) ≤ (1+η)/(1-η)ⁿ μHE S`
    calc chartMeasure (n := n) x₀ S ≤ ENNReal.ofReal ((1 + η) * g₀) * volume (φ '' S) := hν1
      _ = ENNReal.ofReal (1 + η) * μHE[n] (Ψ '' S) := by
          rw [hvol, ← mul_assoc, ← ENNReal.ofReal_mul (by linarith)]
      _ ≤ ENNReal.ofReal (1 + η) * (ENNReal.ofReal ((1 - η)⁻¹ ^ n) * μHE[n] S) := by gcongr
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith)]
          congr 2
          rw [inv_pow, div_eq_mul_inv]

/-- For every `ε > 0` there is `η ∈ (0, 1)` with `(1 + η)ⁿ / (1 - η) ≤ 1 + ε` and
`(1 + η) / (1 - η)ⁿ ≤ 1 + ε`. -/
theorem exists_eta_factor_le (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ (1 + η) ^ n / (1 - η) ≤ 1 + ε ∧ (1 + η) / (1 - η) ^ n ≤ 1 + ε := by
  have hc1 : ContinuousAt (fun η : ℝ ↦ (1 + η) ^ n / (1 - η)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have hc2 : ContinuousAt (fun η : ℝ ↦ (1 + η) / (1 - η) ^ n) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have e1 : ∀ᶠ η in 𝓝 (0 : ℝ), (1 + η) ^ n / (1 - η) < 1 + ε :=
    hc1.eventually (gt_mem_nhds (by norm_num; linarith))
  have e2 : ∀ᶠ η in 𝓝 (0 : ℝ), (1 + η) / (1 - η) ^ n < 1 + ε :=
    hc2.eventually (gt_mem_nhds (by norm_num; linarith))
  have e3 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨η, ⟨h1, h2⟩, h3⟩ :=
    (e3.and ((e1.and e2).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨η, h1, h2, h3.1.le, h3.2.le⟩

/-- **Proposition 6.5(1), intermediate form (μHE).** On a Riemannian manifold `M` (modelled on
`𝔼 n`, extended metric = Riemannian distance), Mathlib's Euclidean-normalized Hausdorff measure
`μHE[n]` of `(M, d_g)` is a Riemannian volume: in every preferred chart `φ_x` and for measurable
`A ⊆ dom φ_x`, `μHE[n] A = ∫_{φ_x(A)} √det g_ij dLⁿ`. No completeness or connectedness. -/
theorem isRiemannianVolume_euclideanHausdorffMeasure :
    IsRiemannianVolume n M (μHE[n] : Measure M) := by
  intro x A hA hAx
  rw [← chartMeasure_apply x hA hAx]
  have hAs : A ⊆ (chartAt (𝔼 n) x).source := by rwa [extChartAt_source] at hAx
  apply le_antisymm
  · refine measure_le_of_forall_local_le_one_add x (fun ε hε p hp ↦ ?_) hA hAs
    obtain ⟨η, hη, hη1, h1, -⟩ := exists_eta_factor_le n hε
    obtain ⟨W, hW, hWS⟩ := exists_nhds_euclideanHausdorffMeasure_chartMeasure_le x hp hη hη1
    exact ⟨W, hW, fun S hS hSm ↦ (hWS S hS hSm).1.trans (by gcongr)⟩
  · refine measure_le_of_forall_local_le_one_add x (fun ε hε p hp ↦ ?_) hA hAs
    obtain ⟨η, hη, hη1, -, h2⟩ := exists_eta_factor_le n hε
    obtain ⟨W, hW, hWS⟩ := exists_nhds_euclideanHausdorffMeasure_chartMeasure_le x hp hη hη1
    exact ⟨W, hW, fun S hS hSm ↦ (hWS S hS hSm).2.trans (by gcongr)⟩

/-- **Proposition 6.5(1), intermediate form, uniqueness.** On a connected Riemannian
manifold, every Riemannian volume equals `μHE[n]` of `(M, d_g)`. -/
theorem euclideanHausdorffMeasure_eq_of_isRiemannianVolume [ConnectedSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) : μ = μHE[n] :=
  isRiemannianVolume_unique_aux hμ isRiemannianVolume_euclideanHausdorffMeasure

end RicciGeometry
