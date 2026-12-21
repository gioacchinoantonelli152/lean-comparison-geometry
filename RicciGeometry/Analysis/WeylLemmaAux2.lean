module

public import RicciGeometry.Analysis.WeylLemmaAux

/-!
# Weyl's lemma, chart transfer

Lecture notes, proof of Theorem 12.5 (Weyl's lemma).
For `b` locally Lipschitz on an open `Ω` and `p ∈ Ω`:

* `exists_chart_lipschitzOn`: `b ∘ φ_p⁻¹` is Lipschitz on a Euclidean ball `B` in the chart at `p`;
* `integral_inner_rgrad_pullFn_eq`: for `ψ` a test function in `B`, the Riemannian pairing
  `∫ ⟪∇b, ∇(ψ ∘ φ_p)⟫ dμ` equals `∫ ⟪A ∇H, ∇ψ⟫ dy` (`A = √det g · g^{ij}`), where `H` is any function
  equal to `b ∘ φ_p⁻¹` on `B` and Lipschitz (the a.e. gradient of `H` is the weak gradient);
* `isWeakSolutionOn_of_integral_mul_rlap_eq_zero`: if `∫ b Δφ = 0` for all test functions `φ` in
  `Ω`, then `H` is a weak solution of `div (A ∇H) = 0` on `B`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

omit [CompleteSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] in
include n in
/-- A function locally Lipschitz on an open `Ω` is, at `p ∈ Ω`, Lipschitz in the chart at `p` on a
Euclidean ball `B` centred at `φ_p p`, contained in the chart target, with `φ_p⁻¹(B) ⊆ Ω`. -/
theorem exists_chart_lipschitzOn {Ω : Set M} (hΩ : IsOpen Ω) {b : M → ℝ}
    (hb : LocallyLipschitzOn Ω b) {p : M} (hp : p ∈ Ω) :
    ∃ ρ > (0 : ℝ), ball (extChartAt 𝓘(ℝ, 𝔼 n) p p) ρ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) p).target ∧
      (∀ a ∈ ball (extChartAt 𝓘(ℝ, 𝔼 n) p p) ρ, (extChartAt 𝓘(ℝ, 𝔼 n) p).symm a ∈ Ω) ∧
      ∃ L : ℝ≥0, LipschitzOnWith L (b ∘ (extChartAt 𝓘(ℝ, 𝔼 n) p).symm)
        (ball (extChartAt 𝓘(ℝ, 𝔼 n) p p) ρ) := by
  obtain ⟨K, t, ht, hlip⟩ := hb hp
  rw [hΩ.nhdsWithin_eq hp] at ht
  obtain ⟨ρ, hρ, hsub, hU, hmet⟩ := exists_ball_chart_good (E := 𝔼 n) p (inter_mem ht (hΩ.mem_nhds hp))
  refine ⟨ρ, hρ, hsub, fun a ha ↦ (hU a ha).2, ?_⟩
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) p with hφ
  obtain ⟨K', hK', hK'v⟩ := exists_tnorm_le (E := 𝔼 n) (M := M) p
  set C : ℝ≥0 := ⟨√2 * K', by positivity⟩ with hC
  refine ⟨K * C, fun a ha c hc ↦ ?_⟩
  have h1 := edist_extChartAt_symm_le hsub (fun a ha v ↦ (hmet a ha v).1) ha hc
  have h2 : ENNReal.ofReal (√2 * cutNorm p (c - a)) ≤ C * edist a c := by
    rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity), norm_sub_rev]
    refine ENNReal.ofReal_le_ofReal ?_
    show √2 * cutNorm p (c - a) ≤ √2 * K' * ‖c - a‖
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK'v _) (Real.sqrt_nonneg _)
  calc edist ((b ∘ φ.symm) a) ((b ∘ φ.symm) c) ≤ K * edist (φ.symm a) (φ.symm c) :=
        hlip (hU a ha).1 (hU c hc).1
    _ ≤ K * (C * edist a c) := by gcongr; exact h1.trans h2
    _ = ((K * C : ℝ≥0) : ℝ≥0∞) * edist a c := by rw [ENNReal.coe_mul, mul_assoc]

omit [CompleteSpace M] [ConnectedSpace M] [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
/-- **Integration in a chart, a.e.-measurable version** of `integral_eq_chart`. -/
theorem integral_eq_chart_of_aestronglyMeasurable (hμ : IsRiemannianVolume n M μ) (x₀ : M)
    {h : M → ℝ} (hh : AEStronglyMeasurable h μ)
    (h0 : ∀ z ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source, h z = 0) :
    ∫ z, h z ∂μ = ∫ y in (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target,
      √(chartGram x₀ y).det * h ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) := by
  have htm : MeasurableSet (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
    (isOpen_extChartAt_target x₀).measurableSet
  have hsm : MeasurableSet (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source :=
    (isOpen_extChartAt_source x₀).measurableSet
  have hae : AEMeasurable (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm
      ((volume.restrict (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target).withDensity
        fun y ↦ ENNReal.ofReal √(chartGram (n := n) x₀ y).det) :=
    ((continuousOn_extChartAt_symm x₀).aemeasurable htm).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hρ : AEMeasurable (fun y ↦ ENNReal.ofReal √(chartGram (n := n) x₀ y).det)
      (volume.restrict (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (contDiffOn_sqrt_det_chartGram (M := M) x₀).continuousOn).aemeasurable htm
  have hi : AEStronglyMeasurable ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).source.indicator h)
      (chartMeasure (n := n) x₀) := by
    refine (aestronglyMeasurable_indicator_iff hsm).2 ?_
    rw [← restrict_extChartAt_source_eq hμ x₀]
    exact hh.restrict
  have e : (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source.indicator h = h := by
    funext z
    by_cases hz : z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz, h0 z hz]
  rw [e] at hi
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0, restrict_extChartAt_source_eq hμ x₀,
    setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  rw [chartMeasure] at hi ⊢
  rw [integral_map hae hi,
    integral_withDensity_eq_integral_toReal_smul₀ hρ (Eventually.of_forall fun _ ↦
      ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

omit [CompleteSpace M] [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
/-- **The Riemannian pairing in a chart for a Lipschitz function.** If `b ∘ φ_p⁻¹ = H` on an open
`B` in the chart target, `H` Lipschitz, and `ψ` is a test function in `B`, then
`∫ ⟪∇b, ∇(ψ ∘ φ_p)⟫ dμ = ∫ ⟪A ∇H, ∇ψ⟫ dy`. -/
theorem integral_inner_rgrad_pullFn_eq (hμ : IsRiemannianVolume n M μ) (p : M) {b : M → ℝ}
    {H : (𝔼 n) → ℝ} {L : ℝ≥0} (hH : LipschitzWith L H) {B : Set (𝔼 n)} (hBo : IsOpen B)
    (hBT : B ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) p).target)
    (hbH : ∀ y ∈ B, b ((extChartAt 𝓘(ℝ, 𝔼 n) p).symm y) = H y) {ψ : (𝔼 n) → ℝ}
    (hψ : IsTestFunctionOn B ψ) :
    ∫ z, ⟪rgrad (E := 𝔼 n) b z, rgrad (E := 𝔼 n) (pullFn p ψ) z⟫ ∂μ =
      ∫ y, ⟪chartA p y (gradient H y), gradient ψ y⟫ := by
  set Ψ := extChartAt 𝓘(ℝ, 𝔼 n) p with hΨ
  set U : Set M := Ψ.source ∩ Ψ ⁻¹' B with hU
  have hBU : B ⊆ chartΩ (n := n) p U := fun y hy ↦
    ⟨hBT hy, Ψ.map_target (hBT hy), by rw [mem_preimage, Ψ.right_inv (hBT hy)]; exact hy⟩
  have hP := isTestFnOn_pullFn p (U := U) (hψ.mono hBU)
  have hψT : tsupport ψ ⊆ Ψ.target := hψ.2.2.trans hBT
  have hsub := tsupport_pullFn_subset p hψ.2.1 hψT
  have hsrc : Ψ.symm '' tsupport ψ ⊆ Ψ.source := by
    rintro _ ⟨y, hy, rfl⟩; exact Ψ.map_target (hψT hy)
  have h0 : ∀ z ∉ Ψ.source,
      ⟪rgrad (E := 𝔼 n) b z, rgrad (E := 𝔼 n) (pullFn p ψ) z⟫ = 0 := by
    intro z hz
    rw [IntermediateCurvature.rgrad_eq_zero_of_notMem_tsupport (E := 𝔼 n) (fun h ↦ hz (hsrc (hsub h))), inner_zero_right]
  have hgψ0 : ∀ y ∉ tsupport ψ, gradient ψ y = 0 := fun y hy ↦ by
    rw [(notMem_tsupport_iff_eventuallyEq.mp hy).gradient_eq]; simp [gradient]
  have hR : ∫ y, ⟪chartA p y (gradient H y), gradient ψ y⟫ =
      ∫ y in Ψ.target, ⟪chartA p y (gradient H y), gradient ψ y⟫ := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
    rw [hgψ0 y fun h ↦ hy (hψT h), inner_zero_right]
  rw [integral_eq_chart_of_aestronglyMeasurable hμ p (aestronglyMeasurable_inner_rgrad _ _) h0, hR]
  refine setIntegral_congr_ae (isOpen_extChartAt_target p).measurableSet ?_
  filter_upwards [hH.ae_differentiableAt (μ := volume)] with y hyd hy
  by_cases hyt : y ∈ tsupport ψ
  · have hyB : y ∈ B := hψ.2.2 hyt
    have hb : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) b (Ψ.symm y) := by
      have hx : Ψ.symm y ∈ Ψ.source := Ψ.map_target hy
      have h1 : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) Ψ (Ψ.symm y) :=
        mdifferentiableAt_extChartAt (by rwa [← extChartAt_source (I := 𝓘(ℝ, 𝔼 n))])
      have h2 : DifferentiableAt ℝ H (Ψ (Ψ.symm y)) := by rwa [Ψ.right_inv hy]
      refine (h2.comp_mdifferentiableAt h1).congr_of_eventuallyEq ?_
      filter_upwards [extChartAt_source_mem_nhds' hx,
        (continuousAt_extChartAt' (I := 𝓘(ℝ, 𝔼 n)) hx).preimage_mem_nhds
          (hBo.mem_nhds (by rwa [Ψ.right_inv hy]))] with x' hx' hxB
      have := hbH _ hxB
      rw [Ψ.left_inv hx'] at this
      exact this
    have hφm : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) (pullFn p ψ) (Ψ.symm y) :=
      hP.1.mdifferentiableAt (by simp)
    have hgb : gradient (b ∘ Ψ.symm) y = gradient H y := by
      refine Filter.EventuallyEq.gradient_eq ?_
      filter_upwards [hBo.mem_nhds hyB] with y' hy'
      exact hbH y' hy'
    rw [inner_rgrad_eq_chart hy hb hφm, gradient_pullFn_comp p ψ hy, hgb, chartA,
      smul_apply, real_inner_smul_left]
  · rw [hgψ0 y hyt, inner_zero_right]
    have : Ψ.symm y ∉ tsupport (pullFn p ψ) := by
      intro h
      obtain ⟨y', hy', hyy⟩ := hsub h
      have := congrArg Ψ hyy
      rw [Ψ.right_inv (hψT hy'), Ψ.right_inv hy] at this
      exact hyt (this ▸ hy')
    rw [IntermediateCurvature.rgrad_eq_zero_of_notMem_tsupport (E := 𝔼 n) this, inner_zero_right, mul_zero]

omit [CompleteSpace M] [ConnectedSpace M] [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
/-- The pull-back to `M` of a test function in a ball of the chart is a test function in any open
set containing the chart preimage of the ball. -/
theorem isTestFnOn_pullFn_of_ball (p : M) {Ω : Set M} {B : Set (𝔼 n)}
    (hBT : B ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) p).target)
    (hBΩ : ∀ a ∈ B, (extChartAt 𝓘(ℝ, 𝔼 n) p).symm a ∈ Ω) {ψ : (𝔼 n) → ℝ}
    (hψ : IsTestFunctionOn B ψ) : IsTestFnOn (𝔼 n) Ω (pullFn p ψ) := by
  set Ψ := extChartAt 𝓘(ℝ, 𝔼 n) p with hΨ
  have hBU : B ⊆ chartΩ (n := n) p (Ψ.source ∩ Ψ ⁻¹' B) := fun y hy ↦
    ⟨hBT hy, Ψ.map_target (hBT hy), by rw [mem_preimage, Ψ.right_inv (hBT hy)]; exact hy⟩
  have hP := isTestFnOn_pullFn p (U := Ψ.source ∩ Ψ ⁻¹' B) (hψ.mono hBU)
  have hsub := tsupport_pullFn_subset p hψ.2.1 (hψ.2.2.trans hBT)
  exact ⟨hP.1, hP.2.1, hsub.trans (by
    rintro _ ⟨y, hy, rfl⟩; exact hBΩ y (hψ.2.2 hy))⟩

/-- **Chart transfer of the weak equation.** Let `b` be locally Lipschitz on the open `Ω` with
`∫ b Δφ = 0` for all test functions `φ` in `Ω`, and `p ∈ Ω`. In the chart at `p` there is a ball `B`
and a Lipschitz `H` equal to `b ∘ φ_p⁻¹` on `B` which is a weak solution of `div (A ∇H) = 0` on `B`
(weak gradient `∇H`, `A = √det g · g^{ij}`). -/
theorem exists_isWeakSolutionOn_chart (hμ : IsRiemannianVolume n M μ) {Ω : Set M}
    (hΩ : IsOpen Ω) {b : M → ℝ} (hb : LocallyLipschitzOn Ω b)
    (hW : ∀ φ : M → ℝ, CMDiff ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ y, b y * rlap (𝔼 n) φ y ∂μ = 0) {p : M} (hp : p ∈ Ω) :
    ∃ ρ > (0 : ℝ), ∃ H : (𝔼 n) → ℝ, (∃ L : ℝ≥0, LipschitzWith L H) ∧
      ball (extChartAt 𝓘(ℝ, 𝔼 n) p p) ρ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) p).target ∧
      (∀ y ∈ ball (extChartAt 𝓘(ℝ, 𝔼 n) p p) ρ, b ((extChartAt 𝓘(ℝ, 𝔼 n) p).symm y) = H y) ∧
      IsWeakSolutionOn (ball (extChartAt 𝓘(ℝ, 𝔼 n) p p) ρ) (chartA p) H (gradient H) := by
  obtain ⟨ρ, hρ, hsub, hΩB, L, hlip⟩ := exists_chart_lipschitzOn (n := n) hΩ hb hp
  obtain ⟨H, ⟨L', hH⟩, hEq⟩ := exists_lipschitzWith_ext hlip
  have hbH : ∀ y ∈ ball (extChartAt 𝓘(ℝ, 𝔼 n) p p) ρ,
      b ((extChartAt 𝓘(ℝ, 𝔼 n) p).symm y) = H y := fun y hy ↦ hEq hy
  refine ⟨ρ, hρ, H, ⟨L', hH⟩, hsub, hbH, hasWeakGradOn_gradient hH _,
    memLpLoc_two_of_lipschitzWith hH _, memLpLoc_two_gradient hH _, fun ψ hψ ↦ ?_⟩
  have hP := isTestFnOn_pullFn_of_ball (n := n) p hsub hΩB hψ
  have hG := integral_mul_rlap_eq_neg_integral_inner hμ hΩ hb hP.1 hP.2.1 hP.2.2
  rw [hW _ hP.1 hP.2.1 hP.2.2] at hG
  rw [← integral_inner_rgrad_pullFn_eq hμ p hH isOpen_ball hsub hbH hψ]
  linarith

end RicciGeometry
