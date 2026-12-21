module

public import RicciGeometry.BV.DualityChart
public import RicciGeometry.BV.DualitySmooth

/-!
# One patch of the partition assembly

For one patch `W` (open, with compact closure inside
the domain of the preferred chart at `x₀` and inside `A`) and a smooth `ψ` with `tsupport ψ ⊆ W`, the
chart step is packaged as `exists_patch`: a smooth `h ≈ ψ f` supported in `W`, with an
operation `T` on smooth fields (`T = chartMollField x₀ ζ j`) such that, uniformly in the smooth fields
`X` with `|X| ≤ 1`, `T X` is a test field on `A` with `|T X| ≤ 1 + η`, `∫ h div X = ∫ ψ f div (T X)`, and
`|∫ f ⟪∇ψ, T X⟫ - ∫ f ⟪∇ψ, X⟫| ≤ δ`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter Function
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  {A : Set M}

/-- **The chart step on one patch of a partition of unity** (uniform in the field `X`). -/
theorem exists_patch (hμ : IsRiemannianVolume n M μ) (hA : IsOpen A) {x₀ : M} {W : Set M}
    (hWo : IsOpen W) (hWc : IsCompact (closure W)) (hWs : closure W ⊆ (chartAt (𝔼 n) x₀).source)
    (hWA : closure W ⊆ A) {ψ : M → ℝ} (hψ : CMDiff ∞ ψ) (hψW : tsupport ψ ⊆ W)
    {f : M → ℝ} (hf : LocallyIntegrable f μ) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ h : M → ℝ, CMDiff ∞ h ∧ (∀ z ∉ W, h z = 0) ∧ ((∀ z, ψ z * f z = 0) → ∀ z, h z = 0) ∧
      ∫⁻ z, ‖h z - ψ z * f z‖ₑ ∂μ ≤ ENNReal.ofReal δ ∧
      ∃ T : (Π z : M, TangentSpace 𝓘(ℝ, 𝔼 n) z) → (Π z : M, TangentSpace 𝓘(ℝ, 𝔼 n) z),
        ∀ X : Π z : M, TangentSpace 𝓘(ℝ, 𝔼 n) z, CMDiff ∞ (T% X) → (∀ z, ‖X z‖ ≤ 1) →
          IsTestFieldOn A (T X) ∧ (∀ z, ‖T X z‖ ≤ 1 + η) ∧
          ∫ z, h z * rdiv X z ∂μ = ∫ z, (ψ z * f z) * rdiv (T X) z ∂μ ∧
          |∫ z, f z * ⟪rgrad (E := 𝔼 n) ψ z, T X z⟫ ∂μ -
              ∫ z, f z * ⟪rgrad (E := 𝔼 n) ψ z, X z⟫ ∂μ| ≤ δ := by
  classical
  have hP : IsCompact (tsupport ψ) :=
    hWc.of_isClosed_subset (isClosed_tsupport _) (hψW.trans subset_closure)
  have hPs : tsupport ψ ⊆ (chartAt (𝔼 n) x₀).source := hψW.trans (subset_closure.trans hWs)
  have hPA : tsupport ψ ⊆ A := hψW.trans (subset_closure.trans hWA)
  obtain ⟨ζ, r, hζ, hζ01, hr, hζ1⟩ := exists_chartCutoff (n := n) hA hP hPs hPA
  have hψc : HasCompactSupport ψ := hP
  have hhI : Integrable (fun z ↦ ψ z * f z) μ := by
    simpa [mul_comm] using hf.integrable_smul_right_of_hasCompactSupport hψ.continuous hψc
  have hhP : ∀ z ∉ tsupport ψ, ψ z * f z = 0 := fun z hz ↦ by
    simp [image_eq_zero_of_notMem_tsupport hz]
  obtain ⟨e, he0, heb⟩ := exists_gradient_error hμ hP hPs hζ hζ01 hr hζ1 hf hψ subset_rfl
  obtain ⟨j₁, hj₁⟩ := norm_chartMollField_le (x₀ := x₀) hζ hζ01 hη
  obtain ⟨j₂, hj₂⟩ := chartLift_mollify_spec hμ hP hPs hhI hhP
  have hconv := tendsto_lintegral_chartLift_mollify_sub hμ hP hPs hhI hhP
  have hCP := isCompact_chartImage hP hPs
  have hO : IsOpen ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).target ∩ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm ⁻¹' W) :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀) hWo
  have hPO : (extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' tsupport ψ ⊆
      (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target ∩ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm ⁻¹' W := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source := by rw [extChartAt_source]; exact hPs hz
    refine ⟨(extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_source hz', ?_⟩
    show (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm ((extChartAt 𝓘(ℝ, 𝔼 n) x₀) z) ∈ W
    rw [(extChartAt 𝓘(ℝ, 𝔼 n) x₀).left_inv hz']; exact hψW hz
  obtain ⟨ρ, hρ, hsub⟩ := hCP.exists_cthickening_subset_open hO hPO
  have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hev : ∀ᶠ j : ℕ in atTop, (j₁ ≤ j ∧ j₂ ≤ j) ∧ 1 / ((j : ℝ) + 1) < r ∧
      1 / ((j : ℝ) + 1) < ρ ∧ e j < δ ∧
      ∫⁻ z, ‖chartLift x₀ (mollify j (chartPush (n := n) x₀ (fun z ↦ ψ z * f z))) z -
        ψ z * f z‖ₑ ∂μ < ENNReal.ofReal δ :=
    (((eventually_ge_atTop j₁).and (eventually_ge_atTop j₂)).and
      ((hlim.eventually (gt_mem_nhds hr)).and
        ((hlim.eventually (gt_mem_nhds hρ)).and
          ((he0.eventually (gt_mem_nhds hδ)).and
            (hconv.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ)))))))
  obtain ⟨j, ⟨hj1, hj2⟩, hjr, hjρ, hje, hjc⟩ := hev.exists
  obtain ⟨hsm, hsup⟩ := hj₂ j hj2
  set h := chartLift x₀ (mollify j (chartPush (n := n) x₀ (fun z ↦ ψ z * f z))) with hh
  refine ⟨h, hsm, ?_, ?_, hjc.le, chartMollField x₀ ζ j, fun X hX hX1 ↦ ?_⟩
  · intro z hz
    by_contra hne
    obtain ⟨y, hy, rfl⟩ := hsup (subset_tsupport _ hne)
    have := hsub (cthickening_mono hjρ.le _ hy)
    exact hz this.2
  · intro hz0 z
    have h0 : chartPush (n := n) x₀ (fun z ↦ ψ z * f z) = 0 := by
      funext y; simp [chartPush, hz0]
    have h1 : mollify j (chartPush (n := n) x₀ (fun z ↦ ψ z * f z)) = 0 := by
      funext y
      exact mollify_eq_zero (K := ∅) (fun y _ ↦ by simp [h0]) j (by simp)
    simp [hh, h1, chartLift]
  · refine ⟨isTestFieldOn_chartMollField hζ hX j, hj₁ j hj1 X hX hX1,
      integral_chartLift_mollify_mul_rdiv hμ hP hPs hζ hr hζ1 hhI hhP hjr hX, ?_⟩
    exact (heb j hjr X hX hX1).trans hje.le

end RicciGeometry
