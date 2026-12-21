module

public import RicciGeometry.BV.Duality
public import RicciGeometry.BV.Subadditive

/-!
# Duality: `∫ f div X ≤ |Df|(A)` (easy half; Theorem 6.12 (1))

For `f ∈ L¹_loc`, `A` open, `X` a `C¹` field with `|X| ≤ 1` vanishing outside a compact `S ⊆ A`:
`∫ f div X dμ ≤ |Df|(A)` (`ofReal_integral_mul_rdiv_le_tvOpen`). Step 1 handles a function locally Lipschitz
on `A` (McShane extension from a compact neighbourhood of `S`, then `integral_mul_rdiv_le_integral_norm_rgrad`);
step 2 passes to the limit along an admissible approximation of `f`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function MeasureTheory Topology
open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {μ : Measure M} {A S : Set M}

/-- A function locally Lipschitz on a compact set of an extended metric space with finite distances is
Lipschitz on it. -/
theorem exists_lipschitzOnWith_of_compact_of_edist_ne_top {α : Type*} [EMetricSpace α]
    (hfin : ∀ x y : α, edist x y ≠ ⊤) {s : Set α} (hs : IsCompact s) {f : α → ℝ}
    (hf : LocallyLipschitzOn s f) : ∃ K, LipschitzOnWith K f s := by
  let _ : MetricSpace α := EMetricSpace.toMetricSpace hfin
  exact LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs hf

/-- Duality for a function locally Lipschitz on `A ⊇ S`. -/
theorem ofReal_integral_mul_rdiv_le_lintegral (hμ : IsRiemannianVolume n M μ) (hA : IsOpen A)
    (hS : IsCompact S) (hSA : S ⊆ A) {u : M → ℝ} (hu : LocallyLipschitzOn A u)
    {X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} (hX : CMDiff 1 (T% X)) (hXS : ∀ z ∉ S, X z = 0)
    (hXb : ∀ z, ‖X z‖ ≤ 1) :
    ENNReal.ofReal (∫ z, u z * rdiv X z ∂μ) ≤
      ∫⁻ z in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) u z‖ ∂μ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  obtain ⟨V, hVo, hSV, hVA, hVc⟩ := exists_open_between_and_isCompact_closure hS hA hSA
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_of_compact_of_edist_ne_top
    (fun a b ↦ edist_ne_top_of_connected a b) hVc (hu.mono hVA)
  obtain ⟨g, hg, hug⟩ := exists_lipschitzWith_extension (fun a b ↦ edist_ne_top_of_connected a b) hL
  have hdz : ∀ z ∉ S, rdiv X z = 0 := fun z hz ↦ rdiv_eq_zero_of_notMem hX hS.isClosed hXS hz
  have hint : ∫ z, u z * rdiv X z ∂μ = ∫ z, g z * rdiv X z ∂μ := by
    congr 1; funext z
    by_cases hz : z ∈ S
    · rw [hug (subset_closure (hSV hz))]
    · simp [hdz z hz]
  have hgrad : ∀ z ∈ S, rgrad (E := 𝔼 n) g z = rgrad (E := 𝔼 n) u z := fun z hz ↦
    rgrad_congr (Filter.eventuallyEq_of_mem (hVo.mem_nhds (hSV hz))
      fun w hw ↦ (hug (subset_closure hw)).symm)
  have hgI : IntegrableOn (fun z ↦ ‖rgrad (E := 𝔼 n) g z‖) S μ :=
    Measure.integrableOn_of_bounded (M := (L : ℝ)) hS.measure_ne_top
      (aestronglyMeasurable_norm_rgrad (n := n) g) (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_rgrad_le_of_lipschitzWith' hg y)
  rw [hint]
  calc ENNReal.ofReal (∫ z, g z * rdiv X z ∂μ)
      ≤ ENNReal.ofReal (∫ z in S, ‖rgrad (E := 𝔼 n) g z‖ ∂μ) :=
        ENNReal.ofReal_le_ofReal (integral_mul_rdiv_le_integral_norm_rgrad hμ hg hX hS hXS hXb)
    _ = ∫⁻ z in S, ENNReal.ofReal ‖rgrad (E := 𝔼 n) g z‖ ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hgI (Eventually.of_forall fun _ ↦ norm_nonneg _)
    _ = ∫⁻ z in S, ENNReal.ofReal ‖rgrad (E := 𝔼 n) u z‖ ∂μ :=
        setLIntegral_congr_fun hS.measurableSet fun z hz ↦ by rw [hgrad z hz]
    _ ≤ _ := lintegral_mono_set hSA

/-- **Duality (easy half)**: `∫ f div X dμ ≤ |Df|(A)` for `f ∈ L¹_loc`, `A` open and `X` a `C¹`
field with `|X| ≤ 1` vanishing outside a compact subset `S` of `A`. -/
theorem ofReal_integral_mul_rdiv_le_tvOpen (hμ : IsRiemannianVolume n M μ) (hA : IsOpen A)
    (hS : IsCompact S) (hSA : S ⊆ A) {f : M → ℝ} (hf : LocallyIntegrable f μ)
    {X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} (hX : CMDiff 1 (T% X)) (hXS : ∀ z ∉ S, X z = 0)
    (hXb : ∀ z, ‖X z‖ ≤ 1) :
    ENNReal.ofReal (∫ z, f z * rdiv X z ∂μ) ≤ tvOpen n μ f A := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hSm : MeasurableSet S := hS.measurableSet
  have hdz : ∀ z ∉ S, rdiv X z = 0 := fun z hz ↦ rdiv_eq_zero_of_notMem hX hS.isClosed hXS hz
  have hcont := continuous_rdiv hX
  have hcs : HasCompactSupport (rdiv X) := HasCompactSupport.intro hS hdz
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hcont.continuousOn
  have hfI : Integrable (fun z ↦ f z * rdiv X z) μ := by
    simpa [mul_comm] using hf.integrable_smul_right_of_hasCompactSupport hcont hcs
  refine le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_
  obtain ⟨u, hu, hut⟩ := exists_isLipApprox_lt ht
  -- the error terms
  set e : ℕ → ℝ≥0∞ := fun k ↦ ∫⁻ x in S, ‖u k x - f x‖ₑ ∂μ with he
  have he0 : Tendsto e atTop (𝓝 0) := hu.2 S hSA hS
  have hk : ∀ k, ENNReal.ofReal (∫ z, f z * rdiv X z ∂μ) ≤ t + ENNReal.ofReal C * e k := fun k ↦ by
    have huI : Integrable (fun z ↦ u k z * rdiv X z) μ := by
      refine (((hu.1 k).continuousOn.mono hSA).mul hcont.continuousOn).integrableOn_compact hS
        |>.integrable_of_forall_notMem_eq_zero fun z hz ↦ by simp [hdz z hz]
    have hdiff : Integrable (fun z ↦ (f z - u k z) * rdiv X z) μ :=
      (hfI.sub huI).congr (Eventually.of_forall fun z ↦ by simp [sub_mul])
    have hsplit : ∫ z, f z * rdiv X z ∂μ =
        ∫ z, u k z * rdiv X z ∂μ + ∫ z, (f z - u k z) * rdiv X z ∂μ := by
      rw [← integral_add huI hdiff]
      congr 1; funext z; ring
    rw [hsplit]
    refine (ENNReal.ofReal_add_le).trans (add_le_add ?_ ?_)
    · exact ((ofReal_integral_mul_rdiv_le_lintegral hμ hA hS hSA (hu.1 k) hX hXS hXb).trans (hut k).le)
    · calc ENNReal.ofReal (∫ z, (f z - u k z) * rdiv X z ∂μ)
          ≤ ENNReal.ofReal (∫ z, ‖(f z - u k z) * rdiv X z‖ ∂μ) :=
            ENNReal.ofReal_le_ofReal (le_trans (le_abs_self _)
              (by simpa using abs_integral_le_integral_abs (f := fun z ↦ (f z - u k z) * rdiv X z)))
        _ = ∫⁻ z, ‖(f z - u k z) * rdiv X z‖ₑ ∂μ := ofReal_integral_norm_eq_lintegral_enorm hdiff
        _ = ∫⁻ z in S, ‖(f z - u k z) * rdiv X z‖ₑ ∂μ := by
            refine (setLIntegral_eq_of_support_subset ?_).symm
            intro z hz
            by_contra hzS
            exact hz (by simp [hdz z hzS])
        _ ≤ ∫⁻ z in S, ENNReal.ofReal C * ‖u k z - f z‖ₑ ∂μ := by
            refine setLIntegral_mono' hSm fun z hz ↦ ?_
            rw [enorm_mul, mul_comm, enorm_sub_rev]
            exact mul_le_mul' (by
              rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hC z hz)) le_rfl
        _ = ENNReal.ofReal C * e k := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hlim : Tendsto (fun k ↦ t + ENNReal.ofReal C * e k) atTop (𝓝 (t + ENNReal.ofReal C * 0)) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.const_mul he0 (Or.inr ENNReal.ofReal_ne_top))
  rw [mul_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim hk

end RicciGeometry
