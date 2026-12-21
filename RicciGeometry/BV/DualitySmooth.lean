module

public import RicciGeometry.Analysis.SobolevDensity
public import RicciGeometry.Analysis.WeakSobolev
public import RicciGeometry.BV.Duality
public import RicciGeometry.BV.Lsc

/-!
# Smooth duality: `∫_{A'} |∇u| ≤ sup { ∫ u div X : X ∈ 𝔛_c(A'), |X| ≤ 1 }`

For a smooth function `u` on a connected Riemannian manifold with Riemannian volume `μ` and an open set
`A'`, the "≥" half of the duality formula after Definition 6.8 holds for `u` itself
(`lintegral_norm_rgrad_le_iSup`). The test field on a compact `K ⊆ A'` is the regularised
normalised gradient `X = -ψ ∇u / √(|∇u|² + δ²)` with a smooth cutoff `ψ` (`exists_testField_of_compact`);
the general open set is exhausted by compact sets.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function MeasureTheory Topology
open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Elementary: `s - δ ≤ s² / √(s² + δ²)` for `s ≥ 0`, `δ > 0`. -/
theorem sub_le_sq_mul_inv_sqrt {s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ) :
    s - δ ≤ s ^ 2 * (Real.sqrt (s ^ 2 + δ ^ 2))⁻¹ := by
  have hr : 0 < Real.sqrt (s ^ 2 + δ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hr1 : Real.sqrt (s ^ 2 + δ ^ 2) ≤ s + δ :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [mul_nonneg hs hδ.le]⟩
  rw [← div_eq_mul_inv, le_div_iff₀ hr]
  rcases le_total s δ with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 h) hr.le, sq_nonneg s]
  · have := mul_le_mul_of_nonneg_left hr1 (sub_nonneg.2 h)
    nlinarith [sq_nonneg δ]

/-- Elementary: `s / √(s² + δ²) ≤ 1` in the form `s * (√(s² + δ²))⁻¹ ≤ 1`. -/
theorem mul_inv_sqrt_le_one {s δ : ℝ} (_hs : 0 ≤ s) (hδ : 0 < δ) :
    s * (Real.sqrt (s ^ 2 + δ ^ 2))⁻¹ ≤ 1 := by
  have hr : 0 < Real.sqrt (s ^ 2 + δ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hr1 : s ≤ Real.sqrt (s ^ 2 + δ ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg δ])
  rw [← div_eq_mul_inv, div_le_one hr]
  exact hr1

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {μ : Measure M} {A : Set M}

/-- `z ↦ (√(q z))⁻¹` is smooth for a smooth positive `q`. -/
theorem cmdiff_inv_sqrt {q : M → ℝ} (hq : CMDiff ∞ q) (hpos : ∀ z, 0 < q z) :
    CMDiff ∞ (fun z ↦ (Real.sqrt (q z))⁻¹) := fun z ↦ by
  have hg : ContDiffAt ℝ ∞ (fun s : ℝ ↦ (Real.sqrt s)⁻¹) (q z) :=
    (Real.contDiffAt_sqrt (hpos z).ne').inv (Real.sqrt_pos.2 (hpos z)).ne'
  exact hg.comp_contMDiffAt (hq z)

/-- **Test field for a compact set** (smooth duality, compact version): for smooth `u`, a compact `K`
inside the open `A` and `δ > 0` there is a smooth field `X` with compact support in `A`, `|X| ≤ 1`, and
`∫_K |∇u| ≤ ∫ u div X + δ μ(K)`. -/
theorem exists_testField_of_compact (hμ : IsRiemannianVolume n M μ) (hA : IsOpen A) {u : M → ℝ}
    (hu : CMDiff ∞ u) {K : Set M} (hK : IsCompact K) (hKA : K ⊆ A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x, IsTestFieldOn A X ∧ (∀ z, ‖X z‖ ≤ 1) ∧
      ∫ z in K, ‖rgrad (E := 𝔼 n) u z‖ ∂μ ≤ ∫ z, u z * rdiv X z ∂μ + δ * μ.real K := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  obtain ⟨V, hVo, hKV, hVA, hVc⟩ := exists_open_between_and_isCompact_closure hK hA hKA
  have hKS : K ⊆ interior (closure V) := hKV.trans (hVo.subset_interior_iff.2 subset_closure)
  obtain ⟨ψ', h1, h0, hI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (I := 𝓘(ℝ, 𝔼 n))
    (n := ⊤) hK.isClosed hKS
  have hψ : CMDiff ∞ (ψ' : M → ℝ) := ψ'.contMDiff
  set ψ : M → ℝ := ⇑ψ' with hψdef
  have hS : IsCompact (closure V) := hVc
  have hψ0 : ∀ x ∉ closure V, ψ x = 0 := fun x hx ↦ h0 x hx
  have hψK : ∀ x ∈ K, ψ x = 1 := fun x hx ↦ h1.self_of_nhdsSet x hx
  have hψI : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1 := fun x ↦ hI x
  have hR : CMDiff ∞ (T% (rgrad (E := 𝔼 n) u)) := cmdiff_infty_rgrad hu
  set q : M → ℝ := fun z ↦ ‖rgrad (E := 𝔼 n) u z‖ ^ 2 + δ ^ 2 with hq
  have hqe : q = fun z ↦ ⟪rgrad (E := 𝔼 n) u z, rgrad (E := 𝔼 n) u z⟫ + δ ^ 2 := by
    funext z; simp [hq]
  have hqs : CMDiff ∞ q := by
    rw [hqe]
    exact fun z ↦ (contMDiffAt_inner_two (k := ⊤) (hR z) (hR z)).add contMDiffAt_const
  have hqpos : ∀ z, 0 < q z := fun z ↦ by simp only [hq]; positivity
  have hinv := cmdiff_inv_sqrt hqs hqpos
  set c : M → ℝ := fun z ↦ -(ψ z * (Real.sqrt (q z))⁻¹) with hc
  have hcs : CMDiff ∞ c := (hψ.mul hinv).neg
  set X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x := c • rgrad (E := 𝔼 n) u with hX
  have hXs : CMDiff ∞ (T% X) := hcs.smul_section hR
  have hXS : ∀ z ∉ closure V, X z = 0 := fun z hz ↦ by simp [hX, hc, hψ0 z hz]
  have hXn : ∀ z, ‖X z‖ ≤ 1 := fun z ↦ by
    have h := mul_inv_sqrt_le_one (norm_nonneg (rgrad (E := 𝔼 n) u z)) hδ
    have hx : ‖X z‖ = ψ z * (‖rgrad (E := 𝔼 n) u z‖ * (Real.sqrt (q z))⁻¹) := by
      show ‖c z • rgrad (E := 𝔼 n) u z‖ = _
      rw [norm_smul]
      simp only [hc, norm_neg, Real.norm_eq_abs]
      rw [abs_of_nonneg (mul_nonneg (hψI z).1 (inv_nonneg.2 (Real.sqrt_nonneg _)))]
      ring
    rw [hx]
    calc _ ≤ 1 * 1 := mul_le_mul (hψI z).2 h (mul_nonneg (norm_nonneg _)
          (inv_nonneg.2 (Real.sqrt_nonneg _))) zero_le_one
      _ = 1 := one_mul 1
  refine ⟨X, ⟨hXs, closure V, hS, hVA, hXS⟩, hXn, ?_⟩
  -- the integral identity
  set h : M → ℝ := fun z ↦ ψ z * (‖rgrad (E := 𝔼 n) u z‖ ^ 2 * (Real.sqrt (q z))⁻¹) with hh
  have hhc : Continuous h :=
    hψ.continuous.mul (((continuous_norm_rgrad hu).pow 2).mul hinv.continuous)
  have hhcs : HasCompactSupport h := HasCompactSupport.intro hS fun z hz ↦ by simp [hh, hψ0 z hz]
  have hhI : Integrable h μ := hhc.integrable_of_hasCompactSupport hhcs
  have hh0 : ∀ z, 0 ≤ h z := fun z ↦ mul_nonneg (hψI z).1
    (mul_nonneg (sq_nonneg _) (inv_nonneg.2 (Real.sqrt_nonneg _)))
  have hid : ∫ z, u z * rdiv X z ∂μ = ∫ z, h z ∂μ := by
    rw [integral_mul_rdiv_eq_neg_integral_inner hμ (hu.of_le (by simp)) (hXs.of_le (by simp)) hS hXS,
      ← integral_neg]
    congr 1; funext z
    show -⟪rgrad (E := 𝔼 n) u z, c z • rgrad (E := 𝔼 n) u z⟫ = h z
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [hc, hh]
    ring
  rw [hid]
  have hgc : Continuous fun z ↦ ‖rgrad (E := 𝔼 n) u z‖ := continuous_norm_rgrad hu
  have hgK : IntegrableOn (fun z ↦ ‖rgrad (E := 𝔼 n) u z‖) K μ := hgc.continuousOn.integrableOn_compact hK
  have hhK : IntegrableOn h K μ := hhI.integrableOn
  calc ∫ z in K, ‖rgrad (E := 𝔼 n) u z‖ ∂μ ≤ ∫ z in K, (h z + δ) ∂μ := by
        refine setIntegral_mono_on hgK (hhK.add (integrableOn_const hK.measure_ne_top))
          hK.measurableSet fun z hz ↦ ?_
        have := sub_le_sq_mul_inv_sqrt (norm_nonneg (rgrad (E := 𝔼 n) u z)) hδ
        simp only [hh, hψK z hz, one_mul]
        rw [show q z = ‖rgrad (E := 𝔼 n) u z‖ ^ 2 + δ ^ 2 from rfl]
        linarith
    _ = ∫ z in K, h z ∂μ + δ * μ.real K := by
        rw [integral_add hhK (integrableOn_const hK.measure_ne_top), setIntegral_const, smul_eq_mul,
          mul_comm]
    _ ≤ ∫ z, h z ∂μ + δ * μ.real K := by
        exact add_le_add_left (setIntegral_le_integral hhI (Eventually.of_forall hh0)) _

/-- **Compact smooth duality**: `∫_K |∇u| ≤ sup { ∫ u div X : X ∈ 𝔛_c(A), |X| ≤ 1 }` for a compact `K ⊆ A`. -/
theorem lintegral_norm_rgrad_le_iSup_of_compact (hμ : IsRiemannianVolume n M μ) (hA : IsOpen A)
    {u : M → ℝ} (hu : CMDiff ∞ u) {K : Set M} (hK : IsCompact K) (hKA : K ⊆ A) :
    ∫⁻ z in K, ENNReal.ofReal ‖rgrad (E := 𝔼 n) u z‖ ∂μ ≤
      ⨆ (X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x) (_ : IsTestFieldOn A X) (_ : ∀ z, ‖X z‖ ≤ 1),
        ENNReal.ofReal (∫ z, u z * rdiv X z ∂μ) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set L := ⨆ (X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x) (_ : IsTestFieldOn A X) (_ : ∀ z, ‖X z‖ ≤ 1),
        ENNReal.ofReal (∫ z, u z * rdiv X z ∂μ) with hL
  have hgc : Continuous fun z ↦ ‖rgrad (E := 𝔼 n) u z‖ := continuous_norm_rgrad hu
  have hgK : IntegrableOn (fun z ↦ ‖rgrad (E := 𝔼 n) u z‖) K μ := hgc.continuousOn.integrableOn_compact hK
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set m : ℝ := μ.real K with hm
  have hm0 : 0 ≤ m := measureReal_nonneg
  have hδ : 0 < (ε : ℝ) / (m + 1) := div_pos (by exact_mod_cast hε) (by linarith)
  obtain ⟨X, hXt, hXn, hXK⟩ := exists_testField_of_compact hμ hA hu hK hKA hδ
  have hδm : (ε : ℝ) / (m + 1) * m ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [(NNReal.coe_nonneg ε)]
  calc ∫⁻ z in K, ENNReal.ofReal ‖rgrad (E := 𝔼 n) u z‖ ∂μ
      = ENNReal.ofReal (∫ z in K, ‖rgrad (E := 𝔼 n) u z‖ ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hgK (Eventually.of_forall fun _ ↦ norm_nonneg _)).symm
    _ ≤ ENNReal.ofReal (∫ z, u z * rdiv X z ∂μ + (ε : ℝ) / (m + 1) * m) :=
        ENNReal.ofReal_le_ofReal hXK
    _ ≤ ENNReal.ofReal (∫ z, u z * rdiv X z ∂μ) + ENNReal.ofReal ((ε : ℝ) / (m + 1) * m) :=
        ENNReal.ofReal_add_le
    _ ≤ L + ε := add_le_add (le_iSup₂_of_le X hXt (le_iSup_of_le hXn le_rfl))
        ((ENNReal.ofReal_le_ofReal hδm).trans ENNReal.ofReal_coe_nnreal.le)

/-- **Smooth duality**: for a smooth `u` on `M` and an open `A'`,
`∫_{A'} |∇u| dμ ≤ sup { ∫ u div X dμ : X ∈ 𝔛_c(A'), |X| ≤ 1 }` (in `[0, ∞]`). -/
theorem lintegral_norm_rgrad_le_iSup (hμ : IsRiemannianVolume n M μ) (hA : IsOpen A)
    {u : M → ℝ} (hu : CMDiff ∞ u) :
    ∫⁻ z in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) u z‖ ∂μ ≤
      ⨆ (X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x) (_ : IsTestFieldOn A X) (_ : ∀ z, ‖X z‖ ≤ 1),
        ENNReal.ofReal (∫ z, u z * rdiv X z ∂μ) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  obtain ⟨K, hK, hKmono, hKex⟩ := exists_compact_exhaustion hA
  have hU : (⋃ j, K j) = A := by
    refine subset_antisymm (iUnion_subset fun j ↦ (hK j).2) fun x hx ↦ ?_
    obtain ⟨j, hj⟩ := hKex {x} (singleton_subset_iff.2 hx) isCompact_singleton
    exact mem_iUnion.2 ⟨j, hj rfl⟩
  have h := setLIntegral_iUnion_of_directed (μ := μ)
    (fun z ↦ ENNReal.ofReal ‖rgrad (E := 𝔼 n) u z‖) hKmono.directed_le
  rw [hU] at h
  rw [h]
  exact iSup_le fun j ↦ lintegral_norm_rgrad_le_iSup_of_compact hμ hA hu (hK j).1 (hK j).2

end RicciGeometry
