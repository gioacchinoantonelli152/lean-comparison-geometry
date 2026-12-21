module

public import RicciGeometry.Analysis.StrongMaxBarrierAux
public import RicciGeometry.Analysis.StrongMaxBarrierAux2
public import RicciGeometry.Analysis.WeakLipschitzTest
public import IntermediateCurvature.Analysis.WeakMaxPrinciple2
public import IntermediateCurvature.Splitting.AbreschGromoll
public import IntermediateCurvature.Analysis.ChengYauPoisson

/-!
# Chart barrier, comparison and viscosity property

Lecture notes, Theorem 12.13 (strong maximum principle), intermediate form. For a locally Lipschitz very weak
supersolution `u` (`∫ u Δφ ≤ 0` for smooth `φ ≥ 0` with compact support in `U`):

* `exists_chartBarrier`: the Gaussian barrier `w = exp(-α|ξ - c|²) - exp(-αR²)` in chart
  coordinates, as a smooth compactly supported function on `M`, with `Δ_g w > 0` on the annulus
  `R/2 ≤ |ξ - c| ≤ 3R/2`;
* `smp_comparison`: the comparison principle `w ≤ u` on a relatively compact open `A` from
  `Δ w ≥ 0` on `A` and `w ≤ u` on `∂A` (the pinned weak maximum principle
  `le_zero_of_isDistSubsolOn`; `smp_comparison_smul` is the version with a factor `ε ≥ 0`);
* `smp_viscosity`: if a smooth `h` touches `u` from below at `q` then `Δ h (q) ≤ 0`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal NNReal

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [ConnectedSpace M]

/-- **Chart barrier (Theorem 12.13, step 2).** In the preferred chart `φ` at `x₀`, for a compact
`K` of the chart target, a centre `c` and `R > 0`, there are `α > 0` and a smooth compactly
supported `w : M → ℝ` with `w ∘ φ⁻¹ = exp(-α |ξ - c|²) - exp(-α R²)` on `K` and `Δ_g w > 0` at
`φ⁻¹ ξ` for every `ξ ∈ K` in the annulus `R/2 ≤ |ξ - c| ≤ 3R/2`. -/
theorem exists_chartBarrier (x₀ : M) {K : Set (𝔼 n)} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) (c : (𝔼 n)) {R : ℝ} (hR : 0 < R) :
    ∃ α : ℝ, 0 < α ∧ ∃ w : M → ℝ, CMDiff ∞ w ∧ HasCompactSupport w ∧
      (∀ ξ ∈ K, w ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm ξ) = smpBarrier α R c ξ) ∧
      ∀ ξ ∈ K, R / 2 ≤ ‖ξ - c‖ → ‖ξ - c‖ ≤ 3 * R / 2 →
        0 < rlap (𝔼 n) w ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm ξ) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) x₀ with hφ
  have hT : IsOpen φ.target := isOpen_extChartAt_target x₀
  obtain ⟨lam, hlam0, hlam⟩ := exists_elliptic_chartQ x₀ hK hKT
  obtain ⟨CQ, hCQ⟩ := hK.exists_bound_of_continuousOn
    ((contDiffOn_chartQ x₀).continuousOn.mono hKT)
  obtain ⟨Cl, hCl⟩ := exists_bound_chartLin x₀ hK hKT
  set Cl' := max Cl 0 with hCl'
  set A : ℝ := n * CQ + Cl' * (3 * R / 2) + 1 with hA
  set α : ℝ := |A| / (lam * R ^ 2 / 2) + 1 with hα
  have hlR : 0 < lam * R ^ 2 / 2 := by positivity
  have hα0 : 0 < α := by positivity
  have hαA : A < α * (lam * R ^ 2 / 2) := by
    have : α * (lam * R ^ 2 / 2) = |A| + lam * R ^ 2 / 2 := by
      rw [hα]; field_simp
    rw [this]; linarith [le_abs_self A]
  refine ⟨α, hα0, ?_⟩
  -- the cutoff
  have hS : IsCompact (φ.symm '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hKT)
  have hSO : φ.symm '' K ⊆ φ.source := by
    rintro _ ⟨ξ, hξ, rfl⟩; exact φ.map_target (hKT hξ)
  obtain ⟨η, hη, hηc, hηO, -, W, hWo, hKW, hW1⟩ :=
    PDE.exists_cutoff_manifold (E := 𝔼 n) hS (isOpen_extChartAt_source (I := 𝓘(ℝ, 𝔼 n)) x₀) hSO
  have hWc : ContDiff ℝ ∞ (smpBarrier α R c) := contDiff_smpBarrier α R c
  set w : M → ℝ := fun x ↦ η x * smpBarrier α R c (φ x) with hw
  have hwsm : CMDiff ∞ w := by
    intro x
    by_cases hx : x ∈ tsupport η
    · have hxs : x ∈ (chartAt (𝔼 n) x₀).source := by
        have := hηO hx; rwa [extChartAt_source] at this
      exact (hη x).mul (ContMDiffAt.comp (I' := 𝓘(ℝ, 𝔼 n)) x hWc.contMDiff.contMDiffAt
        (contMDiffAt_extChartAt' hxs))
    · have : w =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hx] with y hy
        simp [hw, image_eq_zero_of_notMem_tsupport hy]
      exact contMDiffAt_const.congr_of_eventuallyEq this
  refine ⟨w, hwsm, hηc.mul_right, fun ξ hξ ↦ ?_, fun ξ hξ h1 h2 ↦ ?_⟩
  · have hz : φ.symm ξ ∈ W := hKW ⟨ξ, hξ, rfl⟩
    simp only [hw, hW1 _ hz, one_mul, φ.right_inv (hKT hξ)]
  · have hξt := hKT hξ
    set z := φ.symm ξ with hz
    have hzW : z ∈ W := hKW ⟨ξ, hξ, rfl⟩
    have hzs : z ∈ (chartAt (𝔼 n) x₀).source := symm_mem_chart_source (E := 𝔼 n) hξt
    have hφz : φ z = ξ := φ.right_inv hξt
    have hfC : CMDiffAt 2 (smpBarrier α R c ∘ φ) z :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, 𝔼 n)) z (hWc.contMDiff.contMDiffAt.of_le (by simp))
        (contMDiffAt_extChartAt' hzs)
    have hev : w =ᶠ[𝓝 z] smpBarrier α R c ∘ φ := by
      filter_upwards [hWo.mem_nhds hzW] with y hy
      simp [hw, hW1 y hy]
    rw [rlap_congr hfC hev]
    have hgd : DifferentiableAt ℝ (smpBarrierGrad α c) (φ z) :=
      (hasFDerivAt_smpBarrierGrad α c (φ z)).differentiableAt
    have hL := rlap_comp_extChartAt x₀ hzs (W := smpBarrier α R c) (G := smpBarrierGrad α c)
      (hWc.contDiffAt.of_le (by simp)) (Eventually.of_forall (hasGradientAt_smpBarrier α R c)) hgd
    rw [show smpBarrier α R c ∘ φ = smpBarrier α R c ∘ extChartAt 𝓘(ℝ, 𝔼 n) x₀ from rfl] at hL ⊢
    rw [hL, (hasFDerivAt_smpBarrierGrad α c (φ z)).fderiv, hφz]
    have hlow := smp_expr_lower (chartQ x₀ ξ) (lam := lam) (CQ := CQ) (Cl := Cl') (α := α) hα0
      (hlam ξ hξ) (by simpa using hCQ ξ hξ) c ξ (ℓ := chartLin x₀ ξ (smpBarrierGrad α c ξ))
      ((hCl ξ hξ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    refine lt_of_lt_of_le ?_ hlow
    have hv2 : (R / 2) ^ 2 ≤ ‖ξ - c‖ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have hCl0 : 0 ≤ Cl' := le_max_right _ _
    have hpos : 0 < 2 * α * lam * ‖ξ - c‖ ^ 2 - n * CQ - Cl' * ‖ξ - c‖ := by
      have : Cl' * ‖ξ - c‖ ≤ Cl' * (3 * R / 2) := mul_le_mul_of_nonneg_left h2 hCl0
      nlinarith [mul_le_mul_of_nonneg_left hv2 (show 0 ≤ 2 * α * lam by positivity)]
    positivity

variable [CompleteSpace M] [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  {μ : Measure M}

/-- **Comparison principle (Theorem 12.13, step 3).** Let `u` be locally Lipschitz on the open
`U` with `∫ u Δφ ≤ 0` for all smooth `φ ≥ 0` with compact support in `U` (a very weak
supersolution), let `A` be open with compact closure `⊆ U`, `closure A ≠ univ`, and let `w` be
smooth with `Δ w ≥ 0` on `A` and `w ≤ u` on `∂A`. Then `w ≤ u` on `A`. -/
theorem smp_comparison (hμ : IsRiemannianVolume n M μ) {U : Set M} (hU : IsOpen U) {u : M → ℝ}
    (hu : LocallyLipschitzOn U u)
    (hsuper : ∀ φ : M → ℝ, CMDiff ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U → (∀ x, 0 ≤ φ x) →
      ∫ y, u y * rlap (𝔼 n) φ y ∂μ ≤ 0)
    {A : Set M} (hA : IsOpen A) (hAU : closure A ⊆ U) (hAc : IsCompact (closure A))
    (hAM : closure A ≠ univ) {w : M → ℝ} (hw : CMDiff ∞ w)
    (hΔ : ∀ y ∈ A, 0 ≤ rlap (𝔼 n) w y) (hb : ∀ y ∈ frontier A, w y ≤ u y) :
    ∀ y ∈ A, w y ≤ u y := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hAU' : A ⊆ U := subset_closure.trans hAU
  have hwL : LocallyLipschitzOn U w := locallyLipschitzOn_of_contMDiff hw U
  have hnegL : LocallyLipschitzOn U (fun y ↦ -w y) := fun x hx ↦ by
    obtain ⟨K, t, ht, h⟩ := hwL hx
    exact ⟨K, t, ht, fun a ha b hb ↦ by simpa [edist_neg_neg] using h ha hb⟩
  have hvL : LocallyLipschitzOn U (fun y ↦ u y - w y) := by
    simpa only [sub_eq_add_neg] using hu.add hnegL
  have hsup : ∀ φ : M → ℝ, CMDiff ∞ φ → HasCompactSupport φ → tsupport φ ⊆ A → (∀ x, 0 ≤ φ x) →
      ∫ y, (u y - w y) * rlap (𝔼 n) φ y ∂μ ≤ 0 * ∫ y, φ y ∂μ := by
    intro φ hφ hφc hφA hφ0
    have h1 := integrable_mul_rlap hμ hU hu hφ hφc (hφA.trans hAU')
    have h2 := integrable_mul_rlap hμ hU hwL hφ hφc (hφA.trans hAU')
    have e1 : ∫ y, (u y - w y) * rlap (𝔼 n) φ y ∂μ =
        ∫ y, u y * rlap (𝔼 n) φ y ∂μ - ∫ y, w y * rlap (𝔼 n) φ y ∂μ := by
      simp only [sub_mul]; exact integral_sub h1 h2
    have hG1 := integral_mul_rlap_eq_neg_integral_inner hμ hU hwL hφ hφc (hφA.trans hAU')
    have hG2 := IntermediateCurvature.integral_mul_rlap hμ (hφ.of_le (by simp))
      (hw.of_le (by simp)) hφc (fun z hz ↦ image_eq_zero_of_notMem_tsupport hz)
    have e2 : ∫ y, w y * rlap (𝔼 n) φ y ∂μ = ∫ y, φ y * rlap (𝔼 n) w y ∂μ := by
      rw [hG1, hG2]
      congr 2; funext y; exact real_inner_comm _ _
    have hpos : 0 ≤ ∫ y, φ y * rlap (𝔼 n) w y ∂μ := by
      refine integral_nonneg fun y ↦ ?_
      by_cases hy : y ∈ tsupport φ
      · exact mul_nonneg (hφ0 y) (hΔ y (hφA hy))
      · simp [image_eq_zero_of_notMem_tsupport hy]
    have := hsuper φ hφ hφc (hφA.trans hAU') hφ0
    rw [zero_mul]
    linarith
  have hsubA := (isDistSubsolOn_neg_iff hμ hA (hvL.mono hAU')).mpr hsup
  obtain ⟨ũ, ⟨L, hL⟩, -, -, W, hWo, hKW, hWeq⟩ :=
    exists_lipschitzWith_eq_near (n := n) hU hvL hAc hAU
  have hsub : IsDistSubsolOn (n := n) μ A (fun y ↦ (fun _ ↦ (0 : ℝ)) y + (-ũ y)) 0 := by
    refine isDistSubsolOn_congr (fun y hy ↦ ?_) (by simpa using hsubA)
    filter_upwards [hWo.mem_nhds (hKW (subset_closure hy))] with z hz
    simp [hWeq z hz]
  have hKb : ∀ y ∈ frontier A, -ũ y ≤ 0 := fun y hy ↦ by
    have hyc : y ∈ closure A := frontier_subset_closure hy
    rw [hWeq y (hKW hyc)]
    linarith [hb y hy]
  have hmax := le_zero_of_isDistSubsolOn hμ hA hAc hAM (Φ := fun _ ↦ (0 : ℝ))
    contMDiffOn_const (PDE.isH10Limit_zero A) (fun a b ↦ by simpa [edist_neg_neg] using hL a b) hKb hsub
  intro y hy
  have := hmax y hy
  rw [zero_add, hWeq y (hKW (subset_closure hy))] at this
  linarith

/-- `smp_comparison` with a factor `ε ≥ 0`: `Δ w ≥ 0` on `A` and `ε w ≤ u` on `∂A` give `ε w ≤ u`
on `A`. -/
theorem smp_comparison_smul (hμ : IsRiemannianVolume n M μ) {U : Set M} (hU : IsOpen U)
    {u : M → ℝ} (hu : LocallyLipschitzOn U u)
    (hsuper : ∀ φ : M → ℝ, CMDiff ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U → (∀ x, 0 ≤ φ x) →
      ∫ y, u y * rlap (𝔼 n) φ y ∂μ ≤ 0)
    {A : Set M} (hA : IsOpen A) (hAU : closure A ⊆ U) (hAc : IsCompact (closure A))
    (hAM : closure A ≠ univ) {w : M → ℝ} (hw : CMDiff ∞ w) {ε : ℝ} (hε : 0 ≤ ε)
    (hΔ : ∀ y ∈ A, 0 ≤ rlap (𝔼 n) w y) (hb : ∀ y ∈ frontier A, ε * w y ≤ u y) :
    ∀ y ∈ A, ε * w y ≤ u y :=
  smp_comparison hμ hU hu hsuper hA hAU hAc hAM (w := fun y ↦ ε * w y)
    (contMDiff_const.mul hw) (fun y hy ↦ by
      rw [rlap_const_mul_apply ε ((hw.of_le (by simp)) y)]
      exact mul_nonneg hε (hΔ y hy)) hb

/-- **Viscosity property (Theorem 12.13, step 4).** Let `u` be locally Lipschitz on the open `U`
with `∫ u Δφ ≤ 0` for all smooth `φ ≥ 0` with compact support in `U`. If a smooth `h` touches `u`
from below at `q ∈ U` (`h q = u q`, `h ≤ u` near `q`), then `Δ h (q) ≤ 0`; in the contrapositive
form used for the strong maximum principle: `Δ h (q) > 0` is impossible. -/
theorem smp_viscosity (hμ : IsRiemannianVolume n M μ) {U : Set M} (hU : IsOpen U) {u : M → ℝ}
    (hu : LocallyLipschitzOn U u)
    (hsuper : ∀ φ : M → ℝ, CMDiff ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U → (∀ x, 0 ≤ φ x) →
      ∫ y, u y * rlap (𝔼 n) φ y ∂μ ≤ 0)
    {h : M → ℝ} (hh : CMDiff ∞ h) {q : M} (hq : q ∈ U) (hhq : h q = u q)
    (hle : ∀ᶠ y in 𝓝 q, h y ≤ u y) : rlap (𝔼 n) h q ≤ 0 := by
  by_contra hlap
  push Not at hlap
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (TangentSpace 𝓘(ℝ, 𝔼 0) q) :=
      inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
    have h0 : (rhess (𝔼 0) h q).toLinearMap = 0 :=
      LinearMap.ext fun v ↦ Subsingleton.elim (α := TangentSpace 𝓘(ℝ, 𝔼 0) q) _ _
    rw [rlap_eq_trace_rhess, h0, map_zero] at hlap
    exact lt_irrefl _ hlap
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) q with hφ
  have hqs : q ∈ φ.source := mem_extChartAt_source q
  have hφq : φ.symm (φ q) = q := φ.left_inv hqs
  have hT : IsOpen φ.target := isOpen_extChartAt_target q
  have hφqT : φ q ∈ φ.target := mem_extChartAt_target q
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.mp hT _ hφqT
  set r₀ := ε₀ / 2 with hr₀
  have hr₀cl : closedBall (φ q) r₀ ⊆ φ.target :=
    (closedBall_subset_ball (by rw [hr₀]; linarith)).trans hball
  -- the auxiliary function `p`
  have hK0 : IsCompact (φ.symm '' closedBall (φ q) r₀) :=
    (isCompact_closedBall _ _).image_of_continuousOn ((continuousOn_extChartAt_symm q).mono hr₀cl)
  have hK0s : φ.symm '' closedBall (φ q) r₀ ⊆ φ.source := by
    rintro _ ⟨ξ, hξ, rfl⟩; exact φ.map_target (hr₀cl hξ)
  obtain ⟨η, hη, hηc, hηO, -, W0, hW0o, hKW0, hW01⟩ :=
    PDE.exists_cutoff_manifold (E := 𝔼 n) hK0 (isOpen_extChartAt_source (I := 𝓘(ℝ, 𝔼 n)) q) hK0s
  set p : M → ℝ := fun x ↦ η x * (fun ξ : (𝔼 n) ↦ ‖ξ - φ q‖ ^ 2) (φ x) with hp
  have hpsm : CMDiff ∞ p :=
    contMDiff_mul_comp_extChartAt q hη hηO ((contDiff_norm_sq ℝ).comp
      (contDiff_id.sub contDiff_const))
  have hpc : HasCompactSupport p := hηc.mul_right
  obtain ⟨Cp, hCp⟩ := (continuous_rlap (n := n) (hpsm.of_le (by simp))).bounded_above_of_compact_support
    (HasCompactSupport.intro hpc fun z hz ↦ PDE.rlap_eq_zero_of_notMem_tsupport hz)
  have hCp0 : 0 ≤ Cp := (norm_nonneg _).trans (hCp q)
  -- the open set `S`
  set κ : ℝ := rlap (𝔼 n) h q / 2 with hκ
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  set S : Set M := {x | κ < rlap (𝔼 n) h x} ∩ interior {y | h y ≤ u y} ∩ U with hS
  have hSo : IsOpen S :=
    (((isOpen_lt continuous_const (continuous_rlap (n := n) (hh.of_le (by simp)))).inter
      isOpen_interior).inter hU)
  have hqS : q ∈ S := ⟨⟨by show κ < rlap (𝔼 n) h q; rw [hκ]; linarith,
    mem_interior_iff_mem_nhds.mpr hle⟩, hq⟩
  obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.mp
    ((continuousAt_extChartAt_symm q).preimage_mem_nhds
      (show S ∈ 𝓝 (φ.symm (φ q)) by rw [hφq]; exact hSo.mem_nhds hqS))
  set r := min r₀ (ε / 2) with hr
  have hr0 : 0 < r := lt_min (by rw [hr₀]; linarith) (by linarith)
  have hrr₀ : r ≤ r₀ := min_le_left _ _
  have hrcl : closedBall (φ q) r ⊆ φ.target := (closedBall_subset_closedBall hrr₀).trans hr₀cl
  have himS : φ.symm '' closedBall (φ q) r ⊆ S := by
    rintro _ ⟨ξ, hξ, rfl⟩
    refine hεS ?_
    rw [mem_ball, dist_eq_norm]
    have h1 := mem_closedBall_iff_norm.mp hξ
    have h2 : r ≤ ε / 2 := min_le_right _ _
    linarith
  have hAo := isOpen_chartBall q (φ q) r
  have hclA := closure_chartBall_subset hrcl
  have hclS : closure (chartBall q (φ q) r) ⊆ S := hclA.trans himS
  have hqA : q ∈ chartBall q (φ q) r := by
    have := symm_mem_chartBall (r := r) hφqT (mem_ball_self hr0)
    rwa [hφq] at this
  have hη1 : ∀ x ∈ closure (chartBall q (φ q) r), η x = 1 := fun x hx ↦
    hW01 x (hKW0 (image_mono (closedBall_subset_closedBall hrr₀) (hclA hx)))
  set δ : ℝ := κ / (Cp + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδCp : δ * Cp < κ := by
    rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  set w : M → ℝ := fun x ↦ h x - δ * p x + δ * r ^ 2 / 2 with hw
  have hwsm : CMDiff ∞ w :=
    ContMDiff.add (ContMDiff.sub hh (ContMDiff.mul contMDiff_const hpsm)) contMDiff_const
  have hrl : ∀ y, rlap (𝔼 n) w y = rlap (𝔼 n) h y - δ * rlap (𝔼 n) p y := fun y ↦ by
    have hfun : (fun x ↦ h x - δ * p x) = h + fun z ↦ (-δ) * p z := by
      funext x; simp [sub_eq_add_neg]
    have h2 : CMDiffAt 2 (fun z ↦ (-δ) * p z) y :=
      (contMDiff_const.mul (hpsm.of_le (by simp))) y
    have h1 : CMDiffAt 2 h y := (hh.of_le (by simp)) y
    have h3 : CMDiffAt 2 (fun x ↦ h x - δ * p x) y := by
      rw [hfun]; exact h1.add h2
    rw [hw, rlap_add_const_of_contMDiffAt _ h3, hfun, rlap_add_apply h1 h2,
      rlap_const_mul_apply _ ((hpsm.of_le (by simp)) y)]
    ring
  have hΔ : ∀ y ∈ chartBall q (φ q) r, 0 ≤ rlap (𝔼 n) w y := fun y hy ↦ by
    have hyS := hclS (subset_closure hy)
    have h1 : κ < rlap (𝔼 n) h y := hyS.1.1
    have h2 : |rlap (𝔼 n) p y| ≤ Cp := by simpa using hCp y
    have := mul_le_mul_of_nonneg_left (abs_le.mp h2).2 hδ0.le
    rw [hrl]; linarith
  have hb : ∀ y ∈ frontier (chartBall q (φ q) r), w y ≤ u y := fun y hy ↦ by
    obtain ⟨-, hnorm⟩ := frontier_chartBall hrcl hy
    have hyc : y ∈ closure (chartBall q (φ q) r) := frontier_subset_closure hy
    have hp_y : p y = r ^ 2 := by
      simp only [hp]; rw [hη1 y hyc, one_mul]
      show ‖φ y - φ q‖ ^ 2 = r ^ 2
      rw [hnorm]
    have hhu : h y ≤ u y := interior_subset (hclS hyc).1.2
    simp only [hw, hp_y]
    nlinarith [mul_nonneg hδ0.le (sq_nonneg r)]
  have hmain := smp_comparison hμ hU hu hsuper hAo (hclS.trans fun x hx ↦ hx.2)
    (isCompact_closure_chartBall hrcl) (closure_chartBall_ne_univ hn hrcl) hwsm hΔ hb q hqA
  have hpq : p q = 0 := by simp [hp]
  simp only [hw, hpq] at hmain
  have : 0 < δ * r ^ 2 / 2 := by positivity
  linarith

end RicciGeometry
