module

public import RicciGeometry.HeatMinimal.DirichletKernel
public import RicciGeometry.HeatConstruct.SpectralInj
public import IntermediateCurvature.PDE.Poisson4
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The Dirichlet heat kernel: heat equation

* `hm_rlap_eq_of_weak`: a function smooth on `U` whose weak Laplacian is a function continuous on
  `U` has that function as pointwise Laplacian (IC `rlap_eq_of_weak` has a constant right-hand side);
* `hmRes_lapTest`: `G (φ - Δφ) = φ` for test functions (`hm_inner_H10_test`: the `H¹` pairing with a
  test function is the `L²` pairing with `φ - Δφ`);
* `hmSGRep_rlap`, `hmSGRep_heat`: `(P_s g)~` solves the heat equation on `U × (0,∞)`;
* `hmHeatKerE_heat`: the Dirichlet kernel solves the heat equation in `x ∈ U`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Manifold Bundle Filter Metric Function
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  {hμ : IsRiemannianVolume n M μ} {U : Set M} {hU : IsOpen U}

/-! ### From the weak to the pointwise Laplacian -/

section Weak

variable [SigmaCompactSpace M]

/-- **Weak to pointwise Laplacian with a continuous right-hand side.** If `u` is smooth on `U`,
`h` is continuous on `U` and `∫_U u Δf = ∫_U h f` for all test functions `f` on `U`, then
`Δu = h` on `U`. (The IC lemma `rlap_eq_of_weak` is the case of a constant `h`.) -/
theorem hm_rlap_eq_of_weak (hμ : IsRiemannianVolume n M μ) (hU : IsOpen U) {u h : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u U) (hh : ContinuousOn h U)
    (hweak : ∀ f, IsTestFnOn (𝔼 n) U f →
      ∫ z in U, u z * rlap (𝔼 n) f z ∂μ = ∫ z in U, h z * f z ∂μ) :
    ∀ z ∈ U, rlap (𝔼 n) u z = h z := by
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
  have hΔc : ContinuousOn (fun x ↦ rlap (𝔼 n) v x - h x) W :=
    (continuous_rlap (hv.of_le (by simp))).continuousOn.sub (hh.mono hWU)
  have hW0 : ∀ᵐ x ∂μ, x ∈ W → rlap (𝔼 n) v x - h x = 0 := by
    refine hWo.ae_eq_zero_of_integral_contMDiff_smul_eq_zero (I := 𝓘(ℝ, 𝔼 n))
      (hΔc.locallyIntegrableOn hWo.measurableSet) fun g hg hgc hgW ↦ ?_
    have hgU : tsupport g ⊆ U := hgW.trans hWU
    have g1 := integral_mul_rlap hμ (hg.of_le (by simp)) (hv.of_le (by simp)) hgc
      fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
    have g2 := integral_mul_rlap hμ (hv.of_le (by simp)) (hg.of_le (by simp)) hvc
      fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
    have g3 : ∫ x, v x * rlap (𝔼 n) g x ∂μ = ∫ x in U, u x * rlap (𝔼 n) g x ∂μ := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [rlap_eq_zero_of_notMem_tsupport fun h' ↦ hx (hgU h'), mul_zero]]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hxg : x ∈ tsupport g
      · simp only [hvu x (hgW hxg)]
      · simp [rlap_eq_zero_of_notMem_tsupport hxg]
    have g4 : ∫ x in U, h x * g x ∂μ = ∫ x, g x * h x ∂μ := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hx (hgU h'), mul_zero]]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
    have g5 : ∫ x, ⟪rgrad (E := 𝔼 n) g x, rgrad (E := 𝔼 n) v x⟫ ∂μ =
        ∫ x, ⟪rgrad (E := 𝔼 n) v x, rgrad (E := 𝔼 n) g x⟫ ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_comm _ _)
    have hi1 : Integrable (fun x ↦ g x * rlap (𝔼 n) v x) μ :=
      (hg.continuous.mul (continuous_rlap (hv.of_le (by simp)))).integrable_of_hasCompactSupport
        hgc.mul_right
    have hi2 : Integrable (fun x ↦ g x * h x) μ := by
      have h1 : IntegrableOn (fun x ↦ g x * h x) (tsupport g) μ :=
        (hg.continuous.continuousOn.mul (hh.mono hgU)).integrableOn_compact hgc
      refine (integrableOn_iff_integrable_of_support_subset ?_).1 h1
      exact (Function.support_mul_subset_left _ _).trans (subset_tsupport g)
    have e : (fun x ↦ g x • (rlap (𝔼 n) v x - h x)) =
        fun x ↦ g x * rlap (𝔼 n) v x - g x * h x := by
      funext x; rw [smul_eq_mul, mul_sub]
    rw [e, integral_sub hi1 hi2, g1, g5, ← g2, g3, hweak g ⟨hg, hgc, hgU⟩, g4, sub_self]
  have hWeq : EqOn (fun x ↦ rlap (𝔼 n) v x - h x) 0 W :=
    Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hWo.measurableSet).2 hW0) hWo
      hΔc continuousOn_const
  have hloc : u =ᶠ[𝓝 z] v := by
    filter_upwards [hWo.mem_nhds (hzW (mem_singleton z))] with x hx
    exact (hvu x hx).symm
  rw [rlap_congr ((hv z).of_le (by simp)) hloc]
  have := hWeq (hzW (mem_singleton z))
  simp only [Pi.zero_apply] at this
  linarith

end Weak

/-! ### The resolvent inverts `1 - Δ` on test functions -/

/-- The Laplacian of a test function on `U` is a test function on `U`. -/
theorem hm_rlap_isTestFnOn {φ : M → ℝ} (hφ : IsTestFnOn (𝔼 n) U φ) :
    IsTestFnOn (𝔼 n) U (rlap (𝔼 n) φ) := by
  have hsub : tsupport (rlap (𝔼 n) φ) ⊆ tsupport φ :=
    closure_minimal (fun x hx ↦ by
      by_contra h'
      exact hx (rlap_eq_zero_of_notMem_tsupport h')) (isClosed_tsupport φ)
  exact ⟨heatSpec_contMDiff_rlap hφ.1,
    IsCompact.of_isClosed_subset hφ.2.1 (isClosed_tsupport _) hsub, hsub.trans hφ.2.2⟩

/-- `Δφ` as a test function. -/
def hmLapTest (φ : HmTest hμ U) : HmTest hμ U :=
  (⟨rlap (𝔼 n) (φ : M → ℝ), hm_rlap_isTestFnOn (hmFn_isTest φ)⟩ : mTestSubmodule (𝔼 n) U)

theorem hmLapTest_apply (φ : HmTest hμ U) : (hmLapTest φ : M → ℝ) = rlap (𝔼 n) (φ : M → ℝ) :=
  rfl

/-- The `L²(U)` pairing with a test function, through any representative. -/
theorem hm_inner_toL2_eq (v : HmL2 μ U) {w : M → ℝ} (hw : w =ᵐ[μ.restrict U] ⇑v)
    (ψ : HmTest hμ U) : ⟪v, hmToL2 hμ U ψ⟫ = ∫ x in U, w x * ψ x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hw, hmToL2_ae ψ] with x h1 h2
  rw [← h1, h2, real_inner_eq_mul]

section Res

variable [SigmaCompactSpace M]

/-- `⟪w, φ⟫_{H¹} = ⟪ι w, φ - Δφ⟫_{L²}` for `w ∈ H¹₀(U)` and a test function `φ`. -/
theorem hm_inner_H10_test (hU : IsOpen U) (φ : HmTest hμ U) (w : HmH10 hμ U) :
    ⟪w, (φ : HmH10 hμ U)⟫ = ⟪hmIota hμ hU w, hmToL2 hμ U (φ - hmLapTest φ)⟫ := by
  refine UniformSpace.Completion.induction_on w
    (isClosed_eq (by fun_prop) (by fun_prop)) fun ψ ↦ ?_
  rw [UniformSpace.Completion.inner_coe, hmIota_apply_coe, map_sub, inner_sub_right,
    hm_inner_toL2, hm_inner_toL2, hmTest_inner_def, hmLapTest_apply]
  have := integral_mul_rlap hμ ((hmFn_contMDiff ψ).of_le (by simp))
    ((hmFn_contMDiff φ).of_le (by simp)) (hmFn_hasCompactSupport ψ)
    fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  linarith

/-- `G (φ - Δφ) = φ` for a test function `φ`. -/
theorem hmRes_lapTest (hU : IsOpen U) (φ : HmTest hμ U) :
    hmRes hμ hU (hmToL2 hμ U (φ - hmLapTest φ)) = hmToL2 hμ U φ := by
  have h : (hmIota hμ hU).adjoint (hmToL2 hμ U (φ - hmLapTest φ)) = (φ : HmH10 hμ U) := by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm, ← hm_inner_H10_test hU φ w]
    exact real_inner_comm _ _
  show hmIota hμ hU ((hmIota hμ hU).adjoint _) = _
  rw [h, hmIota_apply_coe]

end Res

/-! ### The heat equation for `(P_s g)~` -/

/-- `P_a (D((-λ)^j e^{-λ b}) g) = D((-λ)^j e^{-λ(a+b)}) g`. -/
theorem hmSG_hmSGd (E : HmEig hμ hU) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (j : ℕ)
    (g : HmL2 μ U) :
    hmSG E.b E.hl a (hmSGd E.b E.hl j b g) = hmSGd E.b E.hl j (a + b) g := by
  rw [hmSGd_pos _ _ j hb, hmSGd_pos _ _ j (by linarith)]
  refine E.b.repr.injective (lp.ext (funext fun i ↦ ?_))
  simp only [hmSG, hmDiag_repr, hmMult, max_eq_left ha]
  rw [show -E.lam i * (a + b) = -E.lam i * a + -E.lam i * b by ring, Real.exp_add]
  ring

section Heat

variable [SigmaCompactSpace M]

/-- **`Δ (P_s g)~ = (∂_s P_s g)~`** on `U`, the right-hand side written as
`(P_{s/2} D(-λ e^{-λ s/2}) g)~`. -/
theorem hmSGRep_rlap (E : HmEig hμ hU) {s : ℝ} (hs : 0 < s) (g : HmL2 μ U) {x : M}
    (hx : x ∈ U) :
    rlap (𝔼 n) (hmSGRep E s g) x = hmSGRep E (s / 2) (hmSGd E.b E.hl 1 (s / 2) g) x := by
  have h2 : 0 < s / 2 := by linarith
  obtain ⟨hu0, hae0⟩ := hmSGRep_spec E hs g
  obtain ⟨hu1, hae1⟩ := hmSGRep_spec E h2 (hmSGd E.b E.hl 1 (s / 2) g)
  rw [hmSG_hmSGd E h2.le h2, add_halves] at hae1
  rw [hmSG_eq_hmSGd E.b E.hl hs] at hae0
  refine hm_rlap_eq_of_weak hμ hU hu0 hu1.continuousOn (fun f hf ↦ ?_) x hx
  set φ : HmTest hμ U := (⟨f, hf⟩ : mTestSubmodule (𝔼 n) U) with hφ
  have hres : hmRes hμ hU (E.u s 0 g - E.u s 1 g) = E.u s 0 g := E.res_u_sub hs 0 g
  have k1 : ⟪E.u s 0 g, hmToL2 hμ U (φ - hmLapTest φ)⟫ =
      ⟪E.u s 0 g - E.u s 1 g, hmToL2 hμ U φ⟫ := by
    have e := hmRes_isSymmetric (hμ := hμ) hU (E.u s 0 g - E.u s 1 g)
      (hmToL2 hμ U (φ - hmLapTest φ))
    simp only [ContinuousLinearMap.coe_coe] at e
    rw [hres, hmRes_lapTest hU φ] at e
    exact e
  rw [map_sub, inner_sub_right, inner_sub_left] at k1
  have k2 : ⟪E.u s 0 g, hmToL2 hμ U (hmLapTest φ)⟫ = ⟪E.u s 1 g, hmToL2 hμ U φ⟫ := by
    linarith
  simp only [HmEig.u] at k2
  rw [hm_inner_toL2_eq _ hae0, hm_inner_toL2_eq _ hae1] at k2
  exact k2

/-- The time derivative of `(P_s g)~(x)`. -/
theorem hmSGRep_hasDerivAt (E : HmEig hμ hU) {s : ℝ} (hs : 0 < s) (g : HmL2 μ U) {x : M}
    (hx : x ∈ U) :
    HasDerivAt (fun τ ↦ hmSGRep E τ g x)
      (hmSGRep E (s / 2) (hmSGd E.b E.hl 1 (s / 2) g) x) s := by
  have h2 : 0 < s / 2 := by linarith
  have hd : HasDerivAt (fun τ ↦ hmSGd E.b E.hl 0 (τ - s / 2)) (hmSGd E.b E.hl 1 (s / 2)) s := by
    have := (hmSGd_hasDerivAt E.b E.hl 0 (t := s - s / 2) (by linarith)).comp_sub_const s (s / 2)
    rwa [zero_add, show s - s / 2 = s / 2 by ring] at this
  have hd2 := ((innerSL ℝ (hmKer E (s / 2) x)).hasFDerivAt.comp_hasDerivAt s
    (hd.clm_apply (hasDerivAt_const s g)))
  simp only [innerSL_apply_apply, map_zero, add_zero, Function.comp_def] at hd2
  rw [← hmKer_inner E h2 hx]
  refine hd2.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (show s / 2 < s by linarith)] with τ hτ
  have hτ' : 0 ≤ τ - s / 2 := by simp only [mem_Ioi] at hτ; linarith
  have hτ'' : 0 < τ - s / 2 := by simp only [mem_Ioi] at hτ; linarith
  rw [← hmSG_eq_hmSGd E.b E.hl hτ'', hmKer_inner E h2 hx, ← hmSGRep_add_time E h2 hτ' g hx,
    show s / 2 + (τ - s / 2) = τ by ring]

/-- **Heat equation for `(P_s g)~`**: `∂_s (P_s g)~(x) = Δ (P_s g)~(x)` for `x ∈ U`, `s > 0`. -/
theorem hmSGRep_heat (E : HmEig hμ hU) {s : ℝ} (hs : 0 < s) (g : HmL2 μ U) {x : M}
    (hx : x ∈ U) :
    HasDerivAt (fun τ ↦ hmSGRep E τ g x) (rlap (𝔼 n) (hmSGRep E s g) x) s := by
  rw [hmSGRep_rlap E hs g hx]
  exact hmSGRep_hasDerivAt E hs g hx

/-- **Heat equation for the Dirichlet kernel** in `x ∈ U`. -/
theorem hmHeatKerE_heat (E : HmEig hμ hU) {x : M} (hx : x ∈ U) (y : M) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ hmHeatKerE E x y s) (rlap (𝔼 n) (fun z ↦ hmHeatKerE E z y t) x) t := by
  set ε := t / 2 with hε
  have hε0 : 0 < ε := by linarith
  set g := hmKer E ε y
  have hts : 0 < t - ε := by linarith
  have h1 := (hmSGRep_heat E hts g hx).comp_sub_const t ε
  have hloc : (fun z ↦ hmHeatKerE E z y t) =ᶠ[𝓝 x] hmSGRep E (t - ε) g := by
    filter_upwards [hU.mem_nhds hx] with z hz
    exact hmHeatKerE_eq_rep E hε0 (by linarith) hz y
  have hsm : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 (hmSGRep E (t - ε) g) x :=
    (((hmSGRep_spec E hts g).1.contMDiffAt (hU.mem_nhds hx))).of_le (by simp)
  rw [rlap_congr hsm hloc]
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (show ε < t by linarith)] with s hs
  exact hmHeatKerE_eq_rep E hε0 hs hx y

end Heat

end RicciGeometry
