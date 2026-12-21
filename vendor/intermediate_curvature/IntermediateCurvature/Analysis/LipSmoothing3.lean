module

public import IntermediateCurvature.Analysis.LipSmoothing2
public import IntermediateCurvature.Analysis.Green
public import IntermediateCurvature.Analysis.BochnerPointwise
public import IntermediateCurvature.Analysis.LipNullSet

/-!
# Green's identity and the Dirichlet Poincaré inequality for Lipschitz functions (L1b)

* `exists_global_eq_near`: a function smooth on an open `V` agrees near a compact `K ⊆ V` with a
  smooth function with compact support in `V`;
* **`integral_inner_rgrad_eq_neg_integral_mul_rlap_of_lipschitz`**: for `ψ` Lipschitz with compact
  support in `V` and `F` smooth on `V`, `∫ ⟪∇ψ, ∇F⟫ = -∫ ψ ΔF`;
* **`PDE.DirichletPoincare.lipschitz`**: the Dirichlet Poincaré inequality on `Ω` extends from test
  functions to Lipschitz functions with compact support in `Ω` (for `C ≥ 0`);
* **`exists_smooth_approx_lipschitz`**: smoothing of a Lipschitz function on a compact set `S`.

All three limit passages use `exists_smooth_approx_lipschitz_of_tsupport` with a precision `δ` and
the elementary `le_of_forall_sqrt`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- If `x ≤ y + √δ D` for all `δ ∈ (0, 1]`, then `x ≤ y`. -/
theorem le_of_forall_sqrt {x y D : ℝ} (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → x ≤ y + √δ * D) :
    x ≤ y := by
  by_contra hlt
  push Not at hlt
  have hD : 0 < |D| + 1 := by positivity
  set e := (x - y) / (2 * (|D| + 1)) with he
  have he0 : 0 < e := div_pos (by linarith) (by positivity)
  have hδ0 : 0 < min 1 (e ^ 2) := lt_min one_pos (by positivity)
  have hsq : √(min 1 (e ^ 2)) ≤ e :=
    (Real.sqrt_le_sqrt (min_le_right _ _)).trans (Real.sqrt_sq he0.le).le
  have h1 := h _ hδ0 (min_le_left _ _)
  have h2 : √(min 1 (e ^ 2)) * D ≤ e * (|D| + 1) :=
    calc √(min 1 (e ^ 2)) * D ≤ √(min 1 (e ^ 2)) * |D| :=
          mul_le_mul_of_nonneg_left (le_abs_self D) (Real.sqrt_nonneg _)
      _ ≤ e * (|D| + 1) := mul_le_mul hsq (by linarith) (abs_nonneg _) he0.le
  have h3 : e * (|D| + 1) = (x - y) / 2 := by rw [he]; field_simp
  linarith

/-- `‖a‖² ≤ (1 + s) ‖b‖² + (1 + 1/s) ‖a - b‖²`. -/
theorem norm_sq_le_of_sub {V : Type*} [NormedAddCommGroup V] (a b : V) {s : ℝ} (hs : 0 < s) :
    ‖a‖ ^ 2 ≤ (1 + s) * ‖b‖ ^ 2 + (1 + 1 / s) * ‖a - b‖ ^ 2 := by
  have h1 : ‖a‖ ≤ ‖b‖ + ‖a - b‖ := by
    calc ‖a‖ = ‖b + (a - b)‖ := by rw [add_sub_cancel]
      _ ≤ ‖b‖ + ‖a - b‖ := norm_add_le _ _
  have key : (1 + s) * ‖b‖ ^ 2 + (1 + 1 / s) * ‖a - b‖ ^ 2 - (‖b‖ + ‖a - b‖) ^ 2 =
      (s * ‖b‖ - ‖a - b‖) ^ 2 / s := by field_simp; ring
  have := div_nonneg (sq_nonneg (s * ‖b‖ - ‖a - b‖)) hs.le
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2]

/-- `|⟪a, X⟫| ≤ ‖a‖²/(2s) + s ‖X‖²/2`. -/
theorem abs_inner_le_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (a X : V)
    {s : ℝ} (hs : 0 < s) : |⟪a, X⟫| ≤ ‖a‖ ^ 2 / (2 * s) + s * ‖X‖ ^ 2 / 2 := by
  refine (abs_real_inner_le_norm a X).trans ?_
  have key : ‖a‖ ^ 2 / (2 * s) + s * ‖X‖ ^ 2 / 2 - ‖a‖ * ‖X‖ = (‖a‖ - s * ‖X‖) ^ 2 / (2 * s) := by
    field_simp; ring
  have := div_nonneg (sq_nonneg (‖a‖ - s * ‖X‖)) (by positivity : (0 : ℝ) ≤ 2 * s)
  linarith

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M]

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- A function smooth on an open `V` agrees near a compact `K ⊆ V` with a smooth function with
compact support in `V`. -/
theorem exists_global_eq_near {V K : Set M} (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    {F : M → ℝ} (hF : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ F V) :
    ∃ F' : M → ℝ, CMDiff ∞ F' ∧ HasCompactSupport F' ∧ tsupport F' ⊆ V ∧
      ∀ y ∈ K, F' =ᶠ[𝓝 y] F := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  obtain ⟨V', hV'o, hKV', hV'V, hV'c⟩ := exists_open_between_and_isCompact_closure hK hV hKV
  obtain ⟨θ, hθ1, hθ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, 𝔼 n) (n := ⊤)
    hK.isClosed (hKV'.trans_eq hV'o.interior_eq.symm)
  have hθs : tsupport θ ⊆ closure V' :=
    closure_mono fun y hy ↦ by by_contra h; exact hy (hθ0 y h)
  refine ⟨fun y ↦ θ y * F y, fun z ↦ ?_, ?_, ?_, fun y hy ↦ ?_⟩
  · by_cases hz : z ∈ V
    · exact (θ.contMDiff z).mul (hF.contMDiffAt (hV.mem_nhds hz))
    · have hz' : z ∉ tsupport θ := fun h ↦ hz (hV'V (hθs h))
      refine contMDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz'] with w hw
      simp [hw]
  · exact hV'c.of_isClosed_subset (isClosed_tsupport _)
      ((tsupport_mul_subset_left (f := θ) (g := F)).trans hθs)
  · exact (tsupport_mul_subset_left (f := θ) (g := F)).trans (hθs.trans hV'V)
  · filter_upwards [hθ1.filter_mono (nhds_le_nhdsSet hy)] with w hw
    rw [hw, one_mul]

variable [MeasurableSpace M] [BorelSpace M] [CompleteSpace M] {μ : Measure M}

theorem integrable_norm_rgrad_sq_of_lipschitzWith (hμ : IsRiemannianVolume n M μ) {ψ : M → ℝ}
    {K : ℝ≥0} (hψ : LipschitzWith K ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun y ↦ ‖rgrad (E := 𝔼 n) ψ y‖ ^ 2) μ :=
  (integrable_inner_rgrad_of_lipschitzWith hμ hψ hψ hψc).congr
    (Eventually.of_forall fun _ ↦ real_inner_self_eq_norm_sq _)

/-- **Green's identity for Lipschitz test functions.** -/
theorem integral_inner_rgrad_eq_neg_integral_mul_rlap_of_lipschitz
    (hμ : IsRiemannianVolume n M μ) {ψ F : M → ℝ} {K : ℝ≥0} (hψ : LipschitzWith K ψ)
    (hψc : HasCompactSupport ψ) {V : Set M} (hV : IsOpen V) (hψV : tsupport ψ ⊆ V)
    (hF : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ F V) :
    ∫ y, ⟪rgrad (E := 𝔼 n) ψ y, rgrad (E := 𝔼 n) F y⟫ ∂μ =
      -∫ y, ψ y * rlap (𝔼 n) F y ∂μ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  obtain ⟨V', hV'o, hψV', -, hV'c⟩ := exists_open_between_and_isCompact_closure hψc hV hψV
  obtain ⟨F', hF's, hF'c, -, hF'eq⟩ := exists_global_eq_near hV hψc hψV hF
  obtain ⟨KF, hKF⟩ := exists_lipschitzWith_of_contMDiff hF's hF'c
  have hΔc : Continuous (rlap (𝔼 n) F') := continuous_rlap (hF's.of_le (by simp))
  obtain ⟨Λ₀, hΛ₀⟩ := hV'c.exists_bound_of_continuousOn hΔc.continuousOn
  set Λ := max Λ₀ 0 with hΛ
  set μr := μ.real (closure V') with hμr
  have hμr0 : 0 ≤ μr := measureReal_nonneg
  have hcl : MeasurableSet (closure V') := isClosed_closure.measurableSet
  have hind : ∀ c : ℝ, Integrable ((closure V').indicator fun _ ↦ c) μ := fun c ↦
    (integrableOn_const hV'c.measure_lt_top.ne).integrable_indicator hcl
  have hX : ∫ y, ⟪rgrad (E := 𝔼 n) ψ y, rgrad (E := 𝔼 n) F y⟫ ∂μ =
      ∫ y, ⟪rgrad (E := 𝔼 n) ψ y, rgrad (E := 𝔼 n) F' y⟫ ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ tsupport ψ
    · simp only [rgrad_congr_of_eventuallyEq (hF'eq y hy)]
    · simp only [rgrad_eq_zero_of_notMem_tsupport hy, inner_zero_left]
  have hY : ∫ y, ψ y * rlap (𝔼 n) F y ∂μ = ∫ y, ψ y * rlap (𝔼 n) F' y ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ tsupport ψ
    · simp only [rlap_congr ((hF's y).of_le (by simp)) (hF'eq y hy).symm]
    · simp only [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  rw [hX, hY]
  have hIψ := integrable_inner_rgrad_of_lipschitzWith hμ hψ hKF hF'c
  have hΔψ : Integrable (fun y ↦ ψ y * rlap (𝔼 n) F' y) μ :=
    (hψ.continuous.mul hΔc).integrable_of_hasCompactSupport hψc.mul_right
  set A := ∫ y, ⟪rgrad (E := 𝔼 n) ψ y, rgrad (E := 𝔼 n) F' y⟫ ∂μ with hA
  set Bv := ∫ y, ψ y * rlap (𝔼 n) F' y ∂μ with hBv
  suffices h : |A + Bv| ≤ 0 by have := abs_nonpos_iff.1 h; linarith
  refine le_of_forall_sqrt (D := (1 + (KF : ℝ) ^ 2 * μr) / 2 + Λ * μr) fun δ hδ hδ1 ↦ ?_
  obtain ⟨β, hβ, hβu, -, hβi, hβL⟩ :=
    exists_smooth_approx_lipschitz_of_tsupport hμ hψ hψc hV'o hψV' hδ
  have hβz : ∀ y ∉ closure V', β y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hy (subset_closure (hβ.2.2 h))
  have hψz : ∀ y ∉ closure V', y ∉ tsupport ψ := fun y hy h ↦ hy (subset_closure (hψV' h))
  have hgreen := integral_mul_rlap hμ (hβ.1.of_le (by simp)) (hF's.of_le (by simp)) hV'c hβz
  obtain ⟨Kβ, hKβ⟩ := exists_lipschitzWith_of_contMDiff hβ.1 hβ.2.1
  have hIβ := integrable_inner_rgrad_of_lipschitzWith hμ hKβ hKF hF'c
  have hΔβ : Integrable (fun y ↦ β y * rlap (𝔼 n) F' y) μ :=
    (hβ.1.continuous.mul hΔc).integrable_of_hasCompactSupport hβ.2.1.mul_right
  have e1 : ∫ y, ⟪rgrad (E := 𝔼 n) ψ y - rgrad (E := 𝔼 n) β y, rgrad (E := 𝔼 n) F' y⟫ ∂μ =
      A - ∫ y, ⟪rgrad (E := 𝔼 n) β y, rgrad (E := 𝔼 n) F' y⟫ ∂μ := by
    rw [hA, ← integral_sub hIψ hIβ]; congr 1; funext y; exact inner_sub_left _ _ _
  have e2 : ∫ y, (ψ y - β y) * rlap (𝔼 n) F' y ∂μ =
      Bv - ∫ y, β y * rlap (𝔼 n) F' y ∂μ := by
    rw [hBv, ← integral_sub hΔψ hΔβ]; congr 1; funext y; ring
  have hs : 0 < √δ := Real.sqrt_pos.2 hδ
  have hδs : δ ≤ √δ := by
    have h1 : √δ ≤ 1 := Real.sqrt_le_one.2 hδ1
    nlinarith [Real.sq_sqrt hδ.le]
  -- the gradient term
  have hT1 : |∫ y, ⟪rgrad (E := 𝔼 n) ψ y - rgrad (E := 𝔼 n) β y, rgrad (E := 𝔼 n) F' y⟫ ∂μ| ≤
      √δ * ((1 + (KF : ℝ) ^ 2 * μr) / 2) := by
    have hb : Integrable (fun y ↦ ‖rgrad (E := 𝔼 n) β y - rgrad (E := 𝔼 n) ψ y‖ ^ 2 / (2 * √δ) +
        (closure V').indicator (fun _ ↦ √δ * (KF : ℝ) ^ 2 / 2) y) μ :=
      (hβi.div_const _).add (hind _)
    refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg
      (Eventually.of_forall fun y ↦ abs_nonneg _) hb (Eventually.of_forall fun y ↦ ?_)).trans ?_)
    · dsimp only
      by_cases hy : y ∈ closure V'
      · rw [indicator_of_mem hy]
        refine (abs_inner_le_sq _ _ hs).trans ?_
        rw [norm_sub_rev]
        gcongr
        exact norm_rgrad_le_of_lipschitzWith hKF y
      · have hψy := rgrad_eq_zero_of_notMem_tsupport (E := 𝔼 n) (hψz y hy)
        have hβy : rgrad (E := 𝔼 n) β y = 0 := rgrad_eq_zero_of_notMem_tsupport fun h ↦
          hy (subset_closure (hβ.2.2 h))
        simp [hψy, hβy, indicator_of_notMem hy]
    · rw [integral_add (hβi.div_const _) (hind _), integral_div, integral_indicator_const _ hcl,
        smul_eq_mul]
      have h1 : (∫ y, ‖rgrad (E := 𝔼 n) β y - rgrad (E := 𝔼 n) ψ y‖ ^ 2 ∂μ) / (2 * √δ) ≤
          √δ / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [Real.mul_self_sqrt hδ.le]
      nlinarith
  -- the zeroth-order term
  have hT2 : |∫ y, (ψ y - β y) * rlap (𝔼 n) F' y ∂μ| ≤ √δ * (Λ * μr) := by
    refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg
      (Eventually.of_forall fun y ↦ abs_nonneg _) (hind (δ * Λ))
      (Eventually.of_forall fun y ↦ ?_)).trans ?_)
    · dsimp only
      by_cases hy : y ∈ closure V'
      · rw [indicator_of_mem hy, abs_mul, abs_sub_comm]
        exact mul_le_mul (hβu y) ((Real.norm_eq_abs _ ▸ hΛ₀ y hy).trans (le_max_left _ _))
          (abs_nonneg _) hδ.le
      · simp [image_eq_zero_of_notMem_tsupport (hψz y hy), hβz y hy, indicator_of_notMem hy]
    · rw [integral_indicator_const _ hcl, smul_eq_mul]
      have hΛ0 : 0 ≤ Λ := le_max_right _ _
      nlinarith [mul_nonneg hΛ0 hμr0]
  have hsum : A + Bv = ∫ y, ⟪rgrad (E := 𝔼 n) ψ y - rgrad (E := 𝔼 n) β y,
      rgrad (E := 𝔼 n) F' y⟫ ∂μ + ∫ y, (ψ y - β y) * rlap (𝔼 n) F' y ∂μ := by
    rw [e1, e2]; linarith
  rw [hsum]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- **Dirichlet Poincaré inequality for Lipschitz functions** with compact support in `Ω`. -/
theorem PDE.DirichletPoincare.lipschitz {Ω : Set M} {C : ℝ}
    (hP : PDE.DirichletPoincare (n := n) μ Ω C) (hC : 0 ≤ C) (hμ : IsRiemannianVolume n M μ)
    {ψ : M → ℝ} {K : ℝ≥0} (hψ : LipschitzWith K ψ) (hψc : HasCompactSupport ψ)
    (hψΩ : tsupport ψ ⊆ Ω) (hΩ : IsOpen Ω) :
    ∫ y, ψ y ^ 2 ∂μ ≤ C * ∫ y, ‖rgrad (E := 𝔼 n) ψ y‖ ^ 2 ∂μ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  obtain ⟨V', hV'o, hψV', hV'Ω, hV'c⟩ := exists_open_between_and_isCompact_closure hψc hΩ hψΩ
  obtain ⟨B, hB⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  have hcl : MeasurableSet (closure V') := isClosed_closure.measurableSet
  have hind : ∀ c : ℝ, Integrable ((closure V').indicator fun _ ↦ c) μ := fun c ↦
    (integrableOn_const hV'c.measure_lt_top.ne).integrable_indicator hcl
  set G := ∫ y, ‖rgrad (E := 𝔼 n) ψ y‖ ^ 2 ∂μ with hG
  have hG0 : 0 ≤ G := integral_nonneg fun y ↦ sq_nonneg _
  set μr := μ.real (closure V') with hμr
  have hμr0 : 0 ≤ μr := measureReal_nonneg
  have hsq : ∀ g : M → ℝ, Continuous g → HasCompactSupport g →
      Integrable (fun y ↦ g y ^ 2) μ := fun g hg hgc ↦ by
    have hc : HasCompactSupport (fun y ↦ g y ^ 2) := hgc.comp_left (g := fun t : ℝ ↦ t ^ 2)
      (by norm_num)
    exact (hg.pow 2).integrable_of_hasCompactSupport hc
  have hψ2 := hsq ψ hψ.continuous hψc
  have hGi := integrable_norm_rgrad_sq_of_lipschitzWith hμ hψ hψc
  refine le_of_forall_sqrt (D := C * (G + 2) + 2 * |B| * μr) fun δ hδ hδ1 ↦ ?_
  obtain ⟨β, hβ, hβu, -, hβi, hβL⟩ :=
    exists_smooth_approx_lipschitz_of_tsupport hμ hψ hψc hV'o hψV' hδ
  have hβΩ : PDE.IsTestFnOn (𝔼 n) Ω β := ⟨hβ.1, hβ.2.1, hβ.2.2.trans (subset_closure.trans hV'Ω)⟩
  have hPβ := hP β hβΩ
  have hs : 0 < √δ := Real.sqrt_pos.2 hδ
  have hδs : δ ≤ √δ := by
    have h1 : √δ ≤ 1 := Real.sqrt_le_one.2 hδ1
    nlinarith [Real.sq_sqrt hδ.le]
  have hβ2 := hsq β hβ.1.continuous hβ.2.1
  obtain ⟨Kβ, hKβ⟩ := exists_lipschitzWith_of_contMDiff hβ.1 hβ.2.1
  have hβG := integrable_norm_rgrad_sq_of_lipschitzWith hμ hKβ hβ.2.1
  have ha : ∫ y, ψ y ^ 2 ∂μ ≤ ∫ y, β y ^ 2 ∂μ + μr * (δ * (2 * |B|)) := by
    rw [← smul_eq_mul, ← integral_indicator_const _ hcl, ← integral_add hβ2 (hind _)]
    refine integral_mono hψ2 (hβ2.add (hind _)) fun y ↦ ?_
    by_cases hy : y ∈ closure V'
    · simp only [indicator_of_mem hy]
      have hψB : |ψ y| ≤ |B| := (Real.norm_eq_abs _ ▸ hB y).trans (le_abs_self _)
      have hd : |ψ y - β y| ≤ δ := by rw [abs_sub_comm]; exact hβu y
      have h1 : ψ y ^ 2 - β y ^ 2 = 2 * ψ y * (ψ y - β y) - (ψ y - β y) ^ 2 := by ring
      have h2 : 2 * ψ y * (ψ y - β y) ≤ 2 * (|B| * δ) := by
        have := abs_le.1 ((abs_mul (ψ y) (ψ y - β y)).symm ▸
          (mul_le_mul hψB hd (abs_nonneg _) (abs_nonneg _)))
        nlinarith [this.2]
      nlinarith [sq_nonneg (ψ y - β y)]
    · have : y ∉ tsupport ψ := fun h ↦ hy (subset_closure (hψV' h))
      simp only [indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport this]
      nlinarith [sq_nonneg (β y)]
  have hb : ∫ y, ‖rgrad (E := 𝔼 n) β y‖ ^ 2 ∂μ ≤ (1 + √δ) * G + (1 + 1 / √δ) * δ := by
    have hint : Integrable (fun y ↦ (1 + √δ) * ‖rgrad (E := 𝔼 n) ψ y‖ ^ 2 +
        (1 + 1 / √δ) * ‖rgrad (E := 𝔼 n) β y - rgrad (E := 𝔼 n) ψ y‖ ^ 2) μ :=
      (hGi.const_mul _).add (hβi.const_mul _)
    refine (integral_mono hβG hint fun y ↦ norm_sq_le_of_sub _ _ hs).trans ?_
    rw [integral_add (hGi.const_mul _) (hβi.const_mul _), integral_const_mul,
      integral_const_mul]
    gcongr
  have hc : (1 + 1 / √δ) * δ = δ + √δ := by
    field_simp
    linear_combination -Real.mul_self_sqrt hδ.le
  rw [hc] at hb
  calc ∫ y, ψ y ^ 2 ∂μ ≤ C * ((1 + √δ) * G + (δ + √δ)) + μr * (δ * (2 * |B|)) := by
        nlinarith [mul_le_mul_of_nonneg_left hb hC]
    _ ≤ C * G + √δ * (C * (G + 2) + 2 * |B| * μr) := by
        nlinarith [mul_le_mul_of_nonneg_left hδs hC, mul_le_mul_of_nonneg_right hδs
          (by positivity : (0 : ℝ) ≤ 2 * |B| * μr), mul_nonneg hC hG0, mul_nonneg hs.le hG0]

omit [CompleteSpace M] in
/-- **Smoothing of a Lipschitz function on a compact set** (with `L²` control of the gradient
error on the set). -/
theorem exists_smooth_approx_lipschitz (hμ : IsRiemannianVolume n M μ) {K : ℝ≥0} {f : M → ℝ}
    (hf : LipschitzWith K f) {S : Set M} (hS : IsCompact S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ β : M → ℝ, CMDiff ∞ β ∧ HasCompactSupport β ∧ (∀ y ∈ S, |β y - f y| ≤ δ) ∧
      IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) β y - rgrad (E := 𝔼 n) f y‖ ^ 2) S μ ∧
      ∫ y in S, ‖rgrad (E := 𝔼 n) β y - rgrad (E := 𝔼 n) f y‖ ^ 2 ∂μ ≤ δ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  obtain ⟨U, hUo, hSU, -, hUc⟩ :=
    exists_open_between_and_isCompact_closure hS isOpen_univ (subset_univ S)
  obtain ⟨B, hB⟩ := hUc.exists_bound_of_continuousOn hf.continuous.continuousOn
  set fc : M → ℝ := fun y ↦ max (-|B|) (min |B| (f y)) with hfc
  have hfcL : LipschitzWith K fc := (hf.const_min _).const_max _
  have hfcB : ∀ y, |fc y| ≤ (|B|).toNNReal := fun y ↦ by
    rw [Real.coe_toNNReal _ (abs_nonneg _), abs_le]
    constructor
    · exact le_max_left _ _
    · exact max_le (by linarith [abs_nonneg B]) (min_le_left _ _)
  have hfceq : ∀ y ∈ U, fc y = f y := fun y hy ↦ by
    have h := (Real.norm_eq_abs _ ▸ hB y (subset_closure hy)).trans (le_abs_self B)
    rw [abs_le] at h
    simp only [hfc, min_eq_right h.2, max_eq_right h.1]
  obtain ⟨θ, hθ1, hθ0, hθI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, 𝔼 n)
    (n := ⊤) hS.isClosed (hSU.trans_eq hUo.interior_eq.symm)
  have hθs : tsupport θ ⊆ closure U := closure_mono fun y hy ↦ by by_contra h; exact hy (hθ0 y h)
  have hθc : HasCompactSupport θ := hUc.of_isClosed_subset (isClosed_tsupport _) hθs
  obtain ⟨Kθ, hKθ⟩ := exists_lipschitzWith_of_contMDiff θ.contMDiff hθc
  set f' : M → ℝ := fun y ↦ θ y * fc y with hf'
  have hf'L := lipschitzWith_mul_of_abs_le hKθ hfcL (A := 1) (B := (|B|).toNNReal)
    (fun y ↦ by rw [abs_of_nonneg (hθI y).1]; exact_mod_cast (hθI y).2) hfcB
  have hf'c : HasCompactSupport f' := hUc.of_isClosed_subset (isClosed_tsupport _)
    ((tsupport_mul_subset_left (f := θ) (g := fc)).trans hθs)
  have hf'eq : ∀ y ∈ S, f' =ᶠ[𝓝 y] f := fun y hy ↦ by
    filter_upwards [hθ1.filter_mono (nhds_le_nhdsSet hy), hUo.mem_nhds (hSU hy)] with z hz hzU
    simp only [hf', hz, one_mul, hfceq z hzU]
  obtain ⟨β, hβ, hβu, -, hβi, hβL⟩ := exists_smooth_approx_lipschitz_of_tsupport hμ hf'L hf'c
    isOpen_univ (subset_univ _) hδ
  have heq : EqOn (fun y ↦ ‖rgrad (E := 𝔼 n) β y - rgrad (E := 𝔼 n) f' y‖ ^ 2)
      (fun y ↦ ‖rgrad (E := 𝔼 n) β y - rgrad (E := 𝔼 n) f y‖ ^ 2) S := fun y hy ↦ by
    simp only [rgrad_congr_of_eventuallyEq (hf'eq y hy)]
  refine ⟨β, hβ.1, hβ.2.1, fun y hy ↦ ?_, hβi.integrableOn.congr_fun heq hS.measurableSet, ?_⟩
  · have := hβu y
    have h : θ y * fc y = f y := (hf'eq y hy).eq_of_nhds
    rwa [h] at this
  · rw [← setIntegral_congr_fun hS.measurableSet heq]
    exact (setIntegral_le_integral hβi (Eventually.of_forall fun y ↦ sq_nonneg _)).trans hβL

end IntermediateCurvature
