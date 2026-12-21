module

public import RicciGeometry.Analysis.MoserWeakSob
public import RicciGeometry.Analysis.MoserWeakAux
public import RicciGeometry.Analysis.MoserWeakOuter
public import RicciGeometry.Analysis.MoserWeakPointwise

/-!
# The truncated weak Moser step

`mw_trunc_step`: Caccioppoli (test function `η² H(v)`, `H ≈ v^{β-1}`) combined with the limit Sobolev
inequality for `η Φ(v)`, `Φ ≈ v^{β/2}`, for a strong `H^{1,2}_loc` limit `v ≥ ε` a.e., with the smooth
outer functions of `MoserWeakOuter.lean`.  The bound is independent of the truncation level.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M]

/-- **Sobolev step for `η Φ(v)`** (first part of `mw_trunc_step`). -/
theorem mw_cacc_sob (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {y : M} {r : ℝ} (hr : 0 < r) (hkr : -1 ≤ k * r ^ 2) {Ω : Set M} (hΩ : IsOpen Ω)
    (hBΩ : eball y (ENNReal.ofReal r) ⊆ Ω) {η : M → ℝ} (hη : CMDiff ∞ η)
    (hηc : HasCompactSupport η) (hKB : tsupport η ⊆ eball y (ENNReal.ofReal r))
    (hη01 : ∀ x, η x ∈ Icc (0 : ℝ) 1) {cg : ℝ} (hηgrad : ∀ x, ‖rgrad (E := 𝔼 n) η x‖ ≤ cg)
    {v : M → ℝ} {V : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} (hv : IsH12LocLimit μ Ω v V)
    (hvm : AEStronglyMeasurable v (μ.restrict Ω))
    (hVm : ∀ X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x, IsTestFieldOn Ω X →
      AEStronglyMeasurable (fun x ↦ ⟪V x, X x⟫) (μ.restrict Ω))
    (hVn : AEMeasurable (fun x ↦ ‖V x‖ₑ) (μ.restrict Ω)) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    {LΦ : ℝ≥0} (hLΦ : ∀ t, ‖deriv Φ t‖ ≤ LΦ) :
    ((μ (eball y (ENNReal.ofReal r)))⁻¹ *
        ∫⁻ x in tsupport η, ENNReal.ofReal (((η x * Φ (v x)) ^ 2) ^ sobExp n) ∂μ) ^
        (1 / sobExp n) ≤
      ENNReal.ofReal (sobConst n) * ((μ (eball y (ENNReal.ofReal r)))⁻¹ *
        (ENNReal.ofReal (r ^ 2) * ∫⁻ x in tsupport η, ‖Φ (v x) • rgrad (E := 𝔼 n) η x +
            (η x * deriv Φ (v x)) • V x‖ₑ ^ 2 ∂μ +
          2 * ∫⁻ x in tsupport η, ‖η x * Φ (v x)‖ₑ ^ 2 ∂μ)) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have hfin : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set K := tsupport η with hKd
  have hK : IsCompact K := hηc
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hKΩ : K ⊆ Ω := hKB.trans hBΩ
  have hη0 : ∀ x ∉ K, η x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hmono : μ.restrict K ≤ μ.restrict Ω := Measure.restrict_mono hKΩ le_rfl
  have hvK : AEStronglyMeasurable v (μ.restrict K) := hvm.mono_measure hmono
  have hVnK : AEMeasurable (fun x ↦ ‖V x‖ₑ) (μ.restrict K) := hVn.mono_measure hmono
  have hη1' : ∀ x, ‖η x‖ ≤ 1 := fun x ↦ by
    have := hη01 x
    rw [Real.norm_of_nonneg this.1]; exact this.2
  have hηe : ∀ x, ‖η x‖ₑ ≤ 1 := fun x ↦ by
    rw [← ofReal_norm]; simpa using ENNReal.ofReal_le_ofReal (hη1' x)
  obtain ⟨w, hw, hlim⟩ := hv
  obtain ⟨h1, h2⟩ := hlim K hK hKΩ
  obtain ⟨c1, c2⟩ := comp_smooth_tendsto hK hw h1 h2 hvK.aemeasurable hVnK hΦ hLΦ
  have hΦw : ∀ j, CMDiff ∞ (fun x ↦ Φ (w j x)) := fun j ↦ hΦ.comp_contMDiff (hw j)
  have hΦv : AEStronglyMeasurable (fun x ↦ Φ (v x)) (μ.restrict K) :=
    hΦ.continuous.comp_aestronglyMeasurable hvK
  have hΦ'v : AEStronglyMeasurable (fun x ↦ deriv Φ (v x)) (μ.restrict K) :=
    (hΦ.continuous_deriv (by simp)).comp_aestronglyMeasurable hvK
  have hcg0 : 0 ≤ cg := (norm_nonneg _).trans (hηgrad y)
  have hgη : ∀ x, ‖rgrad (E := 𝔼 n) η x‖ₑ ≤ ENNReal.ofReal cg := fun x ↦ by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (by simpa using hηgrad x)
  set e1 : ℕ → M → ℝ≥0∞ := fun j x ↦ ‖Φ (w j x) - Φ (v x)‖ₑ with he1
  set e2 : ℕ → M → ℝ≥0∞ := fun j x ↦
    ‖rgrad (E := 𝔼 n) (fun x ↦ Φ (w j x)) x - deriv Φ (v x) • V x‖ₑ with he2
  have he1m : ∀ j, AEMeasurable (e1 j) (μ.restrict K) := fun j ↦
    (((hΦ.continuous.comp (hw j).continuous).aestronglyMeasurable).sub hΦv).enorm
  have he2m : ∀ j, AEMeasurable (e2 j) (μ.restrict K) := fun j ↦
    aemeasurable_enorm_sub_smul hΩ hK hKΩ hVm hVnK (cmdiff_infty_rgrad (hΦw j)) hΦ'v
  set A : ℕ → M → ℝ≥0∞ := fun j x ↦ ENNReal.ofReal cg * e1 j x + e2 j x with hA
  have hAm : ∀ j, AEMeasurable (A j) (μ.restrict K) := fun j ↦
    ((he1m j).const_mul _).add (he2m j)
  have hAt : Tendsto (fun j ↦ ∫⁻ x in K, A j x ^ 2 ∂μ) atTop (𝓝 0) :=
    tendsto_lintegral_add_sq (fun j ↦ (he1m j).const_mul _)
      (tendsto_lintegral_const_mul_sq ENNReal.ofReal_ne_top c1) c2
  have hA't : Tendsto (fun j ↦ ∫⁻ x in K, e1 j x ^ 2 ∂μ) atTop (𝓝 0) := c1
  -- the limit objects
  set W : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x := fun x ↦
    Φ (v x) • rgrad (E := 𝔼 n) η x + (η x * deriv Φ (v x)) • V x with hWd
  set hh : M → ℝ := fun x ↦ η x * Φ (v x) with hhd
  have hWn : AEMeasurable (fun x ↦ ‖W x‖ₑ) (μ.restrict K) :=
    aemeasurable_enorm_smul_add_smul hΩ hK hKΩ hVm hVnK (cmdiff_infty_rgrad hη) hΦv
      (hη.continuous.aestronglyMeasurable.mul hΦ'v)
  have hhn : AEMeasurable (fun x ↦ ‖hh x‖ₑ) (μ.restrict K) :=
    (hη.continuous.aestronglyMeasurable.mul hΦv).enorm
  have hgrad : ∀ j, ∀ x ∈ K, ‖rgrad (E := 𝔼 n) (fun x ↦ η x * Φ (w j x)) x‖ₑ ≤ A j x + ‖W x‖ₑ := by
    intro j x _
    have hd1 : MDiffAt η x := (hη x).mdifferentiableAt (by simp)
    have hd2 : MDiffAt (fun x ↦ Φ (w j x)) x := ((hΦw j) x).mdifferentiableAt (by simp)
    rw [rgrad_mul hd1 hd2]
    have e : η x • rgrad (E := 𝔼 n) (fun x ↦ Φ (w j x)) x + Φ (w j x) • rgrad (E := 𝔼 n) η x =
        (η x • (rgrad (E := 𝔼 n) (fun x ↦ Φ (w j x)) x - deriv Φ (v x) • V x) +
          (Φ (w j x) - Φ (v x)) • rgrad (E := 𝔼 n) η x) + W x := by
      simp only [hWd, smul_sub, sub_smul, mul_smul]; abel
    rw [e]
    have hX : ‖η x • (rgrad (E := 𝔼 n) (fun x ↦ Φ (w j x)) x - deriv Φ (v x) • V x)‖ₑ ≤ e2 j x := by
      rw [enorm_smul]
      calc ‖η x‖ₑ * ‖rgrad (E := 𝔼 n) (fun x ↦ Φ (w j x)) x - deriv Φ (v x) • V x‖ₑ ≤
          1 * ‖rgrad (E := 𝔼 n) (fun x ↦ Φ (w j x)) x - deriv Φ (v x) • V x‖ₑ := by
            gcongr; exact hηe x
        _ = e2 j x := one_mul _
    have hY : ‖(Φ (w j x) - Φ (v x)) • rgrad (E := 𝔼 n) η x‖ₑ ≤ ENNReal.ofReal cg * e1 j x := by
      rw [enorm_smul, mul_comm]
      exact mul_le_mul' (hgη x) le_rfl
    refine (enorm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (enorm_add_le _ _).trans ?_
    calc _ ≤ e2 j x + ENNReal.ofReal cg * e1 j x := add_le_add hX hY
      _ = A j x := add_comm _ _
  have hval : ∀ j, ∀ x ∈ K, ‖η x * Φ (w j x)‖ₑ ≤ e1 j x + ‖hh x‖ₑ := by
    intro j x _
    have e : η x * Φ (w j x) = η x * (Φ (w j x) - Φ (v x)) + hh x := by simp only [hhd]; ring
    rw [e]
    refine (enorm_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [enorm_mul]
    calc ‖η x‖ₑ * ‖Φ (w j x) - Φ (v x)‖ₑ ≤ 1 * ‖Φ (w j x) - Φ (v x)‖ₑ := by
          gcongr; exact hηe x
      _ = _ := one_mul _
  have hae : ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∀ᵐ x ∂μ.restrict K,
      Tendsto (fun j ↦ η x * Φ (w (ms j) x)) atTop (𝓝 (hh x)) := by
    obtain ⟨ms, hms, hlim'⟩ := exists_ae_tendsto_of_lintegral_sq (μ := μ) (K := K)
      (f := fun j x ↦ Φ (w j x)) (g := fun x ↦ Φ (v x))
      (fun j ↦ (hΦ.continuous.comp (hw j).continuous).measurable.aemeasurable) hΦv.aemeasurable c1
    exact ⟨ms, hms, by filter_upwards [hlim'] with x hx using hx.const_mul (η x)⟩
  have hSob := mw_sobolev_limit hn hk hRic hμ hr hkr hK hKB
    (w := fun j x ↦ η x * Φ (w j x)) (fun j ↦ hη.mul (hΦw j))
    (fun j x hx ↦ by simp [hη0 x hx]) (h := hh) (W := W) (A := A) (A' := e1) hAm he1m hWn hhn hAt
    hA't hgrad hval hae
  exact hSob

/-- **Caccioppoli bound** (second part of `mw_trunc_step`): the weak inequality with the test function
`η² H(v)` and the pointwise algebra give an `L²` bound for the limit gradient of `η Φ(v)`. -/
theorem mw_cacc_bound {μ : Measure M} (hμ : IsRiemannianVolume n M μ) {Ω : Set M} (hΩ : IsOpen Ω)
    {η : M → ℝ} (hη : CMDiff ∞ η) (hηc : HasCompactSupport η) (hηΩ : tsupport η ⊆ Ω)
    (hη01 : ∀ x, η x ∈ Icc (0 : ℝ) 1) {cg : ℝ} (hηgrad : ∀ x, ‖rgrad (E := 𝔼 n) η x‖ ≤ cg)
    {A : Set M} (hKA : tsupport η ⊆ A) {v : M → ℝ} {V : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x}
    (hv : IsH12LocLimit μ Ω v V) (hvm : AEStronglyMeasurable v (μ.restrict Ω))
    (hVm : ∀ X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x, IsTestFieldOn Ω X →
      AEStronglyMeasurable (fun x ↦ ⟪V x, X x⟫) (μ.restrict Ω))
    (hVn : AEMeasurable (fun x ↦ ‖V x‖ₑ) (μ.restrict Ω)) {lam : ℝ} (hlam : 0 ≤ lam)
    (hs : IsWeakSubsolution (n := n) μ Ω v lam) {ε : ℝ} (hε : 0 < ε)
    (hv0 : ∀ᵐ x ∂μ.restrict Ω, ε ≤ v x) {p : ℝ} (hp : 1 ≤ p)
    (hS : ∫⁻ x in A, ENNReal.ofReal (v x) ^ (2 * p) ∂μ ≠ ⊤)
    {Φ H g : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hH : ContDiff ℝ ∞ H) {LΦ LH : ℝ≥0}
    (hLΦ : ∀ t, ‖deriv Φ t‖ ≤ LΦ) (hLH : ∀ t, ‖deriv H t‖ ≤ LH) (hH0 : ∀ t, 0 ≤ H t)
    (hg : ∀ t, ε ≤ t → 0 ≤ g t ∧ deriv Φ t = p * g t ∧ deriv H t = (2 * p - 1) * g t ^ 2 ∧
      0 ≤ Φ t ∧ Φ t ≤ t ^ p ∧ H t ≤ t ^ (2 * p - 1) ∧ H t ≤ ((2 * p - 1) / p) * g t * Φ t) :
    ∫⁻ x in tsupport η, ‖Φ (v x) • rgrad (E := 𝔼 n) η x + (η x * deriv Φ (v x)) • V x‖ₑ ^ 2 ∂μ ≤
      10 * (ENNReal.ofReal (cg ^ 2) * ∫⁻ x in A, ENNReal.ofReal (v x) ^ (2 * p) ∂μ) +
        ENNReal.ofReal ((4 * p ^ 2 / (2 * p - 1)) * lam) *
          ∫⁻ x in A, ENNReal.ofReal (v x) ^ (2 * p) ∂μ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have hfin : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hp0 : 0 < p := by linarith
  set S := ∫⁻ x in A, ENNReal.ofReal (v x) ^ (2 * p) ∂μ with hSd
  set K := tsupport η with hKd
  have hK : IsCompact K := hηc
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hKΩ : K ⊆ Ω := hηΩ
  have hη0 : ∀ x ∉ K, η x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hgη0 : ∀ x ∉ K, rgrad (E := 𝔼 n) η x = 0 := fun x hx ↦
    rgrad_eq_zero_of_notMem_tsupport hx
  have hmono : μ.restrict K ≤ μ.restrict Ω := Measure.restrict_mono hKΩ le_rfl
  have hvK : AEStronglyMeasurable v (μ.restrict K) := hvm.mono_measure hmono
  have hVnK : AEMeasurable (fun x ↦ ‖V x‖ₑ) (μ.restrict K) := hVn.mono_measure hmono
  have hvK0 : ∀ᵐ x ∂μ.restrict K, ε ≤ v x := ae_restrict_of_ae_restrict_of_subset hKΩ hv0
  have hvK0' : ∀ᵐ x ∂μ, x ∈ K → ε ≤ v x := (ae_restrict_iff' hKm).1 hvK0
  have hVmK : ∀ X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x, IsTestFieldOn Ω X →
      AEStronglyMeasurable (fun x ↦ ⟪V x, X x⟫) (μ.restrict K) := fun X hX ↦
    (hVm X hX).mono_measure hmono
  have hη1' : ∀ x, ‖η x‖ ≤ 1 := fun x ↦ by
    have := hη01 x
    rw [Real.norm_of_nonneg this.1]; exact this.2
  have hcg0 : 0 ≤ cg := (norm_nonneg _).trans (hηgrad (Classical.arbitrary M))
  have hJ := hv.inner_rgrad_le_comp hμ hΩ hvm hVm hVn hs hH hLH hH0 hη hηc hKΩ
  obtain ⟨w, hw, hlim⟩ := hv
  obtain ⟨h1, h2⟩ := hlim K hK hKΩ
  have hV2 := lintegral_enorm_sq_lt_top_of_tendsto hK hw h2
  have hv2 := lintegral_sq_lt_top_of_tendsto_continuous hK (fun j ↦ (hw j).continuous) h1
  have hΦv : AEStronglyMeasurable (fun x ↦ Φ (v x)) (μ.restrict K) :=
    hΦ.continuous.comp_aestronglyMeasurable hvK
  set W : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x := fun x ↦
    Φ (v x) • rgrad (E := 𝔼 n) η x + (η x * deriv Φ (v x)) • V x with hWd
  have hvpow : ∀ x, ε ≤ v x → ENNReal.ofReal (v x ^ (2 * p)) = ENNReal.ofReal (v x) ^ (2 * p) :=
    fun x hx ↦ (ENNReal.ofReal_rpow_of_nonneg (hε.le.trans hx) (by linarith)).symm
  have hSK : ∫⁻ x in K, ENNReal.ofReal (v x) ^ (2 * p) ∂μ ≤ S := lintegral_mono_set hKA
  -- the pointwise Caccioppoli bound
  set c2 : ℝ := 4 * p ^ 2 / (2 * p - 1) with hc2
  have hm : 0 < 2 * p - 1 := by linarith
  have hc20 : 0 ≤ c2 := by positivity
  set F1 : M → ℝ := fun x ↦ Φ (v x) ^ 2 * ‖rgrad (E := 𝔼 n) η x‖ ^ 2 with hF1
  set J : M → ℝ := fun x ↦ 2 * η x * H (v x) * ⟪V x, rgrad (E := 𝔼 n) η x⟫ +
    η x ^ 2 * deriv H (v x) * ‖V x‖ ^ 2 with hJd
  set Q : M → ℝ := fun x ↦ v x * (η x ^ 2 * H (v x)) with hQ
  have hpt : ∀ᵐ x ∂μ, x ∈ K → ‖W x‖ ^ 2 ≤ 10 * F1 x + c2 * J x := by
    filter_upwards [hvK0'] with x hx hxK
    obtain ⟨hg0, hdΦ, hdH, hΦ0, -, -, hHle⟩ := hg (v x) (hx hxK)
    have := mw_pointwise (rgrad (E := 𝔼 n) η x) (V x) (e := η x) (P := Φ (v x)) (g := g (v x))
      (H := H (v x)) hp (hη01 x).1 hΦ0 hg0 (hH0 _) hHle
    have e1' : W x = Φ (v x) • rgrad (E := 𝔼 n) η x + (η x * (p * g (v x))) • V x := by
      simp only [hWd, hdΦ]
    have e2' : η x ^ 2 * deriv H (v x) * ‖V x‖ ^ 2 =
        η x ^ 2 * ((2 * p - 1) * g (v x) ^ 2) * ‖V x‖ ^ 2 := by rw [hdH]
    rw [e1']
    simp only [hJd, hF1, e2', hc2]
    exact this
  -- integrability and the pointwise bounds of the integrands
  have hF1m : AEStronglyMeasurable F1 (μ.restrict K) :=
    (hΦv.pow 2).mul ((continuous_norm_rgrad_of_two (hη.of_le (by simp))).pow 2).aestronglyMeasurable
  have hF10 : ∀ x, 0 ≤ F1 x := fun x ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hF1K : ∀ x ∉ K, F1 x = 0 := fun x hx ↦ by simp [hF1, hgη0 x hx]
  have hF1b : ∀ᵐ x ∂μ.restrict K, ENNReal.ofReal (F1 x) ≤
      ENNReal.ofReal (cg ^ 2) * ENNReal.ofReal (v x) ^ (2 * p) := by
    filter_upwards [hvK0] with x hx
    obtain ⟨-, -, -, hΦ0, hΦle, -, -⟩ := hg (v x) hx
    have hv0' : 0 ≤ v x := hε.le.trans hx
    have h1 : Φ (v x) ^ 2 ≤ v x ^ (2 * p) := by
      calc Φ (v x) ^ 2 ≤ (v x ^ p) ^ 2 := pow_le_pow_left₀ hΦ0 hΦle 2
        _ = v x ^ (2 * p) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hv0']; norm_num [mul_comm]
    have h2 : ‖rgrad (E := 𝔼 n) η x‖ ^ 2 ≤ cg ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by simpa using hηgrad x) 2
    have hb : F1 x ≤ cg ^ 2 * v x ^ (2 * p) := by
      calc F1 x = Φ (v x) ^ 2 * ‖rgrad (E := 𝔼 n) η x‖ ^ 2 := rfl
        _ ≤ v x ^ (2 * p) * cg ^ 2 := mul_le_mul h1 h2 (sq_nonneg _) (Real.rpow_nonneg hv0' _)
        _ = _ := mul_comm _ _
    rw [← hvpow x hx, ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hb
  have hF1i : Integrable F1 μ := by
    refine integrable_of_le_lintegral hK hF1m hF1K
      (D := fun x ↦ ENNReal.ofReal (cg ^ 2) * ENNReal.ofReal (v x) ^ (2 * p)) ?_ ?_
    · filter_upwards [hF1b] with x hx
      rwa [Real.enorm_of_nonneg (hF10 x)]
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hSK.trans_lt hS.lt_top)
  -- `J` is integrable
  have hHv2 := lintegral_comp_sq_lt_top hK hH hLH hv2
  have hHv : AEStronglyMeasurable (fun x ↦ H (v x)) (μ.restrict K) :=
    hH.continuous.comp_aestronglyMeasurable hvK
  have hJm : AEStronglyMeasurable J (μ.restrict K) := by
    have hdH' : AEStronglyMeasurable (fun x ↦ deriv H (v x)) (μ.restrict K) :=
      (hH.continuous_deriv (by simp)).comp_aestronglyMeasurable hvK
    have hgm : AEStronglyMeasurable (fun x ↦ ⟪V x, rgrad (E := 𝔼 n) η x⟫) (μ.restrict K) :=
      hVmK _ (isTestFieldOn_rgrad (n := n) hη hηc hKΩ)
    have hVr : AEStronglyMeasurable (fun x ↦ ‖V x‖) (μ.restrict K) := by
      simpa using hVnK.ennreal_toReal.aestronglyMeasurable
    exact (((aestronglyMeasurable_const.mul hη.continuous.aestronglyMeasurable).mul hHv).mul hgm).add
      (((hη.continuous.pow 2).aestronglyMeasurable.mul hdH').mul (hVr.pow 2))
  have hJb : ∀ x, |J x| ≤ (cg + LH) * (H (v x) ^ 2 + ‖V x‖ ^ 2) := fun x ↦ by
    have hin : |⟪V x, rgrad (E := 𝔼 n) η x⟫| ≤ ‖V x‖ * cg :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (by simpa using hηgrad x) (norm_nonneg _))
    have hdH : |deriv H (v x)| ≤ LH := by simpa using hLH (v x)
    have hη' : |η x| ≤ 1 := by simpa using hη1' x
    have t1 : |2 * η x * H (v x) * ⟪V x, rgrad (E := 𝔼 n) η x⟫| ≤
        2 * |H (v x)| * (‖V x‖ * cg) := by
      rw [abs_mul, abs_mul, abs_mul, abs_two]
      calc 2 * |η x| * |H (v x)| * |⟪V x, rgrad (E := 𝔼 n) η x⟫| ≤
          2 * 1 * |H (v x)| * (‖V x‖ * cg) := by gcongr
        _ = _ := by ring
    have t2 : |η x ^ 2 * deriv H (v x) * ‖V x‖ ^ 2| ≤ LH * ‖V x‖ ^ 2 := by
      rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_norm]
      calc |η x| ^ 2 * |deriv H (v x)| * ‖V x‖ ^ 2 ≤ 1 ^ 2 * LH * ‖V x‖ ^ 2 := by gcongr
        _ = _ := by ring
    have ha := sq_abs (H (v x))
    have ha' : cg * |H (v x)| ^ 2 = cg * H (v x) ^ 2 := by rw [ha]
    have h0 : |J x| ≤ |2 * η x * H (v x) * ⟪V x, rgrad (E := 𝔼 n) η x⟫| +
        |η x ^ 2 * deriv H (v x) * ‖V x‖ ^ 2| := abs_add_le _ _
    have hLH0 : (0 : ℝ) ≤ LH := LH.2
    have e1 : 2 * |H (v x)| * (‖V x‖ * cg) ≤ cg * (H (v x) ^ 2 + ‖V x‖ ^ 2) := by
      nlinarith [mul_nonneg hcg0 (sq_nonneg (|H (v x)| - ‖V x‖)), ha']
    have e2 : (LH : ℝ) * ‖V x‖ ^ 2 ≤ LH * (H (v x) ^ 2 + ‖V x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (H (v x))]) hLH0
    linarith
  have hJi : Integrable J μ := by
    refine integrable_of_le_lintegral hK hJm (fun x hx ↦ by simp [hJd, hη0 x hx])
      (D := fun x ↦ ENNReal.ofReal (cg + LH) * (‖H (v x)‖ₑ ^ 2 + ‖V x‖ₑ ^ 2)) ?_ ?_
    · refine Eventually.of_forall fun x ↦ ?_
      rw [← ofReal_norm, Real.norm_eq_abs]
      refine (ENNReal.ofReal_le_ofReal (hJb x)).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ofReal_sq_real, ofReal_norm_sq]
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      rw [lintegral_add_left' (hHv.enorm.pow_const 2)]
      exact ENNReal.add_lt_top.2 ⟨hHv2, hV2⟩
  -- `Q`
  have hQm : AEStronglyMeasurable Q (μ.restrict K) :=
    hvK.mul (((hη.continuous.pow 2).aestronglyMeasurable).mul hHv)
  have hQK : ∀ x ∉ K, Q x = 0 := fun x hx ↦ by simp [hQ, hη0 x hx]
  have hQb : ∀ᵐ x ∂μ.restrict K, ENNReal.ofReal (Q x) ≤ ENNReal.ofReal (v x) ^ (2 * p) := by
    filter_upwards [hvK0] with x hx
    obtain ⟨-, -, -, -, -, hHle, -⟩ := hg (v x) hx
    have hv0' : 0 < v x := hε.trans_le hx
    have hη2 : η x ^ 2 ≤ 1 := by nlinarith [hη01 x |>.1, hη01 x |>.2]
    have e : v x ^ (2 * p) = v x * v x ^ (2 * p - 1) := by
      conv_lhs => rw [show 2 * p = 1 + (2 * p - 1) by ring]
      rw [Real.rpow_add hv0', Real.rpow_one]
    rw [← hvpow x hx]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [e]
    calc Q x = v x * (η x ^ 2 * H (v x)) := rfl
      _ ≤ v x * (1 * v x ^ (2 * p - 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hη2 hHle (hH0 _) zero_le_one) hv0'.le
      _ = _ := by rw [one_mul]
  have hQ0 : ∀ᵐ x ∂μ, x ∈ K → 0 ≤ Q x := by
    filter_upwards [hvK0'] with x hx hxK
    exact mul_nonneg (hε.le.trans (hx hxK)) (mul_nonneg (sq_nonneg _) (hH0 _))
  have hQi : Integrable Q μ := by
    refine integrable_of_le_lintegral hK hQm hQK
      (D := fun x ↦ ENNReal.ofReal (v x) ^ (2 * p)) ?_ (hSK.trans_lt hS.lt_top)
    filter_upwards [hQb, (ae_restrict_iff' hKm).2 hQ0] with x hx h0
    rwa [Real.enorm_of_nonneg h0]
  -- the Caccioppoli bound for `∫⁻_K ‖W‖²`
  have hsuppF : ∀ f : M → ℝ, (∀ x ∉ K, f x = 0) →
      Function.support (fun x ↦ ENNReal.ofReal (f x)) ⊆ K := fun f hf x hx ↦ by
    by_contra hxK; exact hx (by simp [hf x hxK])
  have hnn : 0 ≤ᵐ[μ] fun x ↦ 10 * F1 x + c2 * J x := by
    filter_upwards [hpt] with x hx
    by_cases hxK : x ∈ K
    · exact (sq_nonneg _).trans (hx hxK)
    · simp [hF1, hJd, hgη0 x hxK, hη0 x hxK]
  have hFi : Integrable (fun x ↦ 10 * F1 x + c2 * J x) μ := (hF1i.const_mul 10).add (hJi.const_mul c2)
  have hW1 : ∫⁻ x in K, ‖W x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (∫ x, (10 * F1 x + c2 * J x) ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hFi hnn]
    calc ∫⁻ x in K, ‖W x‖ₑ ^ 2 ∂μ ≤ ∫⁻ x in K, ENNReal.ofReal (10 * F1 x + c2 * J x) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [(ae_restrict_iff' hKm).2 hpt] with x hx
          rw [← ofReal_norm_sq]
          exact ENNReal.ofReal_le_ofReal hx
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hFint : ∫ x, (10 * F1 x + c2 * J x) ∂μ ≤
      10 * ∫ x, F1 x ∂μ + c2 * (lam * ∫ x, Q x ∂μ) := by
    rw [integral_add (hF1i.const_mul 10) (hJi.const_mul c2), integral_const_mul,
      integral_const_mul]
    have := mul_le_mul_of_nonneg_left hJ hc20
    linarith
  have hF1l : ENNReal.ofReal (∫ x, F1 x ∂μ) ≤ ENNReal.ofReal (cg ^ 2) * S := by
    rw [ofReal_integral_eq_lintegral_ofReal hF1i (Eventually.of_forall hF10),
      ← setLIntegral_eq_of_support_subset (hsuppF F1 hF1K)]
    calc ∫⁻ x in K, ENNReal.ofReal (F1 x) ∂μ ≤
          ∫⁻ x in K, ENNReal.ofReal (cg ^ 2) * ENNReal.ofReal (v x) ^ (2 * p) ∂μ :=
          lintegral_mono_ae hF1b
      _ = ENNReal.ofReal (cg ^ 2) * ∫⁻ x in K, ENNReal.ofReal (v x) ^ (2 * p) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by gcongr
  have hQnn : 0 ≤ᵐ[μ] Q := by
    filter_upwards [hQ0] with x hx
    by_cases hxK : x ∈ K
    · exact hx hxK
    · simp [hQK x hxK]
  have hQl : ENNReal.ofReal (∫ x, Q x ∂μ) ≤ S := by
    rw [ofReal_integral_eq_lintegral_ofReal hQi hQnn,
      ← setLIntegral_eq_of_support_subset (hsuppF Q hQK)]
    exact (lintegral_mono_ae hQb).trans hSK
  have h1 : ENNReal.ofReal (∫ x, (10 * F1 x + c2 * J x) ∂μ) ≤
      10 * (ENNReal.ofReal (cg ^ 2) * S) + ENNReal.ofReal (c2 * lam) * S := by
    calc ENNReal.ofReal (∫ x, (10 * F1 x + c2 * J x) ∂μ)
        ≤ ENNReal.ofReal (10 * ∫ x, F1 x ∂μ + c2 * (lam * ∫ x, Q x ∂μ)) :=
          ENNReal.ofReal_le_ofReal hFint
      _ ≤ ENNReal.ofReal (10 * ∫ x, F1 x ∂μ) + ENNReal.ofReal (c2 * (lam * ∫ x, Q x ∂μ)) :=
          ENNReal.ofReal_add_le
      _ = 10 * ENNReal.ofReal (∫ x, F1 x ∂μ) +
            ENNReal.ofReal (c2 * lam) * ENNReal.ofReal (∫ x, Q x ∂μ) := by
          rw [← mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 10),
            ENNReal.ofReal_mul (mul_nonneg hc20 hlam), ENNReal.ofReal_ofNat]
      _ ≤ _ := by gcongr
  exact hW1.trans h1

/-- **The truncated weak Moser step.** See the module docstring.  With `p = β/2 ≥ 1`
(`β = 2p`), `v ≥ ε > 0` a.e. on `Ω`, `Φ, H, g` as in `exists_mw_outer`, and
`S = ∫⁻_{B_σ} v^{2p} < ∞`:
`(|B|⁻¹ ∫⁻_{B_ρ} (Φ(v)²)^s)^{1/s} ≤ C_S · 164 β (r/(σ-ρ))² |B|⁻¹ S`, `s = sobExp n`. -/
theorem mw_trunc_step (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {y : M} {r : ℝ} (hr : 0 < r) (hkr : -1 ≤ k * r ^ 2) {Ω : Set M} (hΩ : IsOpen Ω)
    (hBΩ : eball y (ENNReal.ofReal r) ⊆ Ω) {v : M → ℝ}
    {V : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} (hv : IsH12LocLimit μ Ω v V)
    (hvm : AEStronglyMeasurable v (μ.restrict Ω))
    (hVm : ∀ X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x, IsTestFieldOn Ω X →
      AEStronglyMeasurable (fun x ↦ ⟪V x, X x⟫) (μ.restrict Ω))
    (hVn : AEMeasurable (fun x ↦ ‖V x‖ₑ) (μ.restrict Ω)) {lam : ℝ} (hlam : 0 ≤ lam)
    (hlamr : lam * r ^ 2 ≤ 1) (hs : IsWeakSubsolution (n := n) μ Ω v lam) {ε : ℝ} (hε : 0 < ε)
    (hv0 : ∀ᵐ x ∂μ.restrict Ω, ε ≤ v x) {ρ σ p : ℝ} (hρ : 0 ≤ ρ) (hρσ : ρ < σ) (hσr : σ < r)
    (hp : 1 ≤ p)
    (hS : ∫⁻ x in eball y (ENNReal.ofReal σ), ENNReal.ofReal (v x) ^ (2 * p) ∂μ ≠ ⊤)
    {Φ H g : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hH : ContDiff ℝ ∞ H) {LΦ LH : ℝ≥0}
    (hLΦ : ∀ t, ‖deriv Φ t‖ ≤ LΦ) (hLH : ∀ t, ‖deriv H t‖ ≤ LH) (hH0 : ∀ t, 0 ≤ H t)
    (hg : ∀ t, ε ≤ t → 0 ≤ g t ∧ deriv Φ t = p * g t ∧ deriv H t = (2 * p - 1) * g t ^ 2 ∧
      0 ≤ Φ t ∧ Φ t ≤ t ^ p ∧ H t ≤ t ^ (2 * p - 1) ∧ H t ≤ ((2 * p - 1) / p) * g t * Φ t) :
    ((μ (eball y (ENNReal.ofReal r)))⁻¹ *
        ∫⁻ x in eball y (ENNReal.ofReal ρ), ENNReal.ofReal ((Φ (v x) ^ 2) ^ sobExp n) ∂μ) ^
        (1 / sobExp n) ≤
      ENNReal.ofReal (sobConst n * (164 * (2 * p) * (r / (σ - ρ)) ^ 2)) *
        ((μ (eball y (ENNReal.ofReal r)))⁻¹ *
          ∫⁻ x in eball y (ENNReal.ofReal σ), ENNReal.ofReal (v x) ^ (2 * p) ∂μ) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have hfin : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hp0 : 0 < p := by linarith
  have hσρ : 0 < σ - ρ := by linarith
  set s := sobExp n with hsd
  have hs0 : 0 < s := sobExp_pos n
  set S := ∫⁻ x in eball y (ENNReal.ofReal σ), ENNReal.ofReal (v x) ^ (2 * p) ∂μ with hSd
  set VE := μ (eball y (ENNReal.ofReal r)) with hVEd
  have hσsub : eball y (ENNReal.ofReal σ) ⊆ eball y (ENNReal.ofReal r) :=
    eball_subset_eball (ENNReal.ofReal_le_ofReal hσr.le)
  obtain ⟨η, hη, hη01, hη1, hηsupp, hηc, hηgrad⟩ :=
    exists_smooth_cutoff_between (E := 𝔼 n) y hρ hρσ
  set cg : ℝ := 4 / (σ - ρ) with hcg
  set K := tsupport η with hKd
  have hK : IsCompact K := hηc
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hKσ : K ⊆ eball y (ENNReal.ofReal σ) := hηsupp
  have hKB : K ⊆ eball y (ENNReal.ofReal r) := hKσ.trans hσsub
  have hKΩ : K ⊆ Ω := hKB.trans hBΩ
  have hSob := mw_cacc_sob hn hk hRic hμ hr hkr hΩ hBΩ hη hηc hKB hη01 (cg := cg) hηgrad hv hvm
    hVm hVn hΦ hLΦ
  have hS2 := mw_cacc_bound hμ hΩ hη hηc hKΩ hη01 (cg := cg) hηgrad hKσ hv hvm hVm hVn hlam hs hε
    hv0 hp hS hΦ hH hLΦ hLH hH0 hg
  have hmono : μ.restrict K ≤ μ.restrict Ω := Measure.restrict_mono hKΩ le_rfl
  have hvK0 : ∀ᵐ x ∂μ.restrict K, ε ≤ v x :=
    ae_restrict_of_ae_restrict_of_subset hKΩ hv0
  have hη1' : ∀ x, ‖η x‖ ≤ 1 := fun x ↦ by
    have := hη01 x
    rw [Real.norm_of_nonneg this.1]; exact this.2
  have hηe : ∀ x, ‖η x‖ₑ ≤ 1 := fun x ↦ by
    rw [← ofReal_norm]; simpa using ENNReal.ofReal_le_ofReal (hη1' x)
  set hh : M → ℝ := fun x ↦ η x * Φ (v x) with hhd
  -- left side: `B_ρ ⊆ K`, `η = 1` there
  have hρK : eball y (ENNReal.ofReal ρ) ⊆ K := fun x hx ↦ by
    have hx1 : η x = 1 := hη1 x (eball_subset_closedEBall hx)
    exact subset_tsupport η (by simp [hx1])
  have hLHS : ∫⁻ x in eball y (ENNReal.ofReal ρ), ENNReal.ofReal ((Φ (v x) ^ 2) ^ s) ∂μ ≤
      ∫⁻ x in K, ENNReal.ofReal ((hh x ^ 2) ^ s) ∂μ := by
    calc ∫⁻ x in eball y (ENNReal.ofReal ρ), ENNReal.ofReal ((Φ (v x) ^ 2) ^ s) ∂μ
        = ∫⁻ x in eball y (ENNReal.ofReal ρ), ENNReal.ofReal ((hh x ^ 2) ^ s) ∂μ := by
          refine setLIntegral_congr_fun measurableSet_eball fun x hx ↦ ?_
          simp only [hhd, hη1 x (eball_subset_closedEBall hx), one_mul]
      _ ≤ _ := lintegral_mono_set hρK
  have hSK : ∫⁻ x in K, ENNReal.ofReal (v x) ^ (2 * p) ∂μ ≤ S := lintegral_mono_set hKσ
  have hh2 : ∫⁻ x in K, ‖hh x‖ₑ ^ 2 ∂μ ≤ S := by
    refine le_trans (lintegral_mono_ae ?_) hSK
    filter_upwards [hvK0] with x hx
    obtain ⟨-, -, -, hΦ0, hΦle, -, -⟩ := hg (v x) hx
    have hv0' : 0 ≤ v x := hε.le.trans hx
    calc ‖hh x‖ₑ ^ 2 ≤ ENNReal.ofReal (v x ^ p) ^ 2 := by
          gcongr
          simp only [hhd, enorm_mul]
          calc ‖η x‖ₑ * ‖Φ (v x)‖ₑ ≤ 1 * ‖Φ (v x)‖ₑ := by gcongr; exact hηe x
            _ = ENNReal.ofReal (Φ (v x)) := by
                rw [one_mul, ← ofReal_norm, Real.norm_of_nonneg hΦ0]
            _ ≤ _ := ENNReal.ofReal_le_ofReal hΦle
      _ = ENNReal.ofReal (v x) ^ (2 * p) := by
          rw [← ENNReal.ofReal_rpow_of_nonneg hv0' (by linarith), ← ENNReal.rpow_natCast,
            ← ENNReal.rpow_mul]; norm_num [mul_comm]
  set c2 : ℝ := 4 * p ^ 2 / (2 * p - 1) with hc2
  have hm : 0 < 2 * p - 1 := by linarith
  have hc20 : 0 ≤ c2 := by positivity
  -- constants
  have hT1 : 1 ≤ (r / (σ - ρ)) ^ 2 := by
    have : 1 ≤ r / (σ - ρ) := (one_le_div hσρ).2 (by linarith)
    exact one_le_pow₀ this
  set T := (r / (σ - ρ)) ^ 2 with hT
  have hcoef : r ^ 2 * (10 * cg ^ 2) = 160 * T := by rw [hcg, hT]; field_simp; ring
  have hc2le : c2 ≤ 4 * p := by rw [hc2, div_le_iff₀ hm]; nlinarith
  have hreal : r ^ 2 * (10 * cg ^ 2) + r ^ 2 * (c2 * lam) + 2 ≤ 164 * (2 * p) * T := by
    have h1 : r ^ 2 * (c2 * lam) ≤ 4 * p := by
      calc r ^ 2 * (c2 * lam) = c2 * (lam * r ^ 2) := by ring
        _ ≤ c2 * 1 := by gcongr
        _ ≤ 4 * p := by linarith
    rw [hcoef]
    nlinarith
  have hco : ENNReal.ofReal (r ^ 2 * (10 * cg ^ 2) + r ^ 2 * (c2 * lam) + 2) =
      ENNReal.ofReal (r ^ 2) * (10 * ENNReal.ofReal (cg ^ 2)) +
        ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (c2 * lam) + 2 := by
    rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_add (by positivity)
      (by positivity), ENNReal.ofReal_mul (sq_nonneg r), ENNReal.ofReal_mul (sq_nonneg r),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 10)]
    simp
  have hZ : ENNReal.ofReal (r ^ 2) * ∫⁻ x in K, ‖Φ (v x) • rgrad (E := 𝔼 n) η x +
        (η x * deriv Φ (v x)) • V x‖ₑ ^ 2 ∂μ + 2 * ∫⁻ x in K, ‖hh x‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal (164 * (2 * p) * T) * S := by
    calc _ ≤ ENNReal.ofReal (r ^ 2) * (10 * (ENNReal.ofReal (cg ^ 2) * S) +
            ENNReal.ofReal (c2 * lam) * S) + 2 * S :=
          add_le_add (mul_le_mul' le_rfl hS2) (mul_le_mul' le_rfl hh2)
      _ = ENNReal.ofReal (r ^ 2 * (10 * cg ^ 2) + r ^ 2 * (c2 * lam) + 2) * S := by
          rw [hco]; ring
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hreal) le_rfl
  calc (VE⁻¹ * ∫⁻ x in eball y (ENNReal.ofReal ρ), ENNReal.ofReal ((Φ (v x) ^ 2) ^ s) ∂μ) ^
        (1 / s) ≤ (VE⁻¹ * ∫⁻ x in K, ENNReal.ofReal ((hh x ^ 2) ^ s) ∂μ) ^ (1 / s) :=
        ENNReal.rpow_le_rpow (mul_le_mul' le_rfl hLHS) (by positivity)
    _ ≤ ENNReal.ofReal (sobConst n) * (VE⁻¹ * (ENNReal.ofReal (r ^ 2) *
          ∫⁻ x in K, ‖Φ (v x) • rgrad (E := 𝔼 n) η x + (η x * deriv Φ (v x)) • V x‖ₑ ^ 2 ∂μ +
          2 * ∫⁻ x in K, ‖hh x‖ₑ ^ 2 ∂μ)) := hSob
    _ ≤ ENNReal.ofReal (sobConst n) * (VE⁻¹ * (ENNReal.ofReal (164 * (2 * p) * T) * S)) := by
        gcongr
    _ = _ := by rw [ENNReal.ofReal_mul (sobConst_nonneg n)]; ring

end RicciGeometry
