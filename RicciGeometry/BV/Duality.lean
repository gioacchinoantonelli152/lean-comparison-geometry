module

public import RicciGeometry.BV.Lsc
public import RicciGeometry.BV.GradientBound
public import IntermediateCurvature.Analysis.LipSmoothing3
public import IntermediateCurvature.Analysis.Green
public import IntermediateCurvature.Analysis.LipMeasurable
public import IntermediateCurvature.PDE.H10Calculus

/-!
# Duality for Lipschitz functions: `∫ g div X ≤ ∫_S |∇g|` (easy half)

For a `C¹` vector field `X` with `|X| ≤ 1` vanishing outside a compact set `S` and a Lipschitz function `g`
on a connected manifold with Riemannian volume `μ`:
* `integral_mul_rdiv_eq_neg_integral_inner` (smooth `β`): `∫ β div X = -∫ ⟪∇β, X⟫`;
* `integral_mul_rdiv_le_integral_norm_rgrad`: `∫ g div X ≤ ∫_S |∇g| dμ`, by the smoothing
  `exists_smooth_approx_lipschitz` (uniform on `S`, `L²` gradients on `S`) and the elementary `le_of_forall_sqrt`.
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
  {μ : Measure M}

/-- **Integration by parts against a `C¹` field** for a `C¹` function. -/
theorem integral_mul_rdiv_eq_neg_integral_inner (hμ : IsRiemannianVolume n M μ) {β : M → ℝ}
    (hβ : CMDiff 1 β) {X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} (hX : CMDiff 1 (T% X)) {S : Set M}
    (hS : IsCompact S) (hXS : ∀ z ∉ S, X z = 0) :
    ∫ z, β z * rdiv X z ∂μ = -∫ z, ⟪rgrad (E := 𝔼 n) β z, X z⟫ ∂μ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set Y : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x := β • X with hY
  have hYC : CMDiff 1 (T% Y) := fun z ↦ (hβ z).smul_section (hX z)
  have hYS : ∀ z ∉ S, Y z = 0 := fun z hz ↦ by simp [hY, hXS z hz]
  have hdivY : ∫ z, rdiv Y z ∂μ = 0 := integral_rdiv_eq_zero hμ hYC hS hYS
  have hA : Integrable (fun z ↦ β z * rdiv X z) μ :=
    (hβ.continuous.mul (continuous_rdiv hX)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hS fun z hz ↦ by simp [rdiv_eq_zero_of_notMem hX hS.isClosed hXS hz])
  have hD : Integrable (rdiv Y) μ :=
    (continuous_rdiv hYC).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hS fun z hz ↦ rdiv_eq_zero_of_notMem hYC hS.isClosed hYS hz)
  have hpt : (fun z ↦ ⟪rgrad (E := 𝔼 n) β z, X z⟫) = fun z ↦ rdiv Y z - β z * rdiv X z := by
    funext z
    rw [hY, rdiv_smul' ((hX z).mdifferentiableAt one_ne_zero) ((hβ z).mdifferentiableAt one_ne_zero)]
    ring
  rw [hpt, integral_sub hD hA, hdivY, zero_sub, neg_neg]

/-- `x ≤ x²/(2s) + s/2`. -/
theorem le_sq_div_add {x s : ℝ} (hs : 0 < s) : x ≤ x ^ 2 / (2 * s) + s / 2 := by
  have key : x ^ 2 / (2 * s) + s / 2 - x = (x - s) ^ 2 / (2 * s) := by field_simp; ring
  have := div_nonneg (sq_nonneg (x - s)) (by positivity : (0 : ℝ) ≤ 2 * s)
  linarith

/-- **Duality for Lipschitz functions**: for a Lipschitz `g` and a `C¹` field `X` with `|X| ≤ 1` vanishing
outside the compact set `S`, `∫ g div X dμ ≤ ∫_S |∇g| dμ`. -/
theorem integral_mul_rdiv_le_integral_norm_rgrad (hμ : IsRiemannianVolume n M μ) {g : M → ℝ}
    {K : ℝ≥0} (hg : LipschitzWith K g) {X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x}
    (hX : CMDiff 1 (T% X)) {S : Set M} (hS : IsCompact S) (hXS : ∀ z ∉ S, X z = 0)
    (hXb : ∀ z, ‖X z‖ ≤ 1) :
    ∫ z, g z * rdiv X z ∂μ ≤ ∫ z in S, ‖rgrad (E := 𝔼 n) g z‖ ∂μ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hSm : MeasurableSet S := hS.measurableSet
  have hSfin : μ S ≠ ⊤ := hS.measure_ne_top
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (continuous_rdiv hX).continuousOn
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  set μr := μ.real S with hμr
  have hμr0 : 0 ≤ μr := measureReal_nonneg
  set D := ∫ z in S, ‖rgrad (E := 𝔼 n) g z‖ ∂μ with hD
  have hdz : ∀ z ∉ S, rdiv X z = 0 := fun z hz ↦ rdiv_eq_zero_of_notMem hX hS.isClosed hXS hz
  have hcs : ∀ {c : ℝ}, Integrable (S.indicator fun _ : M ↦ c) μ := fun {c} ↦
    (integrableOn_const hSfin).integrable_indicator hSm
  refine le_of_forall_sqrt (D := C' * μr + (1 + μr) / 2) fun δ hδ hδ1 ↦ ?_
  obtain ⟨β, hβs, -, hβu, hβi, hβL⟩ := exists_smooth_approx_lipschitz hμ hg hS hδ
  have hs : 0 < √δ := Real.sqrt_pos.2 hδ
  have hδs : δ ≤ √δ := by
    have h1 : √δ ≤ 1 := Real.sqrt_le_one.2 hδ1
    nlinarith [Real.sq_sqrt hδ.le]
  have hβ1 : CMDiff 1 β := hβs.of_le (by simp)
  have hga : Integrable (fun z ↦ g z * rdiv X z) μ :=
    (hg.continuous.mul (continuous_rdiv hX)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hS fun z hz ↦ by simp [hdz z hz])
  have hβa : Integrable (fun z ↦ β z * rdiv X z) μ :=
    (hβs.continuous.mul (continuous_rdiv hX)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hS fun z hz ↦ by simp [hdz z hz])
  -- (a) `g` versus `β`
  have ha : ∫ z, g z * rdiv X z ∂μ ≤ ∫ z, β z * rdiv X z ∂μ + √δ * (C' * μr) := by
    have h1 : ∫ z, g z * rdiv X z ∂μ - ∫ z, β z * rdiv X z ∂μ = ∫ z, (g z - β z) * rdiv X z ∂μ := by
      rw [← integral_sub hga hβa]; congr 1; funext z; ring
    have h2 : |∫ z, (g z - β z) * rdiv X z ∂μ| ≤ √δ * (C' * μr) := by
      refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg
        (Eventually.of_forall fun z ↦ abs_nonneg _) (hcs (c := δ * C'))
        (Eventually.of_forall fun z ↦ ?_)).trans ?_)
      · dsimp only
        by_cases hz : z ∈ S
        · rw [indicator_of_mem hz, abs_mul, abs_sub_comm]
          exact mul_le_mul (hβu z hz) ((Real.norm_eq_abs _ ▸ hC z hz).trans (le_max_left _ _))
            (abs_nonneg _) hδ.le
        · simp [hdz z hz, indicator_of_notMem hz]
      · rw [integral_indicator_const _ hSm, smul_eq_mul]
        nlinarith [mul_nonneg hC'0 hμr0]
    linarith [(abs_le.1 h2).2]
  -- (b) the smooth integration by parts
  have hb : ∫ z, β z * rdiv X z ∂μ ≤ D + √δ * ((1 + μr) / 2) := by
    rw [integral_mul_rdiv_eq_neg_integral_inner hμ hβ1 hX hS hXS]
    have hgI : IntegrableOn (fun z ↦ ‖rgrad (E := 𝔼 n) g z‖) S μ :=
      Measure.integrableOn_of_bounded (M := (K : ℝ)) hSfin
        (aestronglyMeasurable_norm_rgrad (n := n) g) (Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_rgrad_le_of_lipschitzWith' hg y)
    have hvI : IntegrableOn (fun z ↦ ‖rgrad (E := 𝔼 n) β z - rgrad (E := 𝔼 n) g z‖ ^ 2 / (2 * √δ)) S μ :=
      hβi.div_const _
    have hAB : IntegrableOn (fun z ↦ ‖rgrad (E := 𝔼 n) g z‖ +
        ‖rgrad (E := 𝔼 n) β z - rgrad (E := 𝔼 n) g z‖ ^ 2 / (2 * √δ)) S μ := hgI.add hvI
    have hBI : IntegrableOn (fun z ↦ ‖rgrad (E := 𝔼 n) g z‖ +
        ‖rgrad (E := 𝔼 n) β z - rgrad (E := 𝔼 n) g z‖ ^ 2 / (2 * √δ) + √δ / 2) S μ :=
      hAB.add (integrableOn_const hSfin)
    have h1 : -∫ z, ⟪rgrad (E := 𝔼 n) β z, X z⟫ ∂μ ≤ ∫ z in S, (‖rgrad (E := 𝔼 n) g z‖ +
        ‖rgrad (E := 𝔼 n) β z - rgrad (E := 𝔼 n) g z‖ ^ 2 / (2 * √δ) + √δ / 2) ∂μ := by
      refine (neg_le_abs _).trans ((abs_integral_le_integral_abs).trans ?_)
      rw [← integral_indicator hSm]
      refine integral_mono_of_nonneg (Eventually.of_forall fun z ↦ abs_nonneg _)
        (hBI.integrable_indicator hSm) (Eventually.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ S
      · rw [indicator_of_mem hz]
        refine (abs_real_inner_le_norm _ _).trans ?_
        have hX1 := hXb z
        have h3 : ‖rgrad (E := 𝔼 n) β z‖ ≤ ‖rgrad (E := 𝔼 n) g z‖ +
            ‖rgrad (E := 𝔼 n) β z - rgrad (E := 𝔼 n) g z‖ := by
          calc _ = ‖rgrad (E := 𝔼 n) g z + (rgrad (E := 𝔼 n) β z - rgrad (E := 𝔼 n) g z)‖ := by
                rw [add_sub_cancel]
            _ ≤ _ := norm_add_le _ _
        have h4 := le_sq_div_add (x := ‖rgrad (E := 𝔼 n) β z - rgrad (E := 𝔼 n) g z‖) hs
        calc ‖rgrad (E := 𝔼 n) β z‖ * ‖X z‖ ≤ ‖rgrad (E := 𝔼 n) β z‖ * 1 :=
              mul_le_mul_of_nonneg_left hX1 (norm_nonneg _)
          _ ≤ _ := by linarith
      · simp [hXS z hz, indicator_of_notMem hz]
    have h2 : ∫ z in S, (‖rgrad (E := 𝔼 n) g z‖ +
        ‖rgrad (E := 𝔼 n) β z - rgrad (E := 𝔼 n) g z‖ ^ 2 / (2 * √δ) + √δ / 2) ∂μ ≤
        D + √δ * ((1 + μr) / 2) := by
      rw [integral_add hAB (integrableOn_const hSfin), integral_add hgI hvI, integral_div,
        setIntegral_const, smul_eq_mul]
      have h5 : (∫ z in S, ‖rgrad (E := 𝔼 n) β z - rgrad (E := 𝔼 n) g z‖ ^ 2 ∂μ) / (2 * √δ) ≤
          √δ / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [Real.mul_self_sqrt hδ.le]
      nlinarith [mul_nonneg hs.le hμr0]
    exact h1.trans h2
  nlinarith

end RicciGeometry
