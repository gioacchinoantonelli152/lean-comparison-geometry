module

public import RicciGeometry.Poisson.ChartRegularity
public import RicciGeometry.Poisson.GlobalPoincare
public import RicciGeometry.Bochner.LichnerowiczLambdaOne

/-!
# Scalar Poisson equation on a closed connected manifold

* `IsClosedPoissonSeq.integral_mul_rlap_eq`: `∫ (lim φ_k) Δg dμ = ∫ f g dμ` for smooth `g`
  (generalizes IC `IsPoissonSeq.integral_mul_rlap_eq`).
* `rlap_eq_of_weak_closed`: a smooth function a.e. equal to a weak solution of `Δw = f` solves
  `Δw = f` pointwise (generalizes IC `rlap_eq_of_weak` from constants to a smooth `f`).
* `exists_poisson_closed`: for smooth mean-zero `f` on a closed connected manifold there is a smooth
  `u` with `Δu = f` (variational sequence, chart regularity, gluing as in IC
  `exists_poisson_interior`, global Poincaré inequality).
* `closedPoissonInput_holds`: discharges `ClosedPoissonInput`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

variable [CompactSpace M] {C : ℝ} {φ : ℕ → M → ℝ}

/-- `φ_k → lim φ_k` a.e. and in `L²(μ)`. -/
theorem IsClosedPoissonSeq.l2 (hμ : IsRiemannianVolume n M μ) {F : M → ℝ}
    (hD : IsClosedPoissonSeq (n := n) μ F C φ) (hC : 0 ≤ C) :
    (∀ᵐ x ∂μ, Tendsto (fun k ↦ φ k x) atTop (𝓝 (limFn φ x))) ∧
      Tendsto (fun k ↦ eLpNorm (φ k - limFn φ) 2 μ) atTop (𝓝 0) := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  exact limUnder_ae_and_tendsto_eLpNorm (μ := μ) (f := φ)
    (fun k ↦ (hD.1 k).continuous.aestronglyMeasurable) hC
    (fun k l ↦ by
      simp_rw [Real.norm_eq_abs, sq_abs]
      exact (((hD.1 k).sub (hD.1 l)).continuous.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    (fun N k l hk hl ↦ by
      simp_rw [Real.norm_eq_abs, sq_abs]
      exact hD.2.2.1 N k l hk hl)

/-- **Weak Poisson equation** for `lim φ_k`. -/
theorem IsClosedPoissonSeq.integral_mul_rlap_eq
    (hμ : IsRiemannianVolume n M μ) {F : M → ℝ} (hD : IsClosedPoissonSeq (n := n) μ F C φ)
    (hC : 0 ≤ C) {g : M → ℝ} (hg : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ g) :
    ∫ z, limFn φ z * rlap (𝔼 n) g z ∂μ = ∫ z, F z * g z ∂μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hcs : ∀ h : M → ℝ, HasCompactSupport h := fun h ↦ HasCompactSupport.of_compactSpace h
  set K := (univ : Set M) with hKdef
  have hK : IsCompact K := isCompact_univ
  have hθc : Continuous (rlap (𝔼 n) g) := continuous_rlap (hg.of_le (by simp))
  obtain ⟨Λ, hΛ⟩ := hθc.bounded_above_of_compact_support (hcs _)
  have hk : ∀ k, ∫ z, φ k z * rlap (𝔼 n) g z ∂μ = -dirE (n := n) μ (φ k) g := fun k ↦
    integral_mul_rlap hμ ((hD.1 k).of_le (by simp)) (hg.of_le (by simp)) (hcs _)
      fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  obtain ⟨hae, hL2⟩ := hD.l2 hμ hC
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hL2K : Tendsto (fun k ↦ eLpNorm (φ k - limFn φ) 2 (μ.restrict K)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL2 (fun _ ↦ bot_le)
      fun k ↦ eLpNorm_mono_measure _ Measure.restrict_le_self
  have hmk : ∀ k, MemLp (φ k) 2 (μ.restrict K) := fun k ↦ by
    obtain ⟨B, hB⟩ := (hD.1 k).continuous.bounded_above_of_compact_support (hcs _)
    exact MemLp.of_bound (hD.1 k).continuous.aestronglyMeasurable B (Eventually.of_forall hB)
  have hml : MemLp (limFn φ) 2 (μ.restrict K) :=
    memLp_of_tendsto_eLpNorm hmk (aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ (hmk k).aestronglyMeasurable) (ae_restrict_of_ae hae)) hL2K
  have hlim := tendsto_integral_inner_of_tendsto_eLpNorm hmk hml hθc.aestronglyMeasurable hΛ hL2K
  simp_rw [real_inner_eq_mul] at hlim
  have hsK : ∀ h : M → ℝ, ∫ z in K, h z * rlap (𝔼 n) g z ∂μ = ∫ z, h z * rlap (𝔼 n) g z ∂μ :=
    fun h ↦ by rw [hKdef, Measure.restrict_univ]
  simp_rw [hsK, hk] at hlim
  have h2 : Tendsto (fun k ↦ -dirE (n := n) μ (φ k) g) atTop (𝓝 (∫ z, F z * g z ∂μ)) := by
    have := (tendsto_const_nhds (x := ∫ z, F z * g z ∂μ)).sub (hD.2.2.2.2 g hg)
    simp only [sub_zero, sub_add_cancel_left] at this
    exact this
  exact tendsto_nhds_unique hlim h2

/-- A smooth function a.e. equal to a weak solution of `Δw = f` (`f` smooth) solves `Δw = f`. -/
theorem rlap_eq_of_weak_closed (hμ : IsRiemannianVolume n M μ) {u F f : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u) (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f)
    (hae : ∀ᵐ z ∂μ, u z = F z)
    (hweak : ∀ g : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ g →
      ∫ z, F z * rlap (𝔼 n) g z ∂μ = ∫ z, f z * g z ∂μ) :
    ∀ z, rlap (𝔼 n) u z = f z := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have := isOpenPosMeasure_of_isRiemannianVolume hμ
  have hcs : ∀ h : M → ℝ, HasCompactSupport h := fun h ↦ HasCompactSupport.of_compactSpace h
  have hΔc : Continuous fun x ↦ rlap (𝔼 n) u x - f x :=
    (continuous_rlap (hu.of_le (by simp))).sub hf.continuous
  have hW0 : ∀ᵐ x ∂μ, x ∈ (univ : Set M) → rlap (𝔼 n) u x - f x = 0 := by
    refine isOpen_univ.ae_eq_zero_of_integral_contMDiff_smul_eq_zero (I := 𝓘(ℝ, 𝔼 n))
      (hΔc.locallyIntegrable.locallyIntegrableOn _) fun g hg hgc hgW ↦ ?_
    have g1 := integral_mul_rlap hμ (hg.of_le (by simp)) (hu.of_le (by simp)) hgc
      fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
    have g2 := integral_mul_rlap hμ (hu.of_le (by simp)) (hg.of_le (by simp)) (hcs _)
      fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
    have g3 : ∫ x, u x * rlap (𝔼 n) g x ∂μ = ∫ x, F x * rlap (𝔼 n) g x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [hx]
    have g4 := hweak g hg
    have g5 : ∫ x, ⟪rgrad (E := 𝔼 n) g x, rgrad (E := 𝔼 n) u x⟫ ∂μ =
        ∫ x, ⟪rgrad (E := 𝔼 n) u x, rgrad (E := 𝔼 n) g x⟫ ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_comm _ _)
    have hi1 : Integrable (fun x ↦ g x * rlap (𝔼 n) u x) μ :=
      (hg.continuous.mul (continuous_rlap (hu.of_le (by simp)))).integrable_of_hasCompactSupport
        (hcs _)
    have hi2 : Integrable (fun x ↦ g x * f x) μ :=
      (hg.continuous.mul hf.continuous).integrable_of_hasCompactSupport (hcs _)
    have e : (fun x ↦ g x • (rlap (𝔼 n) u x - f x)) =
        fun x ↦ g x * rlap (𝔼 n) u x - g x * f x := by
      funext x; rw [smul_eq_mul, mul_sub]
    have e2 : ∫ x, g x * f x ∂μ = ∫ x, f x * g x ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
    rw [e, integral_sub hi1 hi2, g1, g5, ← g2, g3, g4, e2]
    ring
  have hWeq : EqOn (fun x ↦ rlap (𝔼 n) u x - f x) 0 univ :=
    Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' MeasurableSet.univ).2 hW0) isOpen_univ
      hΔc.continuousOn continuousOn_const
  intro z
  have := hWeq (mem_univ z)
  simp only [Pi.zero_apply] at this
  linarith

/-- **Solution of the Poisson equation on a closed connected manifold** (smooth mean-zero data). -/
theorem exists_poisson_closed [ConnectedSpace M] [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f) (hf0 : ∫ x, f x ∂μ = 0) :
    ∃ u : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u ∧ ∀ x, rlap (𝔼 n) u x = f x := by
  obtain ⟨C, hC, hP⟩ := exists_global_poincare (n := n) (M := M) (μ := μ) hn hμ
  obtain ⟨φ, hD⟩ := exists_isClosedPoissonSeq hμ hC hP hf hf0
  choose ũ hũ using fun x₀ ↦ hD.exists_smooth_chart hμ hf hC x₀
  have hR : IsChartRep (univ : Set M) (limFn φ) ũ := fun x₀ ↦ hũ x₀
  have hsm : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (glueFn ũ) :=
    contMDiffOn_univ.mp (contMDiffOn_glueFn hμ hR isOpen_univ)
  have hae : ∀ᵐ z ∂μ, glueFn ũ z = limFn φ z := by
    filter_upwards [ae_glueFn hμ hR isOpen_univ] with z hz using hz (mem_univ z)
  exact ⟨glueFn ũ, hsm, rlap_eq_of_weak_closed hμ hsm hf hae
    fun g hg ↦ by
      have := hD.integral_mul_rlap_eq hμ hC hg
      exact this⟩

/-- **`ClosedPoissonInput` holds** on every closed connected Riemannian manifold with its
Riemannian distance. -/
theorem closedPoissonInput_holds [ConnectedSpace M] [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    (hn : 1 ≤ n) : ClosedPoissonInput (n := n) (M := M) :=
  fun _ hμ _ hf hf0 ↦ exists_poisson_closed hn hμ hf hf0

end RicciGeometry
