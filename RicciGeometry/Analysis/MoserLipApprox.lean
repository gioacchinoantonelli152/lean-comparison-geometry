module

public import RicciGeometry.Analysis.MoserWeakAux
public import RicciGeometry.Analysis.WeakSobolevChain
public import RicciGeometry.Analysis.SobolevDensity
public import IntermediateCurvature.Analysis.LipSmoothing2

/-!
# Locally Lipschitz functions belong to the strong class `H^{1,2}_loc`

* `exists_h12_of_locallyLipschitzOn`: if `u` is locally Lipschitz on an open `W`, `K₀ ⊆ W` is compact
  and `Ω ⊆ K₀`, then there is `f : M → ℝ` (a compactly supported Lipschitz function equal to `u` on
  `K₀`) such that `IsH12LocLimit μ Ω u (rgrad f)` (cut off by `exists_cutoff_of_compact`, Lipschitz by
  clamping a McShane extension, smoothed by IC `exists_smooth_approx_lipschitz_of_tsupport`), and
  the gradient `rgrad f` has measurable pairings with smooth sections and measurable norm
  (a.e. limit of the pairings of the smooth approximants).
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
  [ConnectedSpace M]

/-- McShane extension of a real Lipschitz function on a subset of an extended metric space with
finite distances. -/
theorem exists_extend_real_of_edist_ne_top {α : Type*} [EMetricSpace α]
    (h : ∀ x y : α, edist x y ≠ ⊤) {s : Set α} {f : α → ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f s) : ∃ g : α → ℝ, LipschitzWith K g ∧ EqOn f g s := by
  let _ : MetricSpace α := EMetricSpace.toMetricSpace h
  exact hf.extend_real

include n in
/-- A compactly supported Lipschitz function agreeing with `u` on `K₀`, for `u` locally Lipschitz
on an open `W ⊇ K₀`. -/
theorem exists_lipschitz_cutoff_extension {W : Set M} (hW : IsOpen W) {K₀ : Set M}
    (hK₀ : IsCompact K₀) (hK₀W : K₀ ⊆ W) {u : M → ℝ} (hu : LocallyLipschitzOn W u) :
    ∃ (f : M → ℝ) (L : ℝ≥0), LipschitzWith L f ∧ HasCompactSupport f ∧ ∀ x ∈ K₀, f x = u x := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  obtain ⟨ζ, hζ, hζ1, K', hK', hK'W, hζ0⟩ := exists_cutoff_of_compact (n := n) hK₀ hW hK₀W
  have hζc : HasCompactSupport ζ := HasCompactSupport.intro hK' hζ0
  obtain ⟨Lζ, hLζ⟩ := exists_lipschitzWith_of_contMDiff hζ hζc
  obtain ⟨Bζ, hBζ⟩ := hζ.continuous.bounded_above_of_compact_support hζc
  obtain ⟨Lu, hLu⟩ := exists_lipschitzOnWith_of_compact_of_edist_ne_top
    (fun a b ↦ edist_ne_top_of_connected a b) hK' (hu.mono hK'W)
  obtain ⟨Bu, hBu⟩ := hK'.exists_bound_of_continuousOn hLu.continuousOn
  obtain ⟨g, hg, hgu⟩ :=
    exists_extend_real_of_edist_ne_top (fun a b ↦ edist_ne_top_of_connected a b) hLu
  set c : M → ℝ := fun x ↦ max (-|Bu|) (min |Bu| (g x)) with hc
  have hcL : LipschitzWith Lu c := (hg.const_min _).const_max _
  have hcB : ∀ x, |c x| ≤ (|Bu|).toNNReal := fun x ↦ by
    rw [Real.coe_toNNReal _ (abs_nonneg _), abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [abs_nonneg Bu]) (min_le_left _ _)⟩
  have hceq : ∀ x ∈ K', c x = u x := fun x hx ↦ by
    have hb := abs_le.1 (Real.norm_eq_abs _ ▸ hBu x hx)
    have h : u x ≤ |Bu| := hb.2.trans (le_abs_self _)
    have h' : -|Bu| ≤ u x := by linarith [hb.1, le_abs_self Bu]
    have e : g x = u x := (hgu hx).symm
    simp only [hc, e, min_eq_right h, max_eq_right h']
  have hζB : ∀ x, |ζ x| ≤ (|Bζ|).toNNReal := fun x ↦ by
    rw [Real.coe_toNNReal _ (abs_nonneg _)]
    exact (Real.norm_eq_abs _ ▸ hBζ x).trans (le_abs_self _)
  refine ⟨fun x ↦ ζ x * c x, _, lipschitzWith_mul_of_abs_le hLζ hcL hζB hcB, ?_, fun x hx ↦ ?_⟩
  · refine HasCompactSupport.intro hK' fun x hx ↦ ?_
    simp [hζ0 x hx]
  · have hxK' : x ∈ K' := by
      by_contra h
      have := hζ0 x h
      rw [hζ1 x hx] at this
      exact one_ne_zero this
    simp only [hζ1 x hx, one_mul, hceq x hxK']

/-- **Locally Lipschitz functions are in the strong class**: see the module docstring. -/
theorem exists_h12_of_locallyLipschitzOn {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    [CompleteSpace M] {W : Set M} (hW : IsOpen W) {K₀ : Set M} (hK₀ : IsCompact K₀)
    (hK₀W : K₀ ⊆ W) {u : M → ℝ} (hu : LocallyLipschitzOn W u) {Ω : Set M} (hΩK : Ω ⊆ K₀) :
    ∃ f : M → ℝ, IsH12LocLimit μ Ω u (rgrad (E := 𝔼 n) f) ∧
      (∀ X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x, CMDiff ∞ (T% X) →
        AEStronglyMeasurable (fun x ↦ ⟪rgrad (E := 𝔼 n) f x, X x⟫) μ) ∧
      AEMeasurable (fun x ↦ ‖rgrad (E := 𝔼 n) f x‖ₑ) μ := by
  have hfin : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  obtain ⟨f, L, hL, hfc, hfK⟩ := exists_lipschitz_cutoff_extension (n := n) hW hK₀ hK₀W hu
  set δ : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1) with hδ
  have hδ0 : ∀ j, 0 < δ j := fun j ↦ by positivity
  have hδt : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hδe : Tendsto (fun j ↦ ENNReal.ofReal (δ j)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hδt
  choose β hβ using fun j : ℕ ↦ exists_smooth_approx_lipschitz_of_tsupport (n := n) hμ hL hfc
    (V := univ) isOpen_univ (subset_univ _) (hδ0 j)
  have hgrad : ∀ j, ∫⁻ x, ‖rgrad (E := 𝔼 n) (β j) x - rgrad (E := 𝔼 n) f x‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal (δ j) := fun j ↦ by
    obtain ⟨-, -, -, hi, hle⟩ := hβ j
    have : ∫⁻ x, ‖rgrad (E := 𝔼 n) (β j) x - rgrad (E := 𝔼 n) f x‖ₑ ^ 2 ∂μ =
        ENNReal.ofReal (∫ x, ‖rgrad (E := 𝔼 n) (β j) x - rgrad (E := 𝔼 n) f x‖ ^ 2 ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x ↦ by positivity)]
      exact lintegral_congr fun x ↦ (ofReal_norm_sq _).symm
    rw [this]; exact ENNReal.ofReal_le_ofReal hle
  have hdm : ∀ j, AEMeasurable (fun x ↦ ‖rgrad (E := 𝔼 n) (β j) x - rgrad (E := 𝔼 n) f x‖) μ :=
    fun j ↦ by
      have h := Real.continuous_sqrt.comp_aestronglyMeasurable
        (aestronglyMeasurable_norm_rgrad_sub_sq (n := n) (μ := μ) (β j) f)
      refine h.aemeasurable.congr (Eventually.of_forall fun x ↦ ?_)
      simp [Real.sqrt_sq (norm_nonneg _)]
  refine ⟨f, ⟨β, fun j ↦ (hβ j).1.1, fun K hK hKΩ ↦ ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · have hKm : μ K ≠ ⊤ := hK.measure_lt_top.ne
    have hup : ∀ j, ∫⁻ x in K, ‖β j x - u x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (δ j) ^ 2 * μ K := fun j ↦ by
      calc ∫⁻ x in K, ‖β j x - u x‖ₑ ^ 2 ∂μ ≤ ∫⁻ x in K, ENNReal.ofReal (δ j) ^ 2 ∂μ := by
            refine setLIntegral_mono' hK.isClosed.measurableSet fun x hx ↦ ?_
            have e : u x = f x := (hfK x (hΩK (hKΩ hx))).symm
            rw [e, ← ofReal_norm, Real.norm_eq_abs]
            exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal ((hβ j).2.1 x)) 2
        _ = _ := by rw [setLIntegral_const]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ bot_le) hup
    have := ENNReal.Tendsto.mul_const ((ENNReal.continuous_pow 2).tendsto 0 |>.comp hδe)
      (Or.inr hKm)
    simpa using this
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδe (fun _ ↦ bot_le)
      fun j ↦ (lintegral_mono_set (subset_univ K)).trans ?_
    simpa using hgrad j
  · intro X hX
    have hd0 : Tendsto (fun j ↦ ∫⁻ x in (univ : Set M), ‖(fun x ↦ ‖rgrad (E := 𝔼 n) (β j) x -
        rgrad (E := 𝔼 n) f x‖) x - (fun _ ↦ (0 : ℝ)) x‖ₑ ^ 2 ∂μ) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδe (fun _ ↦ bot_le)
        fun j ↦ ?_
      simp only [Measure.restrict_univ, sub_zero, enorm_norm]
      exact hgrad j
    obtain ⟨ms, hms, hae⟩ := exists_ae_tendsto_of_lintegral_sq (K := univ) (μ := μ)
      (fun j ↦ by rw [Measure.restrict_univ]; exact hdm j) (g := fun _ ↦ 0)
      (by rw [Measure.restrict_univ]; exact aemeasurable_const) hd0
    rw [Measure.restrict_univ] at hae
    have hX1 : CMDiff 1 (T% X) := hX.of_le (by simp)
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun k x ↦ ⟪rgrad (E := 𝔼 n) (β (ms k)) x, X x⟫) (fun k ↦ ?_) ?_
    · exact (continuous_inner_sections ((cmdiff_infty_rgrad (hβ (ms k)).1.1).of_le (by simp))
        hX1).aestronglyMeasurable
    · filter_upwards [hae] with x hx
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun k ↦ dist_nonneg) (fun k ↦ ?_)
        (by simpa using hx.mul_const ‖X x‖))
      rw [Real.dist_eq, ← inner_sub_left]
      simpa using abs_real_inner_le_norm (rgrad (E := 𝔼 n) (β (ms k)) x - rgrad (E := 𝔼 n) f x)
        (X x)
  · have h := Real.continuous_sqrt.comp_aestronglyMeasurable
      (aestronglyMeasurable_norm_rgrad_sq (n := n) (ν := μ) f)
    refine h.enorm.congr (Eventually.of_forall fun x ↦ ?_)
    simp [Real.sqrt_sq (norm_nonneg _)]

end RicciGeometry
