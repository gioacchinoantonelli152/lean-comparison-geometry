module

public import RicciGeometry.Analysis.SobolevPoincareBallSmooth
public import RicciGeometry.BV.Subadditive

/-!
# Theorem 14.5 for globally Lipschitz functions

Interface form (not printed): for `u` globally Lipschitz,
`|u − u_B|^{n/(n−1)}` is integrable on `B_R(p)` and
`(⨍_{B_R(p)} |u − u_B|^{n/(n−1)})^{(n−1)/n} ≤ C(n, kR²) R ⨍_{B_R(p)} |∇u|`
(`rgrad` is the Rademacher a.e. gradient; its junk value is used only on a null set).
No integrability hypothesis is needed: `u` is continuous and `|∇u| ≤ K`.

Proof: `exists_smooth_approx_lipschitz` on the compact `B̄_R(p)` with precision
`δ_j = 1/(j+1)`, `sobolev_poincare` for each smooth approximant, then `j → ∞`: the averages and the
left side converge by dominated convergence (uniform convergence), the gradient averages by the
elementary bound `h ≤ (√δ + h²/√δ)/2` applied to `h = |∇β − ∇u|`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace RicciGeometry

/-- From an `L²` bound to an `L¹` bound on a set of finite measure (`h ≤ (√δ + h²/√δ)/2`). -/
theorem integral_le_sqrt_of_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}
    (hS : μ S ≠ ⊤) {h : X → ℝ} (h0 : ∀ x, 0 ≤ h x) (hm : AEStronglyMeasurable h (μ.restrict S))
    (hi : IntegrableOn (fun x ↦ h x ^ 2) S μ) {δ : ℝ} (hδ : 0 < δ)
    (hle : ∫ x in S, h x ^ 2 ∂μ ≤ δ) :
    IntegrableOn h S μ ∧ ∫ x in S, h x ∂μ ≤ √δ * (μ.real S + 1) / 2 := by
  have hs : 0 < √δ := Real.sqrt_pos.2 hδ
  have hs2 : √δ * √δ = δ := Real.mul_self_sqrt hδ.le
  set g : X → ℝ := fun x ↦ √δ / 2 + (1 / (2 * √δ)) * h x ^ 2 with hg
  have hgi : IntegrableOn g S μ :=
    (integrableOn_const hS).add (hi.const_mul _)
  have hpt : ∀ x, h x ≤ g x := fun x ↦ by
    have key : √δ / 2 + (1 / (2 * √δ)) * h x ^ 2 - h x = (h x - √δ) ^ 2 / (2 * √δ) := by
      field_simp; ring
    have : 0 ≤ (h x - √δ) ^ 2 / (2 * √δ) := by positivity
    simp only [hg]; linarith
  have hhi : IntegrableOn h S μ :=
    hgi.mono' hm (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact hpt x)
  refine ⟨hhi, ?_⟩
  calc ∫ x in S, h x ∂μ ≤ ∫ x in S, g x ∂μ := integral_mono hhi hgi hpt
    _ = √δ / 2 * μ.real S + 1 / (2 * √δ) * ∫ x in S, h x ^ 2 ∂μ := by
        simp only [hg]
        rw [integral_add (integrableOn_const hS) (hi.const_mul _), integral_const_mul]
        simp [mul_comm]
    _ ≤ √δ / 2 * μ.real S + 1 / (2 * √δ) * δ := by gcongr
    _ = √δ * (μ.real S + 1) / 2 := by
        field_simp
        nlinarith [hs2]

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- `|∇f|` is integrable on sets of finite measure for a Lipschitz `f` (`|∇f| ≤ K`). -/
theorem integrableOn_norm_rgrad_of_lipschitzWith [CompleteSpace M] [ConnectedSpace M]
    {μ : Measure M} {s : Set M} (hs : μ s ≠ ⊤) {K : ℝ≥0} {f : M → ℝ} (hf : LipschitzWith K f) :
    IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) f x‖) s μ := by
  have hm : AEStronglyMeasurable (fun x ↦ ‖rgrad (E := 𝔼 n) f x‖) μ := by
    have := Real.continuous_sqrt.comp_aestronglyMeasurable
      (aestronglyMeasurable_norm_rgrad_sq (n := n) f (ν := μ))
    refine this.congr (Eventually.of_forall fun x ↦ ?_)
    simp [Real.sqrt_sq (norm_nonneg _)]
  exact Measure.integrableOn_of_bounded (M := (K : ℝ)) hs hm (Eventually.of_forall fun y ↦ by
    rw [norm_norm]; exact norm_rgrad_le_of_lipschitzWith hf y)

/-- **Theorem 14.5 for globally Lipschitz `u`** (supporting, not printed). -/
theorem sobolev_poincare_of_lipschitzWith [CompleteSpace M] [ConnectedSpace M] (hn : 2 ≤ n)
    {k : ℝ} (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) {R : ℝ} (hR : 0 < R) {K : ℝ≥0} {u : M → ℝ}
    (hu : LipschitzWith K u) :
    IntegrableOn (fun x ↦ |u x - ⨍ y in eball p (ENNReal.ofReal R), u y ∂μ| ^
        ((n : ℝ) / ((n : ℝ) - 1))) (eball p (ENNReal.ofReal R)) μ ∧
      (⨍ x in eball p (ENNReal.ofReal R),
          |u x - ⨍ y in eball p (ENNReal.ofReal R), u y ∂μ| ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ)
          ^ (((n : ℝ) - 1) / n) ≤
        sobPoincConst n (k * R ^ 2) * R *
          ⨍ x in eball p (ENNReal.ofReal R), ‖rgrad (E := 𝔼 n) u x‖ ∂μ := by
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set q : ℝ := (n : ℝ) / ((n : ℝ) - 1) with hqd
  have hq : 1 ≤ q := one_le_hedbergExp hn
  have hq0 : 0 ≤ q := by linarith
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp0 : 0 ≤ ((n : ℝ) - 1) / n := div_nonneg (by linarith) (by linarith)
  set B := eball p (ENNReal.ofReal R) with hB
  set Sc := closedEBall p (ENNReal.ofReal R) with hSc
  have hScc : IsCompact Sc := isCompact_closedEBall_of_complete n p ENNReal.ofReal_ne_top
  have hfinS : μ Sc ≠ ⊤ := hScc.measure_lt_top.ne
  have hBS : B ⊆ Sc := eball_subset_closedEBall
  have hfinB : μ B ≠ ⊤ := ((measure_mono hBS).trans_lt hScc.measure_lt_top).ne
  have hVpos : 0 < μ.real B := ENNReal.toReal_pos (measure_eball_pos hμ p hR).ne' hfinB
  have huc : Continuous u := hu.continuous
  -- the approximants
  choose β hβ hβc hβu hβi hβL using fun j : ℕ ↦
    exists_smooth_approx_lipschitz hμ hu hScc (δ := 1 / ((j : ℝ) + 1)) (by positivity)
  set δ : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1) with hδd
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hδ1 : ∀ j, δ j ≤ 1 := fun j ↦ by
    simp only [hδd]
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hpt : ∀ x ∈ Sc, Tendsto (fun j ↦ β j x) atTop (𝓝 (u x)) := fun x hx ↦
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun j ↦ by rw [Real.norm_eq_abs]; exact hβu j x hx) hδ)
  obtain ⟨Mb, hMb⟩ := hScc.exists_bound_of_continuousOn huc.continuousOn
  have hbd : ∀ j, ∀ x ∈ Sc, |β j x| ≤ Mb + 1 := fun j x hx ↦ by
    have h1 := hβu j x hx
    have h2 : |u x| ≤ Mb := by simpa using hMb x hx
    have := abs_sub_abs_le_abs_sub (β j x) (u x)
    linarith [hδ1 j]
  -- averages of the approximants
  have hmeasB : MeasurableSet B := isOpen_eball.measurableSet
  have hint_m : Tendsto (fun j ↦ ∫ x in B, β j x ∂μ) atTop (𝓝 (∫ x in B, u x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ Mb + 1)
      (fun j ↦ (hβ j).continuous.aestronglyMeasurable) (integrableOn_const hfinB)
      (fun j ↦ ae_restrict_of_forall_mem hmeasB fun x hx ↦ by
        rw [Real.norm_eq_abs]; exact hbd j x (hBS hx))
      (ae_restrict_of_forall_mem hmeasB fun x hx ↦ hpt x (hBS hx))
  have hm : Tendsto (fun j ↦ ⨍ x in B, β j x ∂μ) atTop (𝓝 (⨍ x in B, u x ∂μ)) := by
    simp only [setAverage_eq, smul_eq_mul]
    exact tendsto_const_nhds.mul hint_m
  -- the left side
  have hm1 : ∀ᶠ j in atTop, |(⨍ x in B, β j x ∂μ) - ⨍ x in B, u x ∂μ| < 1 := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 hm)
    filter_upwards [this.eventually (gt_mem_nhds zero_lt_one)] with j hj
    simpa using hj
  set m' := ⨍ x in B, u x ∂μ with hm'
  have hint_a : Tendsto (fun j ↦ ∫ x in B, |β j x - ⨍ y in B, β j y ∂μ| ^ q ∂μ) atTop
      (𝓝 (∫ x in B, |u x - m'| ^ q ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (Mb + 1 + (|m'| + 1)) ^ q) (Eventually.of_forall fun j ↦ ?_) ?_
      (integrableOn_const hfinB) ?_
    · exact (((hβ j).continuous.sub continuous_const).abs.rpow_const fun _ ↦
        Or.inr hq0).aestronglyMeasurable
    · filter_upwards [hm1] with j hj
      refine ae_restrict_of_forall_mem hmeasB fun x hx ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ hq0
      have h3 : |⨍ y in B, β j y ∂μ| ≤ |m'| + 1 := by
        have := abs_sub_abs_le_abs_sub (⨍ y in B, β j y ∂μ) m'
        linarith
      exact (abs_sub _ _).trans (add_le_add (hbd j x (hBS hx)) h3)
    · exact ae_restrict_of_forall_mem hmeasB fun x hx ↦
        ((continuous_abs.tendsto _).comp ((hpt x (hBS hx)).sub hm)).rpow_const (Or.inr hq0)
  have ha : Tendsto (fun j ↦ (⨍ x in B, |β j x - ⨍ y in B, β j y ∂μ| ^ q ∂μ) ^
      (((n : ℝ) - 1) / n)) atTop
      (𝓝 ((⨍ x in B, |u x - m'| ^ q ∂μ) ^ (((n : ℝ) - 1) / n))) := by
    refine Tendsto.rpow_const ?_ (Or.inr hp0)
    have e : (fun j ↦ ⨍ x in B, |β j x - ⨍ y in B, β j y ∂μ| ^ q ∂μ) = fun j ↦
        (μ.real B)⁻¹ * ∫ x in B, |β j x - ⨍ y in B, β j y ∂μ| ^ q ∂μ := funext fun j ↦ by
      rw [setAverage_eq (μ := μ) (fun x ↦ |β j x - ⨍ y in B, β j y ∂μ| ^ q) B, smul_eq_mul]
    rw [e, setAverage_eq (μ := μ) (fun x ↦ |u x - m'| ^ q) B, smul_eq_mul]
    exact tendsto_const_nhds.mul hint_a
  -- the gradients
  have hgrad_int : ∀ j, IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) (β j) x‖) B μ := fun j ↦
    ((continuous_norm_rgrad (hβ j)).continuousOn.integrableOn_compact hScc).mono_set hBS
  have hgu_int : IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) u x‖) B μ :=
    integrableOn_norm_rgrad_of_lipschitzWith hfinB hu
  have hgl : ∀ j, ∫ x in B, |‖rgrad (E := 𝔼 n) (β j) x‖ - ‖rgrad (E := 𝔼 n) u x‖| ∂μ ≤
      √(δ j) * (μ.real Sc + 1) / 2 := fun j ↦ by
    have hh := integral_le_sqrt_of_sq hfinS
      (h := fun y ↦ ‖rgrad (E := 𝔼 n) (β j) y - rgrad (E := 𝔼 n) u y‖)
      (fun _ ↦ norm_nonneg _)
      (by
        have := Real.continuous_sqrt.comp_aestronglyMeasurable
          (aestronglyMeasurable_norm_rgrad_sub_sq (n := n) (β j) u (μ := μ.restrict Sc))
        refine this.congr (Eventually.of_forall fun x ↦ ?_)
        simp [Real.sqrt_sq (norm_nonneg _)])
      (hβi j) (by positivity) (hβL j)
    calc ∫ x in B, |‖rgrad (E := 𝔼 n) (β j) x‖ - ‖rgrad (E := 𝔼 n) u x‖| ∂μ
        ≤ ∫ x in B, ‖rgrad (E := 𝔼 n) (β j) x - rgrad (E := 𝔼 n) u x‖ ∂μ :=
          setIntegral_mono_on ((hgrad_int j).sub hgu_int).abs (hh.1.mono_set hBS) hmeasB
            fun x _ ↦ abs_norm_sub_norm_le _ _
      _ ≤ ∫ x in Sc, ‖rgrad (E := 𝔼 n) (β j) x - rgrad (E := 𝔼 n) u x‖ ∂μ :=
          setIntegral_mono_set hh.1 (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Eventually.of_forall fun x hx ↦ hBS hx)
      _ ≤ _ := hh.2
  have hb_int : Tendsto (fun j ↦ ∫ x in B, ‖rgrad (E := 𝔼 n) (β j) x‖ ∂μ) atTop
      (𝓝 (∫ x in B, ‖rgrad (E := 𝔼 n) u x‖ ∂μ)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun j ↦ ?_) (g := fun j ↦ √(δ j) * (μ.real Sc + 1) / 2) ?_)
    · rw [← integral_sub (hgrad_int j) hgu_int]
      exact (norm_integral_le_integral_norm _).trans (by simpa [Real.norm_eq_abs] using hgl j)
    · have := (Real.continuous_sqrt.tendsto 0).comp hδ
      simpa using (this.mul_const (μ.real Sc + 1)).div_const 2
  have hb : Tendsto (fun j ↦ ⨍ x in B, ‖rgrad (E := 𝔼 n) (β j) x‖ ∂μ) atTop
      (𝓝 (⨍ x in B, ‖rgrad (E := 𝔼 n) u x‖ ∂μ)) := by
    simp only [setAverage_eq, smul_eq_mul]
    exact tendsto_const_nhds.mul hb_int
  refine ⟨?_, le_of_tendsto_of_tendsto' ha (hb.const_mul _) fun j ↦
    sobolev_poincare hn hk hRic hμ (hβ j) p hR⟩
  have hc : Continuous fun x ↦ |u x - m'| ^ q :=
    (continuous_abs.comp (huc.sub continuous_const)).rpow_const fun _ ↦ Or.inr hq0
  exact (hc.continuousOn.integrableOn_compact hScc).mono_set hBS

end RicciGeometry
