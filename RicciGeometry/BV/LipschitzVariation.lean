module

public import RicciGeometry.BV.LipschitzVariationAux
public import RicciGeometry.BV.DualityNoComplete
public import RicciGeometry.BV.TVCongr
public import RicciGeometry.BV.Lsc
public import RicciGeometry.BV.Subadditive

/-!
# `|Df|(A) = ∫_A |∇f|` for locally Lipschitz `f` on an open set `A`

`lintegral_norm_rgrad_le_tvOpen` is the inequality `∫_A |∇f| ≤ |Df|(A)`.  Route: for a compact `K ⊆ A`
replace `f` by a global Lipschitz extension `g`, smooth `g` to `β` on a compact neighbourhood and test the
duality formula with `X = -θ ∇β / √(|∇β|² + ε²)`; the pointwise inequality of
`inner_div_sqrt_lower` and the `L²` control of `∇β - ∇g` give `∫_K |∇g| ≤ |Dg|(V) + o(1)`.
`tvOpen_eq_lintegral_norm_rgrad` combines it with the landed `tvOpen_le_of_locallyLipschitzOn`.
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
  {μ : Measure M} {A B : Set M}

/-- Core estimate for a global Lipschitz function: `∫_K |∇g| ≤ |Dg|(V) + ε μ(S) + η (1 + μ(S))`
for compact `K ⊆ int S`, `S ⊆ V` open. -/
theorem lintegral_norm_rgrad_le_tvOpen_add (hμ : IsRiemannianVolume n M μ) {g : M → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) {V : Set M} (hV : IsOpen V) {S K : Set M} (hS : IsCompact S)
    (hSV : S ⊆ V) (hK : IsCompact K) (hKS : K ⊆ interior S) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∫⁻ x in K, ENNReal.ofReal ‖rgrad (E := 𝔼 n) g x‖ ∂μ ≤
      tvOpen n μ g V + ENNReal.ofReal (ε * μ.real S + η * (1 + μ.real S)) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hSm : MeasurableSet S := hS.measurableSet
  have hKm : MeasurableSet K := hK.measurableSet
  have hKSs : K ⊆ S := hKS.trans interior_subset
  have hSfin : μ S ≠ ⊤ := hS.measure_ne_top
  have hKfin : μ K ≠ ⊤ := hK.measure_ne_top
  obtain ⟨θ, hθ1, hθ0, hθI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, 𝔼 n)
    (n := ⊤) hK.isClosed hKS
  have hθs : CMDiff ∞ θ := θ.contMDiff
  have hδ : 0 < η ^ 2 := by positivity
  obtain ⟨β, hβ, -, -, hβi, hβL⟩ := exists_smooth_approx_lipschitz hμ hg hS hδ
  set h : M → ℝ := fun z ↦
    -(θ z / √(⟪rgrad (E := 𝔼 n) β z, rgrad (E := 𝔼 n) β z⟫ + ε ^ 2)) with hh
  have hh1 : CMDiff 1 h := contMDiff_normalising_factor hβ hθs hε
  have hspos : ∀ z, 0 < √(⟪rgrad (E := 𝔼 n) β z, rgrad (E := 𝔼 n) β z⟫ + ε ^ 2) := fun z ↦
    Real.sqrt_pos.2 (by have := real_inner_self_nonneg (x := rgrad (E := 𝔼 n) β z); positivity)
  have hhS : ∀ z ∉ S, h z = 0 := fun z hz ↦ by simp [hh, hθ0 z hz]
  have hX : CMDiff 1 (T% (h • rgrad (E := 𝔼 n) β)) := fun z ↦
    (hh1 z).smul_section ((contMDiff_rgrad_nat hβ 1) z)
  have hXS : ∀ z ∉ S, (h • rgrad (E := 𝔼 n) β) z = 0 := fun z hz ↦ by simp [hhS z hz]
  have hXb : ∀ z, ‖(h • rgrad (E := 𝔼 n) β) z‖ ≤ 1 := fun z ↦ by
    have hs := hspos z
    have hbs : ‖rgrad (E := 𝔼 n) β z‖ ≤ √(⟪rgrad (E := 𝔼 n) β z, rgrad (E := 𝔼 n) β z⟫ + ε ^ 2) :=
      Real.le_sqrt_of_sq_le (by rw [real_inner_self_eq_norm_sq]; nlinarith)
    have h1 := (hθI z).1
    have h2 := (hθI z).2
    have e : (h • rgrad (E := 𝔼 n) β) z = h z • rgrad (E := 𝔼 n) β z := rfl
    rw [e]
    simp only [norm_smul, hh, norm_neg, Real.norm_eq_abs, abs_div, abs_of_nonneg h1, abs_of_pos hs]
    rw [div_mul_eq_mul_div, div_le_one hs]
    nlinarith [norm_nonneg (rgrad (E := 𝔼 n) β z)]
  have hdual := ofReal_integral_mul_rdiv_le_tvOpen' hμ hV hS hSV (f := g)
    hg.continuous.locallyIntegrable hX hXS hXb
  have hibp := integral_mul_rdiv_smul_rgrad_eq hμ hg hβ hh1 hS hhS
  -- integrability of the main integrand
  have hmeas : AEStronglyMeasurable (fun z ↦ h z * ⟪rgrad (E := 𝔼 n) g z, rgrad (E := 𝔼 n) β z⟫) μ :=
    hh1.continuous.aestronglyMeasurable.mul (aestronglyMeasurable_inner_rgrad (n := n) (μ := μ) g β)
  have hFI : Integrable (fun z ↦ -(h z * ⟪rgrad (E := 𝔼 n) g z, rgrad (E := 𝔼 n) β z⟫)) μ := by
    refine ((Measure.integrableOn_of_bounded (M := (L : ℝ)) hSfin hmeas
      (Eventually.of_forall fun z ↦ ?_)).integrable_of_forall_notMem_eq_zero fun z hz ↦ by
        simp [hhS z hz]).neg
    have : h z * ⟪rgrad (E := 𝔼 n) g z, rgrad (E := 𝔼 n) β z⟫ = ⟪rgrad (E := 𝔼 n) g z, (h • rgrad (E := 𝔼 n) β) z⟫ := by
      simp [inner_smul_right]
    rw [this, Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖rgrad (E := 𝔼 n) g z‖ * ‖(h • rgrad (E := 𝔼 n) β) z‖ ≤ L * 1 :=
          mul_le_mul (norm_rgrad_le_of_lipschitzWith' hg z) (hXb z) (norm_nonneg _) L.coe_nonneg
      _ = L := mul_one _
  -- the error term
  have hdm : AEStronglyMeasurable (fun z ↦ ‖rgrad (E := 𝔼 n) g z - rgrad (E := 𝔼 n) β z‖) μ :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable
      (aestronglyMeasurable_norm_rgrad_sub_sq (n := n) (μ := μ) g β)).congr
      (Eventually.of_forall fun _ ↦ Real.sqrt_sq (norm_nonneg _))
  have hsq : IntegrableOn (fun z ↦ ‖rgrad (E := 𝔼 n) g z - rgrad (E := 𝔼 n) β z‖ ^ 2) S μ := by
    refine hβi.congr_fun (fun z _ ↦ ?_) hSm
    simp only [norm_sub_rev]
  have hbd : IntegrableOn (fun z ↦ ‖rgrad (E := 𝔼 n) g z - rgrad (E := 𝔼 n) β z‖ ^ 2 / (2 * η) + η / 2) S μ :=
    (hsq.div_const _).add (integrableOn_const hSfin)
  have hdI : IntegrableOn (fun z ↦ ‖rgrad (E := 𝔼 n) g z - rgrad (E := 𝔼 n) β z‖) S μ := by
    refine hbd.mono' hdm.restrict (ae_restrict_of_forall_mem hSm fun z _ ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact le_sq_div_add hη
  have hdint : ∫ z in S, ‖rgrad (E := 𝔼 n) g z - rgrad (E := 𝔼 n) β z‖ ∂μ ≤ η / 2 * (1 + μ.real S) := by
    refine (setIntegral_mono_on hdI hbd hSm fun z _ ↦ le_sq_div_add hη).trans ?_
    rw [integral_add (hsq.div_const _) (integrableOn_const hSfin), integral_div, setIntegral_const,
      smul_eq_mul]
    have h5 : (∫ z in S, ‖rgrad (E := 𝔼 n) g z - rgrad (E := 𝔼 n) β z‖ ^ 2 ∂μ) / (2 * η) ≤ η / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : ∫ z in S, ‖rgrad (E := 𝔼 n) g z - rgrad (E := 𝔼 n) β z‖ ^ 2 ∂μ ≤ η ^ 2 := by
        refine le_trans (le_of_eq (setIntegral_congr_fun hSm fun z _ ↦ by
          simp only [norm_sub_rev])) hβL
      nlinarith
    nlinarith [measureReal_nonneg (μ := μ) (s := S)]
  have hga : IntegrableOn (fun z ↦ ‖rgrad (E := 𝔼 n) g z‖) K μ :=
    Measure.integrableOn_of_bounded (M := (L : ℝ)) hKfin
      (aestronglyMeasurable_norm_rgrad (n := n) g) (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_rgrad_le_of_lipschitzWith' hg y)
  have hKi : IntegrableOn (fun z ↦ ‖rgrad (E := 𝔼 n) g z‖ - ε) K μ := hga.sub (integrableOn_const hKfin)
  have hd2 : IntegrableOn (fun z ↦ 2 * ‖rgrad (E := 𝔼 n) g z - rgrad (E := 𝔼 n) β z‖) S μ :=
    hdI.const_mul 2
  -- the lower bound function
  set Ψ : M → ℝ := fun z ↦ K.indicator (fun z ↦ ‖rgrad (E := 𝔼 n) g z‖ - ε) z -
    S.indicator (fun z ↦ 2 * ‖rgrad (E := 𝔼 n) g z - rgrad (E := 𝔼 n) β z‖) z with hΨ
  have hΨI : Integrable Ψ μ :=
    (hKi.integrable_indicator hKm).sub (hd2.integrable_indicator hSm)
  have hΨle : ∀ z, Ψ z ≤ -(h z * ⟪rgrad (E := 𝔼 n) g z, rgrad (E := 𝔼 n) β z⟫) := fun z ↦ by
    have hF : -(h z * ⟪rgrad (E := 𝔼 n) g z, rgrad (E := 𝔼 n) β z⟫) =
        θ z * (⟪rgrad (E := 𝔼 n) g z, rgrad (E := 𝔼 n) β z⟫ / √(⟪rgrad (E := 𝔼 n) β z, rgrad (E := 𝔼 n) β z⟫ + ε ^ 2)) := by
      simp only [hh]; ring
    rw [hF]
    obtain ⟨hA1, hA2⟩ := inner_div_sqrt_lower (rgrad (E := 𝔼 n) g z) (rgrad (E := 𝔼 n) β z) hε
    have h1 := (hθI z).1
    have h2 := (hθI z).2
    have hd0 := norm_nonneg (rgrad (E := 𝔼 n) g z - rgrad (E := 𝔼 n) β z)
    by_cases hzK : z ∈ K
    · have hθz : θ z = 1 := (hθ1.filter_mono (nhds_le_nhdsSet hzK)).self_of_nhds
      simp only [hΨ, indicator_of_mem hzK, indicator_of_mem (hKSs hzK), hθz, one_mul]
      linarith
    · by_cases hzS : z ∈ S
      · simp only [hΨ, indicator_of_notMem hzK, indicator_of_mem hzS]
        nlinarith [mul_le_mul_of_nonneg_left hA2 h1]
      · simp [hΨ, indicator_of_notMem hzK, indicator_of_notMem hzS, hθ0 z hzS]
  have hmono := integral_mono hΨI hFI hΨle
  have hΨint : ∫ z, Ψ z ∂μ = ∫ z in K, ‖rgrad (E := 𝔼 n) g z‖ ∂μ - ε * μ.real K -
      2 * ∫ z in S, ‖rgrad (E := 𝔼 n) g z - rgrad (E := 𝔼 n) β z‖ ∂μ := by
    simp only [hΨ]
    rw [integral_sub (hKi.integrable_indicator hKm) (hd2.integrable_indicator hSm),
      integral_indicator hKm, integral_indicator hSm, integral_const_mul,
      integral_sub hga (integrableOn_const hKfin), setIntegral_const, smul_eq_mul]
    ring
  rw [integral_neg, ← hibp] at hmono
  have hKS' : μ.real K ≤ μ.real S := measureReal_mono hKSs hSfin
  have hε0 := mul_le_mul_of_nonneg_left hKS' hε.le
  set J := ∫ z, g z * rdiv (h • rgrad (E := 𝔼 n) β) z ∂μ with hJ
  have hlow : ∫ z in K, ‖rgrad (E := 𝔼 n) g z‖ ∂μ ≤ J + (ε * μ.real S + η * (1 + μ.real S)) := by
    nlinarith
  calc ∫⁻ x in K, ENNReal.ofReal ‖rgrad (E := 𝔼 n) g x‖ ∂μ
      = ENNReal.ofReal (∫ z in K, ‖rgrad (E := 𝔼 n) g z‖ ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hga (Eventually.of_forall fun _ ↦ norm_nonneg _)).symm
    _ ≤ ENNReal.ofReal (J + (ε * μ.real S + η * (1 + μ.real S))) := ENNReal.ofReal_le_ofReal hlow
    _ ≤ ENNReal.ofReal J + ENNReal.ofReal (ε * μ.real S + η * (1 + μ.real S)) :=
        ENNReal.ofReal_add_le
    _ ≤ _ := add_le_add_left hdual _

/-- The inequality `∫_K |∇f| ≤ |Df|(A)` for a compact `K ⊆ A`. -/
theorem lintegral_norm_rgrad_le_tvOpen_of_isCompact (hμ : IsRiemannianVolume n M μ)
    (hA : IsOpen A) {f : M → ℝ} (hf : LocallyLipschitzOn A f) {K : Set M} (hK : IsCompact K)
    (hKA : K ⊆ A) :
    ∫⁻ x in K, ENNReal.ofReal ‖rgrad (E := 𝔼 n) f x‖ ∂μ ≤ tvOpen n μ f A := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  obtain ⟨V, hVo, hKV, hVA, hVc⟩ := exists_open_between_and_isCompact_closure hK hA hKA
  obtain ⟨V', hV'o, hKV', hV'V, hV'c⟩ := exists_open_between_and_isCompact_closure hK hVo hKV
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hfin : ∀ x y : M, edist x y ≠ ⊤ := edist_ne_top_of_connected
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_of_compact_of_edist_ne_top hfin hVc (hf.mono hVA)
  obtain ⟨g, hg, hfg⟩ := exists_lipschitzWith_extension hfin hL
  have h1 : tvOpen n μ g V ≤ tvOpen n μ f A :=
    (tvOpen_congr_of_eqOn (n := n) (μ := μ) (fun x hx ↦ (hfg (subset_closure hx)).symm)).trans_le
      (tvOpen_mono_set (subset_closure.trans hVA))
  have h2 : ∫⁻ x in K, ENNReal.ofReal ‖rgrad (E := 𝔼 n) f x‖ ∂μ = ∫⁻ x in K, ENNReal.ofReal ‖rgrad (E := 𝔼 n) g x‖ ∂μ := by
    refine setLIntegral_congr_fun hK.measurableSet fun x hx ↦ ?_
    have : f =ᶠ[𝓝 x] g := by
      filter_upwards [hVo.mem_nhds (hKV hx)] with y hy using hfg (subset_closure hy)
    rw [rgrad_congr this]
  rw [h2]
  have hSfin : μ (closure V') ≠ ⊤ := hV'c.measure_ne_top
  refine ENNReal.le_of_forall_pos_le_add fun r hr _ ↦ ?_
  set C : ℝ := 1 + μ.real (closure V') with hC
  have hμ0 : 0 ≤ μ.real (closure V') := measureReal_nonneg
  have hCpos : 0 < C := by positivity
  have hrC : 0 < (r : ℝ) / (2 * C) := by positivity
  have key := lintegral_norm_rgrad_le_tvOpen_add hμ hg hVo hV'c hV'V hK
    ((interior_maximal subset_closure hV'o) |> (hKV'.trans ·)) hrC hrC
  refine key.trans ((add_le_add_left h1 _).trans (add_le_add_right ?_ _))
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (r : ℝ) / (2 * C) * μ.real (closure V') + (r : ℝ) / (2 * C) * (1 + μ.real (closure V')) =
      (r : ℝ) / (2 * C) * (C + μ.real (closure V')) := by rw [hC]; ring
  rw [this, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [NNReal.coe_nonneg r]

/-- **The inequality "≥".** For `f` locally Lipschitz on an open set `A`: `∫_A |∇f| dμ ≤ |Df|(A)`. -/
theorem lintegral_norm_rgrad_le_tvOpen (hμ : IsRiemannianVolume n M μ) (hA : IsOpen A)
    {f : M → ℝ} (hf : LocallyLipschitzOn A f) :
    ∫⁻ x in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) f x‖ ∂μ ≤ tvOpen n μ f A := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  obtain ⟨Kn, hKc, hmono, hexh⟩ := exists_compact_exhaustion hA
  have hAeq : A = ⋃ j, Kn j := Set.Subset.antisymm (fun x hx ↦ by
      obtain ⟨j, hj⟩ := hexh {x} (singleton_subset_iff.2 hx) isCompact_singleton
      exact mem_iUnion.2 ⟨j, hj rfl⟩) (iUnion_subset fun j ↦ (hKc j).2)
  have e : ∫⁻ x in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) f x‖ ∂μ =
      ⨆ j, ∫⁻ x in Kn j, ENNReal.ofReal ‖rgrad (E := 𝔼 n) f x‖ ∂μ := by
    conv_lhs => rw [hAeq]
    exact setLIntegral_iUnion_of_directed _ hmono.directed_le
  rw [e]
  exact iSup_le fun j ↦ lintegral_norm_rgrad_le_tvOpen_of_isCompact hμ hA hf (hKc j).1 (hKc j).2

/-- **Open sets.** For `f` locally Lipschitz on an open set `A`: `|Df|(A) = ∫_A |∇f| dμ`. -/
theorem tvOpen_eq_lintegral_norm_rgrad (hμ : IsRiemannianVolume n M μ) (hA : IsOpen A)
    {f : M → ℝ} (hf : LocallyLipschitzOn A f) :
    tvOpen n μ f A = ∫⁻ x in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) f x‖ ∂μ :=
  le_antisymm (tvOpen_le_of_locallyLipschitzOn hf) (lintegral_norm_rgrad_le_tvOpen hμ hA hf)

end RicciGeometry
