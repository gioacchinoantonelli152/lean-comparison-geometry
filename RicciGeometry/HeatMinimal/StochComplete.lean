module

public import RicciGeometry.HeatMinimal.StochCompleteAux
public import RicciGeometry.HeatMinimal.StochBarrier
public import RicciGeometry.HeatMinimal.LimitFields
public import RicciGeometry.HeatMinimal.DirichletKernelSmooth
public import RicciGeometry.HeatMinimal.MarkovKernel

/-!
# Stochastic completeness of the minimal heat kernel

Yau's barrier argument.

* `hmSGRep_one_eq_integral`: `m_k(y,t) := (P^k_t 1)~(y) = ∫ p_k(x,y,t) dμ(x)` on `Ω_k`;
* `hmSGRep_one_initial`: on a compact `K ⊆ Ω_k`, `1 - m_k(·,τ) ≤ δ` for some small `τ`
  (`m_k ≥ (P_τ χ)~ → χ = 1` uniformly on `K`, for a cutoff `χ ≤ 1`);
* `minHeatKer_mass_eq_one`: with the distance barrier `ψ` of `hmDistBarrier` and `hm_yau_bound`,
  `1 - ∫ H(x,y,t) dx ≤ 1 - m_k(y,t) ≤ (ψ y + C₀ t)/R + δ(1+t)` for all `δ > 0` and all large `R`
  (with `{ψ ≤ R} ⊆ Ω_k`), hence `∫ H(x,y,t) dx ≥ 1`; with `minHeatKer_mass_le` it equals `1`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Manifold Bundle Filter Metric Function
open scoped ENNReal NNReal Manifold ContDiff RealInnerProductSpace Topology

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
  [ConnectedSpace M] [SigmaCompactSpace M]

/-- `(P_t 1)~(y) = ∫ p_U(x, y, t) dμ(x)` for `y ∈ U`, `t > 0`. -/
theorem hmSGRep_one_eq_integral {hμ : IsRiemannianVolume n M μ} {U : Set M} {hU : IsOpen U}
    (hUc : IsCompact (closure U)) (E : HmEig hμ hU) {c : HmL2 μ U}
    (hcae : c =ᵐ[μ.restrict U] fun _ ↦ (1 : ℝ)) {y : M} (hy : y ∈ U) {t : ℝ} (ht : 0 < t) :
    hmSGRep E t c y = ∫ x, hmHeatKer hμ U x y t ∂μ := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun _ hx ↦
    hmHeatKer_eq_zero hμ fun h ↦ hx h.1]
  rw [← hmKer_inner E ht hy, L2.inner_def, hmHeatKer_eq hUc E]
  refine integral_congr_ae ?_
  filter_upwards [hcae, hmHeatKerE_ae E ht y] with a h1 h2
  rw [Real.inner_apply, h1, ← h2, mul_one]

/-- **Initial values of `(P_t 1)~`**: on a compact `K ⊆ U`, `1 - (P_τ 1)~ ≤ δ` for some
`τ ∈ (0, T]`. -/
theorem hmSGRep_one_initial {hμ : IsRiemannianVolume n M μ} {U : Set M} {hU : IsOpen U}
    (E : HmEig hμ hU) {c : HmL2 μ U} (hcae : c =ᵐ[μ.restrict U] fun _ ↦ (1 : ℝ))
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U) {δ T : ℝ} (hδ : 0 < δ) (hT : 0 < T) :
    ∃ τ, 0 < τ ∧ τ ≤ T ∧ ∀ x ∈ K, 1 - hmSGRep E τ c x ≤ δ := by
  obtain ⟨χ, hχs, hχc, hχU, hχ01, V, -, hKV, hχ1⟩ := exists_cutoff_manifold (E := 𝔼 n) hK hU hKU
  set φ : HmTest hμ U := (⟨χ, ⟨hχs, hχc, hχU⟩⟩ : mTestSubmodule (𝔼 n) U) with hφ
  have hφχ : (φ : M → ℝ) = χ := rfl
  have hunif : TendstoUniformlyOn (fun t x ↦ hmSGRep E t (hmToL2 hμ U φ) x) (φ : M → ℝ)
      (𝓝[>] 0) K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
      ((hmSGRep_initial E φ).mono hKU)
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  obtain ⟨τ, h1, h2⟩ := ((hunif δ hδ).and (Ioc_mem_nhdsGT hT)).exists
  refine ⟨τ, h2.1, h2.2, fun x hx ↦ ?_⟩
  have hxU := hKU hx
  have hd := h1 x hx
  rw [hφχ, hχ1 x (hKV hx), Real.dist_eq] at hd
  have hge : hmSGRep E τ (hmToL2 hμ U φ) x ≤ hmSGRep E τ c x := by
    rw [← hmKer_inner E h2.1 hxU, ← hmKer_inner E h2.1 hxU, ← sub_nonneg, ← inner_sub_right,
      hmKer_inner E h2.1 hxU]
    refine hmSGRep_nonneg E h2.1 _ ?_ hxU
    filter_upwards [Lp.coeFn_sub c (hmToL2 hμ U φ), hcae, hmToL2_ae φ] with a e1 e2 e3
    rw [e1, Pi.sub_apply, e2, e3, hφχ]
    exact sub_nonneg.2 (hχ01 a).2
  linarith [(abs_sub_lt_iff.1 hd).1]

variable {Ω : ℕ → Set M}

/-- **Stochastic completeness** (Yau): on a complete connected Riemannian manifold with
Ricci curvature bounded below, the minimal heat kernel has mass one. -/
theorem minHeatKer_mass_eq_one [CompleteSpace M] [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] {κ : ℝ}
    (hμ : IsRiemannianVolume n M μ) (hRic : RicciGE n M κ) (hΩ : IsHmExhaustion Ω) :
    ∀ y t, 0 < t → ∫ x, minHeatKer hμ Ω x y t ∂μ = 1 := by
  intro y t ht
  refine le_antisymm (minHeatKer_mass_le hμ hΩ y t ht) ?_
  obtain ⟨ψ, hψc, hψ0, hψK, C₁, hbar⟩ := hmDistBarrier (n := n) y hRic
  set C₀ := max C₁ 0 with hC₀
  have hC₀0 : 0 ≤ C₀ := le_max_right _ _
  have hbar' : ∀ x η, 0 < η → ∃ β : M → ℝ, ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 β x ∧
      (∀ᶠ z in 𝓝 x, ψ z ≤ β z) ∧ β x = ψ x ∧ rlap (𝔼 n) β x ≤ C₀ + η := fun x η hη ↦ by
    obtain ⟨β, h1, h2, h3, h4⟩ := hbar x η hη
    exact ⟨β, h1, h2, h3, h4.trans (by linarith [le_max_left C₁ 0])⟩
  set I := ∫ x, minHeatKer hμ Ω x y t ∂μ with hI
  have key : ∀ R δ, ψ y < R → 0 < δ → 1 - I ≤ (ψ y + C₀ * t) / R + δ * (1 + t) := by
    intro R δ hR hδ
    have hR0 : 0 < R := lt_of_le_of_lt (hψ0 y) hR
    obtain ⟨k, hk⟩ := hΩ.2 _ (hψK R)
    obtain ⟨hUo, -, hUc, -⟩ := hΩ.1 k
    have := hm_isFiniteMeasure_restrict hμ hUc
    set E := hmEigOf hμ hUo hUc
    set c : HmL2 μ (Ω k) := (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ)) with hc
    have hcae : c =ᵐ[μ.restrict (Ω k)] fun _ ↦ (1 : ℝ) := MemLp.coeFn_toLp _
    have hc0 : 0 ≤ᵐ[μ.restrict (Ω k)] ⇑c := hcae.mono fun a ha ↦ by rw [ha]; exact zero_le_one
    obtain ⟨τ, hτ, hτt, hinit⟩ := hmSGRep_one_initial E hcae (hψK R) hk hδ ht
    have hb := hm_yau_bound (m := fun x s ↦ hmSGRep E s c x) (W := Ω k) (T := t) hUo hψc hψ0
      (hψK R) hk hR0 hδ hτ hC₀0 (hmSGRep_smooth E c)
      (fun x hx s hs ↦ hmSGRep_heat E hs c hx) (fun x hx s hs ↦ hmSGRep_nonneg E hs c hc0 hx)
      hbar' (fun x hx ↦ hinit x hx) y hR.le t ⟨hτt, le_rfl⟩
    have hyU : y ∈ Ω k := hk (show ψ y ≤ R from hR.le)
    have hmI : hmSGRep E t c y ≤ I := by
      rw [hmSGRep_one_eq_integral hUc E hcae hyU ht]
      exact integral_mono (hmHeatKer_integrable hμ hUo hUc y ht)
        (minHeatKer_integrable hμ hΩ y t ht) fun z ↦ hmHeatKer_le_minHeatKer hμ hΩ k z y t
    linarith
  by_contra hlt
  push Not at hlt
  set ε := 1 - I with hε
  have hε0 : 0 < ε := by linarith
  set A := ψ y + C₀ * t with hA
  have hA0 : 0 ≤ A := add_nonneg (hψ0 y) (mul_nonneg hC₀0 ht.le)
  set R := max (ψ y + 1) (4 * A / ε) with hRdef
  have hRy : ψ y < R := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  have hR0 : 0 < R := lt_of_le_of_lt (hψ0 y) hRy
  have h1t : 0 < 1 + t := by linarith
  have hδ : 0 < ε / (4 * (1 + t)) := by positivity
  have hk := key R (ε / (4 * (1 + t))) hRy hδ
  have hAR : A / R ≤ ε / 4 := by
    rw [div_le_iff₀ hR0]
    have : 4 * A / ε ≤ R := le_max_right _ _
    rw [div_le_iff₀ hε0] at this
    linarith
  have hδt : ε / (4 * (1 + t)) * (1 + t) = ε / 4 := by field_simp
  rw [hδt] at hk
  linarith

end RicciGeometry
