module

public import RicciGeometry.HeatMinimal.MarkovAux
public import RicciGeometry.HeatMinimal.MarkovChain
public import RicciGeometry.HeatMinimal.H10Bridge
public import RicciGeometry.HeatMinimal.DirichletKernelSmooth
public import RicciGeometry.HeatMinimal.SemigroupAnalytic

/-!
# The Markov property of the Dirichlet heat semigroup

Beurling-Deny, in the energy form.  For `Θ` smooth with `Θ 0 = 0 = Θ' 0`,
`Θ ≥ 0`, `0 ≤ Θ'' ≤ L` and `u_t = P_t g` (smooth representative `hmSGRep`, an `H¹₀` limit by the
bridge `hmH10_isH10Limit`), the energy `E(t) = ∫_U Θ(u_t)` is differentiable on `(0,∞)` in the `L²`
sense with `E'(t) = ∫_U Θ'(u) Δu = -∫_U Θ''(u) |∇u|² ≤ 0` (pairing `hmPairing` against the `H¹₀`
limit `Θ'∘u`, chain rule `hmIsH10Limit_comp_smooth`), and is continuous at `0⁺`.  Hence
`Θ(g) = 0` a.e. implies `Θ(P_t g) = 0` a.e.; with `Θ = Ψ` and `Θ = Ψ(1 - ·)` this gives

* `hmSG_nonneg`, `hmSG_le_one` (`P_t` is positivity preserving and sub-Markov);
* for the kernel (next part of the file): `hmHeatKer_nonneg`, `hmHeatKer_integrableOn`,
  `hmHeatKer_mass_le`.

All results assume `[ConnectedSpace M]` (as ruled by the author; needed by `hmPairing` and the
chain rule).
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
  {hμ : IsRiemannianVolume n M μ} {U : Set M} {hU : IsOpen U}

section Energy

variable [ConnectedSpace M]

/-- `∇v ∈ L²(U)` for an `H¹₀` limit. -/
theorem hm_integrableOn_rgrad_sq (hμ : IsRiemannianVolume n M μ) {v : M → ℝ}
    (hv : IsH10Limit (n := n) μ U v) :
    IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) v x‖ ^ 2) U μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  obtain ⟨φ, hφ, hi0, hi1, h0, h1⟩ := hv
  have hφ2 : IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) (φ 0) x‖ ^ 2) U μ :=
    (integrable_norm_rgrad_sq_of_isTestFnOn hμ (hφ 0).1 (hφ 0).2.1).integrableOn
  refine Integrable.mono' ((hφ2.const_mul 2).add ((hi1 0).const_mul 2))
    (aestronglyMeasurable_norm_rgrad_sq v) (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have := norm_sq_le_of_sub (rgrad (E := 𝔼 n) v y) (rgrad (E := 𝔼 n) (φ 0) y) one_pos
  rw [norm_sub_rev] at this
  simp only [Pi.add_apply]
  linarith

variable [SigmaCompactSpace M]

/-- `Δ (P_t g)~ = ∂_t P_t g` as an a.e. identity on `U`. -/
theorem hm_rlap_ae (E : HmEig hμ hU) {t : ℝ} (ht : 0 < t) (g : HmL2 μ U) :
    (fun x ↦ rlap (𝔼 n) (hmSGRep E t g) x) =ᵐ[μ.restrict U] ⇑(hmSGd E.b E.hl 1 t g) := by
  have h2 : 0 < t / 2 := by linarith
  obtain ⟨-, hae1⟩ := hmSGRep_spec E h2 (hmSGd E.b E.hl 1 (t / 2) g)
  rw [hmSG_hmSGd E h2.le h2, add_halves] at hae1
  filter_upwards [ae_restrict_mem hU.measurableSet, hae1] with x hx h1
  rw [hmSGRep_rlap E ht g hx, h1]

/-- **Sign of the energy derivative.** -/
theorem hm_energy_deriv_nonpos (E : HmEig hμ hU) {Θ : ℝ → ℝ} {L : ℝ} (hΘ : ContDiff ℝ ∞ Θ)
    (hL : ∀ s, |deriv (deriv Θ) s| ≤ L) (hc : ∀ s, 0 ≤ deriv (deriv Θ) s)
    (h1 : deriv Θ 0 = 0) (g : HmL2 μ U) {t : ℝ} (ht : 0 < t) :
    ⟪(hm_lipschitzWith_deriv hΘ hL).compLp h1 (hmSG E.b E.hl t g), hmSGd E.b E.hl 1 t g⟫ ≤ 0 := by
  have hUm := hU.measurableSet
  obtain ⟨hus, hae⟩ := hmSGRep_spec E ht g
  set u := hmSGRep E t g with hu_def
  have hι : hmIota hμ hU (E.w hU t 0 g) = hmSG E.b E.hl t g := by
    rw [E.iota_w ht 0 g]
    exact congrArg (fun T : HmL2 μ U →L[ℝ] HmL2 μ U ↦ T g) (hmSG_eq_hmSGd E.b E.hl ht).symm
  have hae' : u =ᵐ[μ.restrict U] ⇑(hmIota hμ hU (E.w hU t 0 g)) := by rw [hι]; exact hae
  have hu := (hmH10_isH10Limit hU (E.w hU t 0 g) hus hae').1
  have hd : ContDiff ℝ ∞ (deriv Θ) := (contDiff_infty_iff_deriv.1 hΘ).2
  have hv := hmIsH10Limit_comp_smooth hμ hU hu hus hd h1 hL
  have hgp := hm_integrableOn_rgrad_sq hμ hu
  have hrl := hm_rlap_ae E ht g
  have hΔp : IntegrableOn (fun x ↦ rlap (𝔼 n) u x ^ 2) U μ := by
    have : Integrable (fun x ↦ (hmSGd E.b E.hl 1 t g x) ^ 2) (μ.restrict U) :=
      (Lp.memLp _).integrable_sq
    refine this.congr (hrl.mono fun x hx ↦ ?_)
    have hx' : rlap (𝔼 n) u x = hmSGd E.b E.hl 1 t g x := hx
    show _ = rlap (𝔼 n) u x ^ 2
    rw [hx']
  have hP := hmPairing hμ hU hv hus hgp hΔp
  set v := (hm_lipschitzWith_deriv hΘ hL).compLp h1 (hmSG E.b E.hl t g) with hv_def
  have hvae : v =ᵐ[μ.restrict U] deriv Θ ∘ ⇑(hmSG E.b E.hl t g) := LipschitzWith.coeFn_compLp _ _ _
  have e1 : ⟪v, hmSGd E.b E.hl 1 t g⟫ = ∫ x in U, deriv Θ (u x) * rlap (𝔼 n) u x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hvae, hae, hrl] with x h1 h2 h3
    rw [Real.inner_apply, h1, Function.comp_apply, ← h2, ← h3]
  have e2 : ∫ x in U, ⟪rgrad (E := 𝔼 n) (deriv Θ ∘ u) x, rgrad (E := 𝔼 n) u x⟫ ∂μ =
      ∫ x in U, deriv (deriv Θ) (u x) * ‖rgrad (E := 𝔼 n) u x‖ ^ 2 ∂μ := by
    refine setIntegral_congr_fun hUm fun x hx ↦ ?_
    have hdu : MDiffAt u x := ((hus.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
    have := rgrad_comp (E := 𝔼 n) (hd.differentiable (by simp) (u x)) hdu
    simp only [Function.comp_def] at this ⊢
    rw [this, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have e3 : 0 ≤ ∫ x in U, deriv (deriv Θ) (u x) * ‖rgrad (E := 𝔼 n) u x‖ ^ 2 ∂μ :=
    setIntegral_nonneg hUm fun x _ ↦ mul_nonneg (hc _) (sq_nonneg _)
  have e4 : ∫ x in U, deriv Θ (u x) * rlap (𝔼 n) u x ∂μ =
      -∫ x in U, ⟪rgrad (E := 𝔼 n) (deriv Θ ∘ u) x, rgrad (E := 𝔼 n) u x⟫ ∂μ := by
    rw [hP]
    simp only [neg_neg, Function.comp_apply]
  rw [e1, e4, e2]
  linarith

/-- The curve `t ↦ P_t g` has `L²`-derivative `hmSGd 1 t g` for `t > 0`. -/
theorem hmSG_hasDerivAt_apply (E : HmEig hμ hU) (g : HmL2 μ U) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ hmSG E.b E.hl s g) (hmSGd E.b E.hl 1 t g) t := by
  have hd : HasDerivAt (hmSG E.b E.hl) (hmSGd E.b E.hl 1 t) t :=
    (hmSGd_hasDerivAt E.b E.hl 0 ht).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hmSG_eq_hmSGd E.b E.hl hs)
  have := hd.clm_apply (hasDerivAt_const t g)
  simpa only [map_zero, add_zero] using this

/-- The curve `t ↦ P_t g` is continuous on `[0,∞)`. -/
theorem hmSG_continuousOn_apply (E : HmEig hμ hU) (g : HmL2 μ U) :
    ContinuousOn (fun s ↦ hmSG E.b E.hl s g) (Ici 0) := by
  intro t ht
  rcases (mem_Ici.1 ht).eq_or_lt with h | h
  · subst h
    refine continuousWithinAt_Ioi_iff_Ici.1 ?_
    rw [ContinuousWithinAt, hmSG_zero]
    simpa using hmSG_tendsto_id E.b E.hl g
  · exact (hmSG_hasDerivAt_apply E g h).continuousAt.continuousWithinAt

/-- **Beurling-Deny energy argument.** If `Θ` is smooth, `Θ ≥ 0`, `Θ 0 = 0 = Θ' 0`, `0 ≤ Θ'' ≤ L`,
and `Θ(g) = 0` a.e. on `U`, then `Θ(P_t g) = 0` a.e. on `U` for `t ≥ 0`. -/
theorem hmSG_energy_zero (E : HmEig hμ hU) {Θ : ℝ → ℝ} {L : ℝ} (hΘ : ContDiff ℝ ∞ Θ)
    (hL : ∀ s, |deriv (deriv Θ) s| ≤ L) (hc : ∀ s, 0 ≤ deriv (deriv Θ) s) (hnn : ∀ s, 0 ≤ Θ s)
    (h0 : Θ 0 = 0) (h1 : deriv Θ 0 = 0) (g : HmL2 μ U)
    (hg : ∀ᵐ x ∂μ.restrict U, Θ (g x) = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ x ∂μ.restrict U, Θ (hmSG E.b E.hl t g x) = 0 := by
  set J : ℝ → ℝ := fun s ↦ hmJ (μ.restrict U) Θ (hmSG E.b E.hl s g) with hJ
  have hJ0 : J 0 = 0 := by
    simp only [hJ, hmSG_zero, ContinuousLinearMap.id_apply, hmJ]
    exact integral_eq_zero_of_ae hg
  have hcont : ContinuousOn J (Ici 0) := fun s hs ↦
    ((hm_J_hasFDerivAt hΘ hL h0 h1 _).continuousAt.comp_continuousWithinAt
      (hmSG_continuousOn_apply E g s hs))
  have hder : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt J _ s := fun s hs ↦
    hm_J_hasDerivAt hΘ hL h0 h1 (hmSG_hasDerivAt_apply E g hs)
  have hanti : AntitoneOn J (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont ?_ ?_
    · rw [interior_Ici]
      exact fun s hs ↦ (hder s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro s hs
      rw [(hder s hs).deriv]
      exact hm_energy_deriv_nonpos E hΘ hL hc h1 g hs
  have hle : J t ≤ 0 := hJ0 ▸ hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  have hge : 0 ≤ J t := integral_nonneg fun x ↦ hnn _
  have hint := hm_integrable_comp hΘ hL h0 h1 (hmSG E.b E.hl t g)
  exact (integral_eq_zero_iff_of_nonneg (fun x ↦ hnn _) hint).1 (le_antisymm hle hge)

end Energy

section Markov

/-- **`P_t` is positivity preserving.** -/
theorem hmSG_nonneg [ConnectedSpace M] (E : HmEig hμ hU) (g : HmL2 μ U)
    (hg : 0 ≤ᵐ[μ.restrict U] ⇑g) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ᵐ[μ.restrict U] ⇑(hmSG E.b E.hl t g) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have := hmSG_energy_zero E hmPsi_contDiff hmPsi_abs_dd hmPsi_dd_nonneg hmPsi_nonneg
    (hmPsi_eq_zero le_rfl) hmPsi_deriv_zero g
    (hg.mono fun x hx ↦ hmPsi_eq_zero hx) ht
  exact this.mono fun x hx ↦ hmPsi_eq_zero_iff.1 hx

/-- **`P_t` is sub-Markov**: `g ≤ 1` a.e. implies `P_t g ≤ 1` a.e. -/
theorem hmSG_le_one [ConnectedSpace M] (E : HmEig hμ hU) (g : HmL2 μ U)
    (hg : ⇑g ≤ᵐ[μ.restrict U] 1) {t : ℝ} (ht : 0 ≤ t) :
    ⇑(hmSG E.b E.hl t g) ≤ᵐ[μ.restrict U] 1 := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have := hmSG_energy_zero E hmPsiR_contDiff
    (L := 1) (fun s ↦ by rw [hmPsiR_deriv_deriv]; exact (hmPsi_abs_dd (1 - s)).trans_eq' (by
      simp [hmPsi_deriv_deriv]))
    (fun s ↦ by rw [hmPsiR_deriv_deriv]; exact hmBDChi_nonneg _) (fun s ↦ hmPsi_nonneg _)
    (hmPsiR_eq_zero_iff.2 zero_le_one) hmPsiR_deriv_zero g
    (hg.mono fun x hx ↦ hmPsiR_eq_zero_iff.2 hx) ht
  exact this.mono fun x hx ↦ hmPsiR_eq_zero_iff.1 hx

end Markov

end RicciGeometry
