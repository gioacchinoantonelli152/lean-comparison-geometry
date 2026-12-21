module

public import RicciGeometry.Analysis.MoserWeakCacc
public import RicciGeometry.Analysis.WeakSobolevChain

/-!
# The Step 3 inequality (15) of Theorem 15.14 for the strong class

* `mw_step_pos`: `N → ∞` in `mw_trunc_step` (Fatou), for `v ≥ ε > 0` a.e.;
* `mw_step` (**the `hstep` family**): for `u ≥ 0` a.e. in the strong class `IsH12LocLimit`, a weak
  subsolution `Δu ≥ -λu` on the open set `Ω`, and a ball `B_r(y) ⊆ Ω` with `-1 ≤ k r²`, `λ r² ≤ 1`:
  for `r/2 ≤ ρ < σ < r` and `β ≥ 2`,
  `(|B|⁻¹ ∫⁻_{B_ρ} f^{qβ})^{1/q} ≤ A β (r/(σ-ρ))² |B|⁻¹ ∫⁻_{B_σ} f^β`, `f = ofReal ∘ u`,
  `q = sobExp n`, `A = moserA n` (`ε → 0` by dominated convergence).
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

/-- `N → ∞` in `mw_trunc_step`: for `v ≥ ε > 0` a.e. in the strong class and `S < ∞`,
`(|B|⁻¹ ∫⁻_{B_ρ} v^{2p s})^{1/s} ≤ C_S · 164 (2p) (r/(σ-ρ))² |B|⁻¹ ∫⁻_{B_σ} v^{2p}`. -/
theorem mw_step_pos (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0)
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
    (hS : ∫⁻ x in eball y (ENNReal.ofReal σ), ENNReal.ofReal (v x) ^ (2 * p) ∂μ ≠ ⊤) :
    ((μ (eball y (ENNReal.ofReal r)))⁻¹ *
        ∫⁻ x in eball y (ENNReal.ofReal ρ), ENNReal.ofReal (v x) ^ (2 * p * sobExp n) ∂μ) ^
        (1 / sobExp n) ≤
      ENNReal.ofReal (sobConst n * (164 * (2 * p) * (r / (σ - ρ)) ^ 2)) *
        ((μ (eball y (ENNReal.ofReal r)))⁻¹ *
          ∫⁻ x in eball y (ENNReal.ofReal σ), ENNReal.ofReal (v x) ^ (2 * p) ∂μ) := by
  have hfin : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hs0 : 0 < sobExp n := sobExp_pos n
  set s := sobExp n with hsd
  set VE := μ (eball y (ENNReal.ofReal r)) with hVEd
  have hV0 : VE ≠ 0 := (measure_eball_pos hμ y hr).ne'
  have hVT : VE ≠ ⊤ := (measure_eball_lt_top_of_connected hμ y r)
  set R := ENNReal.ofReal (sobConst n * (164 * (2 * p) * (r / (σ - ρ)) ^ 2)) *
    (VE⁻¹ * ∫⁻ x in eball y (ENNReal.ofReal σ), ENNReal.ofReal (v x) ^ (2 * p) ∂μ) with hR
  set Sρ := eball y (ENNReal.ofReal ρ) with hSρ
  have hSρΩ : Sρ ⊆ Ω := (eball_subset_eball (ENNReal.ofReal_le_ofReal (hρσ.trans hσr).le)).trans
    hBΩ
  have hvρ : AEStronglyMeasurable v (μ.restrict Sρ) :=
    hvm.mono_measure (Measure.restrict_mono hSρΩ le_rfl)
  have hv0ρ : ∀ᵐ x ∂μ.restrict Sρ, ε ≤ v x := ae_restrict_of_ae_restrict_of_subset hSρΩ hv0
  have hout := fun N : ℕ ↦ exists_mw_outer hε hp (N : ℝ)
  choose Φ H g hΦ hH hLΦ' hLH' hH0 hΦe hP using hout
  choose LΦ hLΦ using hLΦ'
  choose LH hLH using hLH'
  have hN : ∀ N : ℕ, ∫⁻ x in Sρ, ENNReal.ofReal ((Φ N (v x) ^ 2) ^ s) ∂μ ≤ VE * R ^ s := by
    intro N
    have := mw_trunc_step hn hk hRic hμ hr hkr hΩ hBΩ hv hvm hVm hVn hlam hlamr hs hε hv0 hρ hρσ
      hσr hp hS (hΦ N) (hH N) (hLΦ N) (hLH N) (hH0 N) (hP N)
    exact (enn_rpow_inv_mul_le_iff hV0 hVT hs0).1 this
  have hconv : ∀ᵐ x ∂μ.restrict Sρ, Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((Φ N (v x) ^ 2) ^ s))
      atTop (𝓝 (ENNReal.ofReal (v x) ^ (2 * p * s))) := by
    filter_upwards [hv0ρ] with x hx
    have hxp : 0 < v x := hε.trans_le hx
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N0, hN0⟩ := exists_nat_ge (v x)
    filter_upwards [eventually_ge_atTop N0] with N hNN
    have hle : v x ≤ (N : ℝ) := hN0.trans (by exact_mod_cast hNN)
    rw [hΦe N (v x) hx hle, rpow_sq_aux hxp.le, ← Real.rpow_mul hxp.le,
      ENNReal.ofReal_rpow_of_nonneg hxp.le (by positivity)]
    congr 2
    ring
  have hmeas : ∀ N : ℕ, AEMeasurable (fun x ↦ ENNReal.ofReal ((Φ N (v x) ^ 2) ^ s))
      (μ.restrict Sρ) := fun N ↦
    ((((hΦ N).continuous.comp_aestronglyMeasurable hvρ).aemeasurable.pow_const 2).pow_const s
      ).ennreal_ofReal
  have hF := lintegral_le_liminf_of_ae_tendsto (ν := μ.restrict Sρ) hmeas hconv
  have hfin' : ∫⁻ x in Sρ, ENNReal.ofReal (v x) ^ (2 * p * s) ∂μ ≤ VE * R ^ s :=
    hF.trans ((liminf_le_limsup).trans (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hN)))
  exact (enn_rpow_inv_mul_le_iff hV0 hVT hs0).2 hfin'

/-- Finiteness of the shifted integral: if `∫⁻_A u^β < ∞`, `μ A < ∞`, `u ≥ 0` a.e. and `c ≥ 0`, then
`∫⁻_A (u + c)^β < ∞` (for `β ≥ 1`). -/
theorem lintegral_shift_ne_top {μ : Measure M} {A : Set M} (hA : μ A ≠ ⊤) {u : M → ℝ}
    (hu0 : ∀ᵐ x ∂μ.restrict A, 0 ≤ u x) {β : ℝ} (hβ : 1 ≤ β)
    (h : ∫⁻ x in A, ENNReal.ofReal (u x) ^ β ∂μ ≠ ⊤) {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ x in A, ENNReal.ofReal (u x + c) ^ β ∂μ ≠ ⊤ := by
  have hpt : ∀ᵐ x ∂μ.restrict A, ENNReal.ofReal (u x + c) ^ β ≤
      2 ^ (β - 1) * (ENNReal.ofReal (u x) ^ β + ENNReal.ofReal c ^ β) := by
    filter_upwards [hu0] with x hx
    rw [ENNReal.ofReal_add hx hc]
    exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hβ
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hpt)
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num)),
    lintegral_add_right _ measurable_const, lintegral_const, Measure.restrict_apply_univ]
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num))
    (ENNReal.add_ne_top.2 ⟨h, ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith)
      ENNReal.ofReal_ne_top) hA⟩)

/-- **The `hstep` family** (Step 3, inequality (15), for the strong class); see the module
docstring.  Exactly the hypothesis of `le_moser_theta_abstract_local` for `S s = B_s(y)`,
`f = ofReal ∘ u`. -/
theorem mw_step (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k))
    {μ : Measure M} (hμ : IsRiemannianVolume n M μ) {Ω : Set M} (hΩ : IsOpen Ω) {u : M → ℝ}
    {V : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} (hu : IsH12LocLimit μ Ω u V)
    (hum : AEStronglyMeasurable u (μ.restrict Ω))
    (hVm : ∀ X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x, IsTestFieldOn Ω X →
      AEStronglyMeasurable (fun x ↦ ⟪V x, X x⟫) (μ.restrict Ω))
    (hVn : AEMeasurable (fun x ↦ ‖V x‖ₑ) (μ.restrict Ω))
    (hu0 : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ u x) {lam : ℝ} (hlam : 0 ≤ lam)
    (hs : IsWeakSubsolution (n := n) μ Ω u lam) {y : M} {r : ℝ} (hr : 0 < r)
    (hkr : -1 ≤ k * r ^ 2) (hlamr : lam * r ^ 2 ≤ 1) (hBΩ : eball y (ENNReal.ofReal r) ⊆ Ω) :
    ∀ ρ σ β : ℝ, r / 2 ≤ ρ → ρ < σ → σ < r → 2 ≤ β →
      ((μ (eball y (ENNReal.ofReal r)))⁻¹ *
          ∫⁻ x in eball y (ENNReal.ofReal ρ), ENNReal.ofReal (u x) ^ (sobExp n * β) ∂μ) ^
          (1 / sobExp n) ≤
        ENNReal.ofReal (moserA n * β * (r / (σ - ρ)) ^ 2) *
          ((μ (eball y (ENNReal.ofReal r)))⁻¹ *
            ∫⁻ x in eball y (ENNReal.ofReal σ), ENNReal.ofReal (u x) ^ β ∂μ) := by
  intro ρ σ β hρ hρσ hσr hβ
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have hfin : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hs0 : 0 < sobExp n := sobExp_pos n
  set VE := μ (eball y (ENNReal.ofReal r)) with hVEd
  have hV0 : VE ≠ 0 := (measure_eball_pos hμ y hr).ne'
  have hVT : VE ≠ ⊤ := (measure_eball_lt_top_of_connected hμ y r)
  have hρ0 : 0 ≤ ρ := by linarith
  have hσρ : 0 < σ - ρ := by linarith
  have hT : 0 < (r / (σ - ρ)) ^ 2 := by positivity
  set T := (r / (σ - ρ)) ^ 2 with hTd
  obtain ⟨p, rfl⟩ : ∃ p, β = 2 * p := ⟨β / 2, by ring⟩
  have hp : 1 ≤ p := by linarith
  have hA1 : 0 < moserA n := lt_of_lt_of_le one_pos (one_le_moserA n)
  by_cases hS : ∫⁻ x in eball y (ENNReal.ofReal σ), ENNReal.ofReal (u x) ^ (2 * p) ∂μ = ⊤
  · rw [hS, ENNReal.mul_top (ENNReal.inv_ne_zero.2 hVT), ENNReal.mul_top
      (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  have hSσΩ : eball y (ENNReal.ofReal σ) ⊆ Ω :=
    (eball_subset_eball (ENNReal.ofReal_le_ofReal hσr.le)).trans hBΩ
  have hSρσ : eball y (ENNReal.ofReal ρ) ⊆ eball y (ENNReal.ofReal σ) :=
    eball_subset_eball (ENNReal.ofReal_le_ofReal hρσ.le)
  have hμσ : μ (eball y (ENNReal.ofReal σ)) ≠ ⊤ :=
    ne_top_of_le_ne_top hVT (measure_mono (eball_subset_eball (ENNReal.ofReal_le_ofReal hσr.le)))
  have hu0σ : ∀ᵐ x ∂μ.restrict (eball y (ENNReal.ofReal σ)), 0 ≤ u x :=
    ae_restrict_of_ae_restrict_of_subset hSσΩ hu0
  have humσ : AEStronglyMeasurable u (μ.restrict (eball y (ENNReal.ofReal σ))) :=
    hum.mono_measure (Measure.restrict_mono hSσΩ le_rfl)
  have hloc : LocallyIntegrableOn u Ω μ := hu.locallyIntegrableOn hΩ hum
  set ε : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1) with hεd
  have hε0 : ∀ j, 0 < ε j := fun j ↦ by positivity
  have hε1 : ∀ j, ε j ≤ 1 := fun j ↦ by
    rw [hεd]; simp only; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- the inequality for each `ε j`
  have hj : ∀ j, ((μ (eball y (ENNReal.ofReal r)))⁻¹ *
      ∫⁻ x in eball y (ENNReal.ofReal ρ), ENNReal.ofReal (u x) ^ (sobExp n * (2 * p)) ∂μ) ^
        (1 / sobExp n) ≤ ENNReal.ofReal (sobConst n * (164 * (2 * p) * T)) *
        ((μ (eball y (ENNReal.ofReal r)))⁻¹ *
          ∫⁻ x in eball y (ENNReal.ofReal σ), ENNReal.ofReal (u x + ε j) ^ (2 * p) ∂μ) := by
    intro j
    have h1 := mw_step_pos hn hk hRic hμ hr hkr hΩ hBΩ (hu.add_const (ε j)) (hum.add_const _)
      (V := V) hVm hVn hlam hlamr (IsWeakSubsolution.add_const hμ hloc hs hlam (hε0 j).le)
      (hε0 j) (by filter_upwards [hu0] with x hx; linarith [hε0 j]) hρ0 hρσ hσr hp
      (lintegral_shift_ne_top hμσ hu0σ (by linarith) hS (hε0 j).le)
    refine le_trans ?_ h1
    refine ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (lintegral_mono fun x ↦ ?_)) (by positivity)
    rw [mul_comm (sobExp n) (2 * p)]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith [hε0 j]))
      (by positivity)
  -- dominated convergence as `ε → 0`
  have hdct : Tendsto (fun j ↦ ∫⁻ x in eball y (ENNReal.ofReal σ),
      ENNReal.ofReal (u x + ε j) ^ (2 * p) ∂μ) atTop
      (𝓝 (∫⁻ x in eball y (ENNReal.ofReal σ), ENNReal.ofReal (u x) ^ (2 * p) ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence'
      (fun x ↦ ENNReal.ofReal (u x + 1) ^ (2 * p)) (fun j ↦ ?_) (fun j ↦ ?_)
      (lintegral_shift_ne_top hμσ hu0σ (by linarith) hS zero_le_one) ?_
    · exact ((humσ.aemeasurable.add_const _).ennreal_ofReal).pow_const _
    · filter_upwards with x
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith [hε1 j])) (by positivity)
    · filter_upwards with x
      have h1 : Tendsto (fun j ↦ ENNReal.ofReal (u x + ε j)) atTop (𝓝 (ENNReal.ofReal (u x))) := by
        have := (ENNReal.continuous_ofReal.tendsto (u x + 0)).comp (tendsto_const_nhds.add hεt)
        simpa [Function.comp_def] using this
      exact (ENNReal.continuous_rpow_const.tendsto _).comp h1
  have hlim : Tendsto (fun j ↦ ENNReal.ofReal (sobConst n * (164 * (2 * p) * T)) *
      ((μ (eball y (ENNReal.ofReal r)))⁻¹ *
        ∫⁻ x in eball y (ENNReal.ofReal σ), ENNReal.ofReal (u x + ε j) ^ (2 * p) ∂μ)) atTop
      (𝓝 (ENNReal.ofReal (sobConst n * (164 * (2 * p) * T)) *
        ((μ (eball y (ENNReal.ofReal r)))⁻¹ *
          ∫⁻ x in eball y (ENNReal.ofReal σ), ENNReal.ofReal (u x) ^ (2 * p) ∂μ))) :=
    ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hdct (Or.inr (ENNReal.inv_ne_top.2 hV0)).symm.symm)
      (Or.inr ENNReal.ofReal_ne_top)
  refine (ge_of_tendsto' hlim hj).trans ?_
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have hC : 164 * sobConst n ≤ moserA n := le_max_left _ _
  have : 0 ≤ 2 * p * T := by positivity
  nlinarith

end RicciGeometry
