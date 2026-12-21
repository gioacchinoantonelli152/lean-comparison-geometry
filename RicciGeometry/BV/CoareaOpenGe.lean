module

public import RicciGeometry.BV.CoareaMeasurable
public import RicciGeometry.BV.CoareaLipschitz
public import RicciGeometry.BV.JoiningCutoff

/-!
# Coarea formula on open sets, "≥" half

`lintegral_perimeterIn_le_tvOpen_of_measurable`: `∫⁻ t, P({f > t}, A) ≤ |Df|(A)` for `A` open and `f` measurable
(connected `M`, Riemannian volume; no completeness).

Proof: if `|Df|(A) < ∞` take admissible `u_k` whose energies converge to `|Df|(A)`
(`exists_isLipApprox_tendsto`) and, along a subsequence, `∫_{K_j} |u_{φ j} - f| < ε_j` with `Σ ε_j < 1` for an
exhaustion `K_j` of `A`. Tonelli (`lintegral_enorm_ite_sub`: `∫ |χ_{a>t} - χ_{b>t}| dt = |a - b|`) gives
`Σ_j ∫_{K_j} |χ_{u_j>t} - χ_{f>t}| < ∞` for a.e. `t`, hence `χ_{u_j>t} → χ_{f>t}` in `L¹_loc(A)` for a.e. `t`
(`ae_perimeterIn_levelSet_le_liminf`) and property (2) bounds `P({f>t}, A)` by the liminf of the perimeters of the
level sets of `u_j`; Fatou's lemma and the Lipschitz coarea inequality `lintegral_perimeter_levelSets_le` conclude.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Topology
open scoped Manifold ContDiff ENNReal NNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- `∫ |χ_{a > t} - χ_{b > t}| dt = |a - b|`. -/
theorem lintegral_enorm_ite_sub (a b : ℝ) :
    ∫⁻ t : ℝ, ‖(if t < a then (1 : ℝ) else 0) - (if t < b then 1 else 0)‖ₑ = ‖a - b‖ₑ := by
  have key : ∀ a b : ℝ, a ≤ b →
      ∫⁻ t : ℝ, ‖(if t < a then (1 : ℝ) else 0) - (if t < b then 1 else 0)‖ₑ = ENNReal.ofReal (b - a) := by
    intro a b hab
    have : (fun t : ℝ ↦ ‖(if t < a then (1 : ℝ) else 0) - (if t < b then 1 else 0)‖ₑ) =
        (Ico a b).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      funext t
      by_cases h1 : t < a
      · have h2 : t < b := lt_of_lt_of_le h1 hab
        simp [h1, h2, not_le.2 h1]
      · by_cases h2 : t < b
        · simp [h1, h2, not_lt.1 h1]
        · simp [h1, h2]
    rw [this, lintegral_indicator_const measurableSet_Ico, Real.volume_Ico, one_mul]
  rcases le_total a b with h | h
  · rw [key a b h, Real.enorm_eq_ofReal_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
  · calc ∫⁻ t : ℝ, ‖(if t < a then (1 : ℝ) else 0) - (if t < b then 1 else 0)‖ₑ
        = ∫⁻ t : ℝ, ‖(if t < b then (1 : ℝ) else 0) - (if t < a then 1 else 0)‖ₑ :=
          lintegral_congr fun t ↦ enorm_sub_rev _ _
      _ = ‖a - b‖ₑ := by
          rw [key b a h, Real.enorm_eq_ofReal_abs, abs_of_nonneg (sub_nonneg.2 h)]

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {μ : Measure M} {A : Set M}

/-- If `w_j → f` quickly in `L¹(K_j)` (`Σ_j ∫_{K_j} |w_j - f| < ∞`, `K_j` an exhaustion of `A`), then for a.e.
`t`, `P({f > t}, A) ≤ liminf_j P({w_j > t}, A)`. -/
theorem ae_perimeterIn_levelSet_le_liminf (hμ : IsRiemannianVolume n M μ) (hA : IsOpen A) {f : M → ℝ}
    (hfm : Measurable f) {w : ℕ → M → ℝ} (hwm : ∀ j, Measurable (w j)) {K : ℕ → Set M}
    (hK : ∀ j, IsCompact (K j) ∧ K j ⊆ A) (hKmono : Monotone K)
    (hKex : ∀ C ⊆ A, IsCompact C → ∃ j, C ⊆ K j)
    (hsum : ∑' j, ∫⁻ x in K j, ‖w j x - f x‖ₑ ∂μ ≠ ⊤) :
    ∀ᵐ t : ℝ, perimeterIn n μ {x | t < f x} A ≤
      liminf (fun j ↦ perimeterIn n μ {x | t < w j x} A) atTop := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  set G : ℕ → ℝ × M → ℝ≥0∞ := fun j p ↦
    ‖(if p.1 < w j p.2 then (1 : ℝ) else 0) - (if p.1 < f p.2 then 1 else 0)‖ₑ with hG
  have hGm : ∀ j, Measurable (G j) := fun j ↦
    (((Measurable.ite (measurableSet_lt measurable_fst ((hwm j).comp measurable_snd))
      measurable_const measurable_const).sub
      (Measurable.ite (measurableSet_lt measurable_fst (hfm.comp measurable_snd))
        measurable_const measurable_const))).enorm
  set b : ℕ → ℝ → ℝ≥0∞ := fun j t ↦ ∫⁻ x in K j, G j (t, x) ∂μ with hb
  have hbm : ∀ j, Measurable (b j) := fun j ↦ (hGm j).lintegral_prod_right'
  have hbint : ∀ j, ∫⁻ t, b j t = ∫⁻ x in K j, ‖w j x - f x‖ₑ ∂μ := fun j ↦ by
    simp only [hb]
    rw [lintegral_lintegral_swap (hGm j).aemeasurable]
    exact lintegral_congr fun x ↦ lintegral_enorm_ite_sub (w j x) (f x)
  have hae : ∀ᵐ t : ℝ, ∑' j, b j t < ⊤ := by
    have h1 : ∫⁻ t, ∑' j, b j t = ∑' j, ∫⁻ x in K j, ‖w j x - f x‖ₑ ∂μ := by
      rw [lintegral_tsum fun j ↦ (hbm j).aemeasurable]
      exact tsum_congr hbint
    exact ae_lt_top (Measurable.ennreal_tsum hbm) (h1 ▸ hsum)
  filter_upwards [hae] with t ht
  have hlim : Tendsto (fun j ↦ b j t) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top ht.ne
  have hli : ∀ j, LocallyIntegrable ({x | t < w j x}.indicator (1 : M → ℝ)) μ := fun j ↦
    (locallyIntegrable_const (1 : ℝ)).indicator (measurableSet_lt measurable_const (hwm j))
  refine tvOpen_le_liminf hA hli fun C hCA hC ↦ ?_
  obtain ⟨j0, hj0⟩ := hKex C hCA hC
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_ge_atTop j0] with j hj
  refine (lintegral_mono_set (hj0.trans (hKmono hj))).trans (le_of_eq ?_)
  refine lintegral_congr fun x ↦ ?_
  simp [hG, Set.indicator_apply]

/-- **Coarea formula on open sets, "≥" half**, for measurable `f`. -/
theorem lintegral_perimeterIn_le_tvOpen_of_measurable (hμ : IsRiemannianVolume n M μ) (hA : IsOpen A)
    {f : M → ℝ} (hfm : Measurable f) :
    ∫⁻ t : ℝ, perimeterIn n μ {x | t < f x} A ≤ tvOpen n μ f A := by
  classical
  by_cases hT : tvOpen n μ f A = ⊤
  · rw [hT]; exact le_top
  have hfin : tvOpen n μ f A < ⊤ := lt_top_iff_ne_top.2 hT
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  obtain ⟨u, hu, hTend⟩ := exists_isLipApprox_tendsto hA hfin
  obtain ⟨K, hK, hKmono, hKex⟩ := exists_compact_exhaustion hA
  obtain ⟨ε, hεpos, hεsum⟩ := ENNReal.exists_pos_sum_of_countable (one_ne_zero (α := ℝ≥0∞)) ℕ
  have step : ∀ j : ℕ, ∃ k : ℕ, j ≤ k ∧ ∫⁻ x in K j, ‖u k x - f x‖ₑ ∂μ < ε j := fun j ↦ by
    have h1 := (hu.2 (K j) (hK j).2 (hK j).1).eventually (gt_mem_nhds (ENNReal.coe_pos.2 (hεpos j)))
    exact ((h1.and (eventually_ge_atTop j)).exists).imp fun k hk ↦ ⟨hk.2, hk.1⟩
  choose φ hφj hφ using step
  have hφtend : Tendsto φ atTop atTop := tendsto_atTop_mono hφj tendsto_id
  set w : ℕ → M → ℝ := fun j ↦ A.piecewise (u (φ j)) 0 with hw
  have hwm : ∀ j, Measurable (w j) := fun j ↦
    ContinuousOn.measurable_piecewise (hu.1 (φ j)).continuousOn continuousOn_const hA.measurableSet
  have hwv : ∀ j, EqOn (w j) (u (φ j)) A := fun j x hx ↦ Set.piecewise_eq_of_mem _ _ _ hx
  have hsumw : ∑' j, ∫⁻ x in K j, ‖w j x - f x‖ₑ ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ne_top_of_lt hεsum) (tsum_le_tsum fun j ↦ ?_)
    refine le_trans (le_of_eq ?_) (hφ j).le
    exact setLIntegral_congr_fun (hK j).1.measurableSet fun x hx ↦ by rw [hwv j ((hK j).2 hx)]
  have hae := ae_perimeterIn_levelSet_le_liminf hμ hA hfm hwm hK hKmono hKex hsumw
  have hPeq : ∀ j (t : ℝ), perimeterIn n μ {x | t < w j x} A =
      perimeterIn n μ {x | t < u (φ j) x} A := fun j t ↦
    tvOpen_congr_of_eqOn n fun x hx ↦ by simp [Set.indicator_apply, hwv j hx]
  calc ∫⁻ t : ℝ, perimeterIn n μ {x | t < f x} A
      ≤ ∫⁻ t : ℝ, liminf (fun j ↦ perimeterIn n μ {x | t < u (φ j) x} A) atTop :=
        lintegral_mono_ae (by filter_upwards [hae] with t ht; simpa [hPeq] using ht)
    _ ≤ liminf (fun j ↦ ∫⁻ t : ℝ, perimeterIn n μ {x | t < u (φ j) x} A) atTop :=
        lintegral_liminf_le' fun j ↦ by
          have : (fun t : ℝ ↦ perimeterIn n μ {x | t < u (φ j) x} A) =
              fun t : ℝ ↦ perimeterIn n μ {x | t < w j x} A := funext fun t ↦ (hPeq j t).symm
          rw [this]
          exact (measurable_perimeterIn_levelSets_of_measurable hμ hA (hwm j)).aemeasurable
    _ ≤ liminf (fun j ↦ ∫⁻ x in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u (φ j)) x‖ ∂μ) atTop :=
        liminf_le_liminf (Eventually.of_forall fun j ↦
          lintegral_perimeter_levelSets_le hμ hA (hu.1 (φ j)))
    _ = tvOpen n μ f A := (hTend.comp hφtend).liminf_eq

end RicciGeometry
