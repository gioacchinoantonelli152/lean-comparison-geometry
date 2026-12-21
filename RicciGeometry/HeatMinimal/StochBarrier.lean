module

public import RicciGeometry.Analysis.LocalBarrier
public import RicciGeometry.Heat.LiYau

/-!
# The distance barrier `ψ = φ ∘ d(o, ·)`

On a complete connected Riemannian manifold with `Ric ≥ κ` there is a continuous proper nonnegative function `ψ` (a smoothed
distance from `o`) which admits at every point `C²` upper barriers with Laplacian `≤ C₀ + η`.
The cutoff `φ` is `φ(r) = ∫₀ʳ χ`, `χ(s) = smoothTransition (s - 1)`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [hRB : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- The cutoff profile: `φ = 0` on `(-∞, 1]`, `0 ≤ φ' ≤ 1`, `φ r ≥ r - 2` for `r ≥ 2`, `φ''` bounded. -/
theorem hmCutoffProfile : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ r, r ≤ 1 → φ r = 0) ∧
    (∀ r, 0 ≤ deriv φ r ∧ deriv φ r ≤ 1) ∧ (∀ r, 2 ≤ r → r - 2 ≤ φ r) ∧
    ∃ c : ℝ, 0 ≤ c ∧ ∀ r, |deriv (deriv φ) r| ≤ c := by
  set χ : ℝ → ℝ := fun s ↦ Real.smoothTransition (s - 1) with hχ
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hχc : Continuous χ := hχs.continuous
  set φ : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, χ s with hφ
  have hder : ∀ r, HasDerivAt φ (χ r) r := fun r ↦
    (hχc.integral_hasStrictDerivAt 0 r).hasDerivAt
  have hd : deriv φ = χ := funext fun r ↦ (hder r).deriv
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_infty_iff_deriv]
    exact ⟨fun r ↦ (hder r).differentiableAt, by rw [hd]; exact hχs⟩
  · intro r hr
    have : ∀ s ∈ Set.uIcc (0 : ℝ) r, χ s = 0 := by
      intro s hs
      have : s ≤ 1 := by
        rcases le_total 0 r with h | h
        · rw [Set.uIcc_of_le h] at hs; linarith [hs.2]
        · rw [Set.uIcc_of_ge h] at hs; linarith [hs.2]
      exact Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [hφ]
    rw [intervalIntegral.integral_congr this]; simp
  · intro r
    rw [hd]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro r hr
    have h1 : ∫ s in (2 : ℝ)..r, χ s = r - 2 := by
      have : ∀ s ∈ Set.uIcc (2 : ℝ) r, χ s = 1 := by
        intro s hs
        rw [Set.uIcc_of_le hr] at hs
        exact Real.smoothTransition.one_of_one_le (by linarith [hs.1])
      rw [intervalIntegral.integral_congr this]; simp
    have h2 : 0 ≤ ∫ s in (0 : ℝ)..2, χ s :=
      intervalIntegral.integral_nonneg (by norm_num) fun s _ ↦ Real.smoothTransition.nonneg _
    have h3 : φ r = (∫ s in (0 : ℝ)..2, χ s) + ∫ s in (2 : ℝ)..r, χ s :=
      (intervalIntegral.integral_add_adjacent_intervals (hχc.intervalIntegrable _ _)
        (hχc.intervalIntegrable _ _)).symm
    linarith
  · have hdc : Continuous (deriv χ) := hχs.continuous_deriv (by simp)
    obtain ⟨c, hc⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
      hdc.continuousOn
    refine ⟨max c 0, le_max_right _ _, fun r ↦ ?_⟩
    rw [hd]
    by_cases hr : r ∈ Set.Icc (1 : ℝ) 2
    · exact (hc r hr).trans (le_max_left _ _)
    · have : deriv χ r = 0 := by
        rcases not_and_or.1 hr with h | h
        · have h' : r < 1 := not_le.1 h
          have : χ =ᶠ[𝓝 r] fun _ ↦ 0 := by
            filter_upwards [Iio_mem_nhds h'] with s hs
            exact Real.smoothTransition.zero_of_nonpos (by simp at hs; linarith)
          rw [this.deriv_eq]; simp
        · have h' : 2 < r := not_le.1 h
          have : χ =ᶠ[𝓝 r] fun _ ↦ 1 := by
            filter_upwards [Ioi_mem_nhds h'] with s hs
            exact Real.smoothTransition.one_of_one_le (by simp at hs; linarith)
          rw [this.deriv_eq]; simp
      rw [this]; simp

/-- In dimension `0` the manifold is discrete, so a constant function is a barrier. -/
theorem hmBarrier_zero_dim (hn : n = 0) (ψ : M → ℝ) (x : M) :
    ∃ β : M → ℝ, CMDiffAt 2 β x ∧ (∀ᶠ y in 𝓝 x, ψ y ≤ β y) ∧ β x = ψ x ∧
      rlap (𝔼 n) β x = 0 := by
  subst hn
  refine ⟨fun _ ↦ ψ x, contMDiffAt_const, ?_, rfl, IntermediateCurvature.rlap_const _ _⟩
  filter_upwards [chart_source_mem_nhds (𝔼 0) x] with y hy
  have : y = x := (chartAt (𝔼 0) x).injOn hy (mem_chart_source _ x) (Subsingleton.elim _ _)
  rw [this]

/-- **The distance barrier.**  On a complete connected Riemannian manifold with `Ric ≥ κ` and
`o ∈ M` there is a continuous, nonnegative, proper function `ψ = φ ∘ d(o, ·)` which has at each
point `C²` upper barriers whose Laplacian is `≤ C₀ + η` (`C₀` independent of the point). -/
theorem hmDistBarrier [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
    (o : M) {κ : ℝ} (hRic : RicciGE n M κ) :
    ∃ ψ : M → ℝ, Continuous ψ ∧ 0 ≤ ψ ∧ (∀ R, IsCompact {x | ψ x ≤ R}) ∧ ∃ C₀ : ℝ, ∀ x η, 0 < η →
      ∃ β : M → ℝ, CMDiffAt 2 β x ∧ (∀ᶠ y in 𝓝 x, ψ y ≤ β y) ∧ β x = ψ x ∧
        rlap (𝔼 n) β x ≤ C₀ + η := by
  obtain ⟨φ, hφs, hφ0, hφd, hφge, c, hc0, hc⟩ := hmCutoffProfile
  have hφdiff : Differentiable ℝ φ := hφs.differentiable (by simp)
  have hmono : Monotone φ := monotone_of_deriv_nonneg hφdiff fun r ↦ (hφd r).1
  have hφnn : ∀ r, 0 ≤ φ r := by
    intro r
    by_cases h : r ≤ 1
    · rw [hφ0 r h]
    · have := hmono (not_le.1 h).le
      rwa [hφ0 1 le_rfl] at this
  have hfin : ∀ x, edist o x ≠ ⊤ := fun x ↦ edist_ne_top_of_connectedSpace o x
  have hdc : Continuous fun x : M ↦ (edist o x).toReal :=
    ENNReal.continuousOn_toReal.comp_continuous (continuous_const.edist continuous_id) hfin
  have hψc : Continuous fun x : M ↦ φ ((edist o x).toReal) := hφs.continuous.comp hdc
  set lam : ℝ := max (-κ) 0 with hlam
  have hlam0 : 0 ≤ lam := le_max_right _ _
  refine ⟨fun x ↦ φ ((edist o x).toReal), hψc, fun x ↦ hφnn _, fun R ↦ ?_,
    |(n : ℝ) - 1| + √(((n : ℝ) - 1) * lam) + c, fun x η hη ↦ ?_⟩
  · refine (isCompact_closedEBall_of_completeSpace (n := n) o (R + 2)).of_isClosed_subset
      (isClosed_le hψc continuous_const) fun y hy ↦ ?_
    have hy' : φ ((edist o y).toReal) ≤ R := hy
    have hR : 0 ≤ R := (hφnn _).trans hy'
    rw [mem_closedEBall', ← ENNReal.ofReal_toReal (hfin y)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra hlt
    have h2 := hφge _ (by linarith [not_le.1 hlt] : 2 ≤ (edist o y).toReal)
    linarith [not_le.1 hlt]
  · rcases Nat.eq_zero_or_pos n with hn0 | hn
    · obtain ⟨β, h1, h2, h3, h4⟩ := hmBarrier_zero_dim hn0 (fun x : M ↦ φ ((edist o x).toReal)) x
      refine ⟨β, h1, h2, h3, ?_⟩
      rw [h4]
      have : (0 : ℝ) ≤ |(n : ℝ) - 1| + √(((n : ℝ) - 1) * lam) + c := by positivity
      linarith
    · by_cases h1 : edist o x < 1
      · refine ⟨fun _ ↦ 0, contMDiffAt_const, ?_, ?_, ?_⟩
        · filter_upwards [(continuous_const.edist continuous_id).continuousAt.eventually
            (Iio_mem_nhds h1)] with y hy
          have : (edist o y).toReal ≤ 1 := by
            have := (ENNReal.toReal_lt_toReal (hfin y) ENNReal.one_ne_top).2 hy
            simpa using this.le
          simp [hφ0 _ this]
        · have : (edist o x).toReal ≤ 1 := by
            have := (ENNReal.toReal_lt_toReal (hfin x) ENNReal.one_ne_top).2 h1
            simpa using this.le
          simp [hφ0 _ this]
        · rw [IntermediateCurvature.rlap_const]
          positivity
      · have hxo : x ≠ o := by
          rintro rfl; simp at h1
        have hr1 : 1 ≤ (edist o x).toReal := by
          have := (ENNReal.toReal_le_toReal ENNReal.one_ne_top (hfin x)).2 (not_lt.1 h1)
          simpa using this
        set r : ℝ := (edist o x).toReal with hr
        have hxρ : edist o x < ENNReal.ofReal (r + 1) :=
          calc edist o x = ENNReal.ofReal r := (ENNReal.ofReal_toReal (hfin x)).symm
            _ < ENNReal.ofReal (r + 1) := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
        have hRic' : RicciGEOn n M (eball o (ENNReal.ofReal (r + 1))) (-lam) := by
          intro z _ e v
          have h := hRic z e v
          have : -lam ≤ κ := by
            have := neg_le_neg (le_max_left (-κ) 0 : -κ ≤ lam)
            simpa using this
          nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg ‖v‖)]
        obtain ⟨β₀, hβ₀, hle, hβx, hgr, hΔ⟩ := calabiBarrierOn_of_isCompact hn hlam0
          (isCompact_closedEBall_of_completeSpace (n := n) o (r + 1)) hRic' x hxo hxρ η hη
        have hh : ContDiffAt ℝ 2 φ (β₀ x) := hφs.contDiffAt.of_le (by simp)
        have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        refine ⟨fun z ↦ φ (β₀ z), hh.comp_contMDiffAt hβ₀, ?_, ?_, ?_⟩
        · filter_upwards [hle] with y hy
          exact hmono hy
        · show φ (β₀ x) = φ r
          rw [hβx]
        · rw [IntermediateCurvature.rlap_comp hh hβ₀, real_inner_self_eq_norm_sq,
            abs_of_nonneg hn1]
          have hq : ‖rgrad (E := 𝔼 n) β₀ x‖ ^ 2 ≤ 1 :=
            pow_le_one₀ (norm_nonneg _) hgr
          have hB0 : 0 ≤ ((n : ℝ) - 1) / r + √(((n : ℝ) - 1) * lam) + η :=
            add_nonneg (add_nonneg (div_nonneg hn1 (by linarith)) (Real.sqrt_nonneg _)) hη.le
          have hBle : ((n : ℝ) - 1) / r ≤ (n : ℝ) - 1 := div_le_self hn1 hr1
          have ha : deriv φ (β₀ x) * rlap (𝔼 n) β₀ x ≤
              ((n : ℝ) - 1) / r + √(((n : ℝ) - 1) * lam) + η :=
            calc deriv φ (β₀ x) * rlap (𝔼 n) β₀ x
                ≤ deriv φ (β₀ x) * (((n : ℝ) - 1) / r + √(((n : ℝ) - 1) * lam) + η) :=
                  mul_le_mul_of_nonneg_left hΔ (hφd _).1
              _ ≤ 1 * (((n : ℝ) - 1) / r + √(((n : ℝ) - 1) * lam) + η) :=
                  mul_le_mul_of_nonneg_right (hφd _).2 hB0
              _ = _ := one_mul _
          have hb : deriv (deriv φ) (β₀ x) * ‖rgrad (E := 𝔼 n) β₀ x‖ ^ 2 ≤ c :=
            calc deriv (deriv φ) (β₀ x) * ‖rgrad (E := 𝔼 n) β₀ x‖ ^ 2
                ≤ |deriv (deriv φ) (β₀ x)| * ‖rgrad (E := 𝔼 n) β₀ x‖ ^ 2 :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
              _ ≤ c * 1 := mul_le_mul (hc _) hq (sq_nonneg _) hc0
              _ = c := mul_one _
          linarith

end RicciGeometry
