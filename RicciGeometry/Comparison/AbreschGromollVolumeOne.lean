module

public import RicciGeometry.Comparison.AbreschGromollVolume
public import RicciGeometry.BV.PerimeterBallCalibrationDimOne

/-!
# Theorem 10.1(3) (Abresch--Gromoll) for all `n >= 1`

Lecture notes, Theorem 10.1(3), pp. 54--55. `Comparison/AbreschGromollVolume.lean` proves it for `n >= 2`.
Here the finite-`L` estimate `ag_core_all` is re-proved for every `m >= 0` (`n = m + 1`): the test
function `psi` vanishes near the pole `q` (`d(p,q) = L > R`), so the Laplacian comparison off the base
point `laplacianComparison_distrib_of_notMem_tsupport` (valid for `m = 0`) replaces
`laplacianComparison_distrib`; for `m = 0` the comparison term is absent.  Readings as there:
`M` connected (author's convention), `Ric >= 0` is vacuous for `n = 1`.
-/

@[expose] public section

noncomputable section

open Set Filter Metric MeasureTheory Manifold Bundle
open scoped ENNReal NNReal Manifold ContDiff Real Topology RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- The finite-`L` estimate of the proof of Theorem 10.1(3): for `d(p, q) = L > R > r > 0`,
`|B_r| ≤ 2r/(R - r) (|B_R| - |B_r|) + 2 r m/(L - R) |B_R|`, `m = n - 1`. -/
theorem ag_core_all (hRic : RicciGE (m + 1) M 0) (hμ : IsRiemannianVolume (m + 1) M μ)
    (p q : M) {r R L : ℝ} (hr : 0 < r) (hrR : r < R) (hL : R < L) (hq : distFn p q = L) :
    ballVol μ p r ≤ 2 * r / (R - r) * (ballVol μ p R - ballVol μ p r) +
      2 * r * m / (L - R) * ballVol μ p R := by
  have hRic0 : RicciGE (m + 1) M (m * 0) := by simpa using hRic
  have hRr : 0 < R - r := by linarith
  have hLR : 0 < L - R := by linarith
  have hlf : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hK1r : ((Real.toNNReal (1 / (R - r)) : ℝ≥0) : ℝ) = 1 / (R - r) :=
    Real.coe_toNNReal _ (by positivity)
  have hB2r : ((Real.toNNReal (2 * r) : ℝ≥0) : ℝ) = 2 * r := Real.coe_toNNReal _ (by positivity)
  set φ : M → ℝ := fun y ↦ agCut r R (distFn p y) with hφdef
  have hφ : LipschitzWith (Real.toNNReal (1 / (R - r))) φ := by
    have h := (lipschitzWith_agCut hrR).comp (lipschitzWith_distFn p)
    rw [mul_one] at h; exact h
  have hg : LipschitzWith 2 (fun y ↦ agProfile r L (distFn q y)) := by
    have h := (lipschitzWith_agProfile r L).comp (lipschitzWith_distFn q)
    rw [mul_one] at h; exact h
  set ψ : M → ℝ := fun y ↦ φ y * agProfile r L (distFn q y) with hψdef
  have hψ : LipschitzWith _ ψ := lipschitzWith_mul_of_abs_le hφ hg (A := 1)
    (B := Real.toNNReal (2 * r))
    (fun x ↦ by rw [abs_of_nonneg (agCut_nonneg _ _ _)]; simpa using agCut_le_one r R (distFn p x))
    (fun x ↦ by
      rw [hB2r, abs_of_nonneg (agProfile_nonneg hr.le _ _)]; exact agProfile_le hr.le _ _)
  have hφ0 : ∀ y, 0 ≤ φ y := fun y ↦ agCut_nonneg _ _ _
  have hg0 : ∀ y, 0 ≤ agProfile r L (distFn q y) := fun y ↦ agProfile_nonneg hr.le _ _
  have hψ0 : ∀ y, 0 ≤ ψ y := fun y ↦ mul_nonneg (hφ0 y) (hg0 y)
  have hφz : ∀ y, φ y ≠ 0 → distFn p y < R := fun y hy ↦ by
    by_contra h; exact hy (agCut_eq_zero hrR (not_lt.1 h))
  have hcomp : HasCompactSupport ψ := by
    refine HasCompactSupport.intro (isCompact_closedEBall_of_complete (n := m + 1) p
      (r := ENNReal.ofReal R) ENNReal.ofReal_ne_top) fun y hy ↦ ?_
    by_contra h
    have h1 : φ y ≠ 0 := fun h0 ↦ h (by simp [hψdef, h0])
    exact hy (eball_subset_closedEBall ((mem_eball_ofReal_iff_distFn p y R).2 (hφz y h1)))
  have hψint : Integrable ψ μ := hψ.continuous.integrable_of_hasCompactSupport hcomp
  have hqψ : q ∉ tsupport ψ := by
    rw [notMem_tsupport_iff_eventuallyEq]
    have hopen : IsOpen {y : M | R < distFn p y} := isOpen_lt continuous_const (continuous_distFn p)
    filter_upwards [hopen.mem_nhds (show q ∈ {y : M | R < distFn p y} by
      change R < distFn p q; rw [hq]; exact hL)] with y hy
    have h0 : φ y = 0 := agCut_eq_zero hrR (le_of_lt hy)
    simp [hψdef, h0]
  obtain ⟨-, hlap0⟩ := laplacianComparison_distrib_of_notMem_tsupport (m := m) (k := 0) hRic0 hμ q
    hψ hcomp hψ0 hqψ
  have hlap : -∫ y, ⟪rgrad (E := 𝔼 (m + 1)) (distFn q) y, rgrad (E := 𝔼 (m + 1)) ψ y⟫ ∂μ ≤
      m * ∫ y, cs 0 (distFn q y) / sn 0 (distFn q y) * ψ y ∂μ := by
    rwa [integral_const_mul] at hlap0
  -- (A) the comparison term
  have hA : (m : ℝ) * ∫ y, cs 0 (distFn q y) / sn 0 (distFn q y) * ψ y ∂μ ≤
      m * (1 / (L - R) * ∫ y, ψ y ∂μ) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    obtain ⟨hint, -⟩ := laplacianComparison_distrib hm hRic0 hμ q hψ hcomp hψ0
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
    rw [← integral_const_mul]
    refine integral_mono hint (hψint.const_mul _) fun y ↦ ?_
    simp only [cs_zero_curv, sn_zero_curv]
    by_cases h0 : φ y = 0
    · simp [hψdef, h0]
    · have hy := hφz y h0
      have hd : L - R ≤ distFn q y := by
        have := distFn_le_add_distFn p y q
        rw [hq] at this
        have := distFn_comm_of_connected y q
        linarith
      have h1 : 1 / distFn q y ≤ 1 / (L - R) := one_div_le_one_div_of_le hLR hd
      have : 0 ≤ ψ y := hψ0 y
      calc 1 / distFn q y * ψ y ≤ 1 / (L - R) * ψ y := mul_le_mul_of_nonneg_right h1 this
        _ = _ := rfl
  -- (B) the integral of ψ
  have hBR : MeasurableSet (eball p (ENNReal.ofReal R)) := isOpen_eball.measurableSet
  have hBRfin := measure_eball_lt_top_of_connected hμ p R
  have hB : ∫ y, ψ y ∂μ ≤ 2 * r * ballVol μ p R := by
    have hle : ∀ y, ψ y ≤ (eball p (ENNReal.ofReal R)).indicator (fun _ ↦ 2 * r) y := fun y ↦ by
      by_cases h0 : φ y = 0
      · rw [show ψ y = 0 by simp [hψdef, h0]]
        exact Set.indicator_nonneg (fun _ _ ↦ by positivity) y
      · rw [Set.indicator_of_mem ((mem_eball_ofReal_iff_distFn p y R).2 (hφz y h0))]
        calc ψ y = φ y * agProfile r L (distFn q y) := rfl
          _ ≤ 1 * (2 * r) := mul_le_mul (agCut_le_one _ _ _) (agProfile_le hr.le _ _) (hg0 y)
            zero_le_one
          _ = _ := one_mul _
    have hint2 : Integrable ((eball p (ENNReal.ofReal R)).indicator (fun _ ↦ 2 * r)) μ :=
      (integrable_indicator_iff hBR).2 (integrableOn_const hBRfin)
    calc ∫ y, ψ y ∂μ ≤ ∫ y, (eball p (ENNReal.ofReal R)).indicator (fun _ ↦ 2 * r) y ∂μ :=
          integral_mono hψint hint2 hle
      _ = 2 * r * ballVol μ p R := by
          rw [integral_indicator_const _ hBR, smul_eq_mul, mul_comm]; rfl
  -- (C) the lower bound for the left side
  set A : Set M := {y | r < distFn p y ∧ distFn p y < R} with hAdef
  have hAm : MeasurableSet A :=
    (measurableSet_lt measurable_const (continuous_distFn p).measurable).inter
      (measurableSet_lt (continuous_distFn p).measurable measurable_const)
  have hAsub : A ⊆ eball p (ENNReal.ofReal R) := fun y hy ↦
    (mem_eball_ofReal_iff_distFn p y R).2 hy.2
  have hBr : MeasurableSet (eball p (ENNReal.ofReal r)) := isOpen_eball.measurableSet
  have hBrfin := measure_eball_lt_top_of_connected hμ p r
  have hAfin : μ A ≠ ⊤ := ne_top_of_le_ne_top hBRfin (measure_mono hAsub)
  have hdq : distFn q p = L := by rw [distFn_comm_of_connected, hq]
  have hae : ∀ᵐ y ∂μ, (eball p (ENNReal.ofReal r)).indicator (fun _ ↦ (1 : ℝ)) y -
      2 * r * (1 / (R - r)) * A.indicator (fun _ ↦ (1 : ℝ)) y ≤
      -⟪rgrad (E := 𝔼 (m + 1)) (distFn q) y, rgrad (E := 𝔼 (m + 1)) ψ y⟫ := by
    filter_upwards [ag_ae_inner hμ q r L hφ, ae_norm_rgrad_distFn (Nat.succ_pos m) hμ q,
      ag_ae_norm_rgrad_cut hμ p hrR] with y h1 hnorm hnc
    rw [h1]
    have hX : ⟪rgrad (E := 𝔼 (m + 1)) (distFn q) y, rgrad (E := 𝔼 (m + 1)) φ y⟫ ≤
        1 / (R - r) * A.indicator (fun _ ↦ (1 : ℝ)) y := by
      have := abs_real_inner_le_norm (rgrad (E := 𝔼 (m + 1)) (distFn q) y)
        (rgrad (E := 𝔼 (m + 1)) φ y)
      rw [hnorm, one_mul] at this
      exact (le_abs_self _).trans (this.trans hnc)
    have hKu : 0 ≤ 1 / (R - r) * A.indicator (fun _ ↦ (1 : ℝ)) y :=
      mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)
    have hgX : agProfile r L (distFn q y) * ⟪rgrad (E := 𝔼 (m + 1)) (distFn q) y,
        rgrad (E := 𝔼 (m + 1)) φ y⟫ ≤ 2 * r * (1 / (R - r) * A.indicator (fun _ ↦ (1 : ℝ)) y) :=
      calc _ ≤ agProfile r L (distFn q y) * (1 / (R - r) * A.indicator (fun _ ↦ (1 : ℝ)) y) :=
            mul_le_mul_of_nonneg_left hX (hg0 y)
        _ ≤ _ := mul_le_mul_of_nonneg_right (agProfile_le hr.le _ _) hKu
    have hu1 : (eball p (ENNReal.ofReal r)).indicator (fun _ ↦ (1 : ℝ)) y ≤
        φ y * agInd r L (distFn q y) := by
      by_cases hy : y ∈ eball p (ENNReal.ofReal r)
      · rw [Set.indicator_of_mem hy]
        have hyr := (mem_eball_ofReal_iff_distFn p y r).1 hy
        have e1 : φ y = 1 := agCut_eq_one hrR hyr.le
        have t1 := distFn_le_add_distFn p y q
        have t2 := distFn_le_add_distFn q p y
        have := distFn_comm_of_connected y q
        rw [e1, one_mul, agInd_eq_one (by rw [hq] at t1; linarith) (by rw [hdq] at t2; linarith)]
      · rw [Set.indicator_of_notMem hy]
        exact mul_nonneg (hφ0 y) (agInd_nonneg hr.le _ _)
    simp only [hψdef] at *
    nlinarith
  have hfi : Integrable (fun y ↦ (eball p (ENNReal.ofReal r)).indicator (fun _ ↦ (1 : ℝ)) y -
      2 * r * (1 / (R - r)) * A.indicator (fun _ ↦ (1 : ℝ)) y) μ :=
    ((integrable_indicator_iff hBr).2 (integrableOn_const hBrfin)).sub
      (((integrable_indicator_iff hAm).2 (integrableOn_const hAfin)).const_mul _)
  have hgi : Integrable (fun y ↦ -⟪rgrad (E := 𝔼 (m + 1)) (distFn q) y,
      rgrad (E := 𝔼 (m + 1)) ψ y⟫) μ :=
    (integrable_inner_rgrad_of_lipschitzWith hμ (lipschitzWith_distFn q) hψ hcomp).neg
  have hC := integral_mono_ae hfi hgi hae
  rw [integral_sub ((integrable_indicator_iff hBr).2 (integrableOn_const hBrfin))
      (((integrable_indicator_iff hAm).2 (integrableOn_const hAfin)).const_mul _),
    integral_const_mul, integral_indicator_const _ hBr, integral_indicator_const _ hAm,
    integral_neg] at hC
  simp only [smul_eq_mul, mul_one] at hC
  -- measure of the annulus
  have hdisj : Disjoint (eball p (ENNReal.ofReal r)) A := by
    rw [Set.disjoint_left]
    intro y hy hyA
    have := (mem_eball_ofReal_iff_distFn p y r).1 hy
    exact absurd hyA.1 (not_lt.2 this.le)
  have hunion : μ (eball p (ENNReal.ofReal r)) + μ A ≤ μ (eball p (ENNReal.ofReal R)) := by
    rw [← measure_union hdisj hAm]
    exact measure_mono (Set.union_subset (eball_subset_eball (ENNReal.ofReal_le_ofReal hrR.le))
      hAsub)
  have hAreal : μ.real A ≤ ballVol μ p R - ballVol μ p r := by
    have := ENNReal.toReal_mono hBRfin hunion
    rw [ENNReal.toReal_add hBrfin hAfin] at this
    change _ ≤ _ at this
    have e : μ.real A = (μ A).toReal := rfl
    unfold ballVol
    linarith
  have hVr : μ.real (eball p (ENNReal.ofReal r)) = ballVol μ p r := rfl
  rw [hVr] at hC
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hc : 0 ≤ 2 * r * (1 / (R - r)) := by positivity
  have h2 : (m : ℝ) * ∫ y, cs 0 (distFn q y) / sn 0 (distFn q y) * ψ y ∂μ ≤
      m * (1 / (L - R) * (2 * r * ballVol μ p R)) :=
    hA.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (by positivity)) hm0)
  have h3 := mul_le_mul_of_nonneg_left hAreal hc
  have e1 : 2 * r / (R - r) = 2 * r * (1 / (R - r)) := by ring
  have e2 : 2 * r * m / (L - R) * ballVol μ p R = m * (1 / (L - R) * (2 * r * ballVol μ p R)) := by
    ring
  rw [e1, e2]
  linarith

/-- The sharper form of the notes' remark: `|B_R(p)| ≥ (R + r)/(2r) |B_r(p)|`
(`½ (R/r + 1)`), real-valued volumes. -/
theorem ag_volume_ratio_ge_all (hRic : RicciGE (m + 1) M 0) (hnc : ¬ CompactSpace M)
    (hμ : IsRiemannianVolume (m + 1) M μ) (p : M) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    (R + r) / (2 * r) * ballVol μ p r ≤ ballVol μ p R := by
  have hRr : 0 < R - r := by linarith
  set a := ballVol μ p r with ha
  set b := ballVol μ p R with hb
  have hb0 : 0 ≤ b := ballVol_nonneg μ p R
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have key : a ≤ 2 * r / (R - r) * (b - a) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set N : ℝ := 2 * r * m * b with hN
    have hN0 : 0 ≤ N := by positivity
    have hLR : 0 < (N + 1) / ε := by positivity
    obtain ⟨q, hq⟩ := exists_distFn_eq (m + 1) hnc p (show 0 ≤ R + (N + 1) / ε by
      have : 0 < R := by linarith
      positivity)
    have h := ag_core_all hRic hμ p q hr hrR (show R < R + (N + 1) / ε by linarith) hq
    have e : R + (N + 1) / ε - R = (N + 1) / ε := by ring
    rw [e] at h
    have h2 : 2 * r * m / ((N + 1) / ε) * b ≤ ε := by
      have : 2 * r * m / ((N + 1) / ε) * b = N * ε / (N + 1) := by
        rw [hN]; field_simp
      rw [this, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have h3 : a * (R + r) ≤ 2 * r * b := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hRr] at key
    nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

end RicciGeometry

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M]

/-- **Theorem 10.1(3) (Abresch–Gromoll)**, pp. 54–55: `M` complete, connected, noncompact,
`Ric ≥ 0` (vacuous for `n = 1`), `n ≥ 1`, `μ` its Riemannian volume, `p ∈ M`. For `0 < r < R`,
`μ(B_R(p)) ≥ ½ (R/r - 1) μ(B_r(p))` (the printed constant). -/
theorem measure_eball_ge_half_ratio_sub_one_of_ricciGE_zero_of_one_le (hn : 1 ≤ n)
    (hRic : RicciGE n M 0) (hnc : ¬ CompactSpace M) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) :
    ENNReal.ofReal (1 / 2 * (R / r - 1)) * μ (eball p (ENNReal.ofReal r)) ≤
      μ (eball p (ENNReal.ofReal R)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := ag_volume_ratio_ge_all hRic hnc hμ p hr hrR
  have hV0 : 0 ≤ ballVol μ p r := ballVol_nonneg μ p r
  have hc : 0 ≤ 1 / 2 * (R / r - 1) := by
    have : 1 ≤ R / r := (one_le_div hr).2 hrR.le
    linarith
  have e1 : μ (eball p (ENNReal.ofReal r)) = ENNReal.ofReal (ballVol μ p r) :=
    (ENNReal.ofReal_toReal (measure_eball_lt_top_of_connected hμ p r)).symm
  have e2 : μ (eball p (ENNReal.ofReal R)) = ENNReal.ofReal (ballVol μ p R) :=
    (ENNReal.ofReal_toReal (measure_eball_lt_top_of_connected hμ p R)).symm
  rw [e1, e2, ← ENNReal.ofReal_mul hc]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ h)
  have : 1 / 2 * (R / r - 1) ≤ (R + r) / (2 * r) := by
    rw [show (R + r) / (2 * r) = 1 / 2 * (R / r + 1) by field_simp]
    linarith
  exact mul_le_mul_of_nonneg_right this hV0

end RicciGeometry
