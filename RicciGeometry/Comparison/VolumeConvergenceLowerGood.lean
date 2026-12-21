module

public import RicciGeometry.Comparison.VolumeConvergenceLowerScale
public import RicciGeometry.Analysis.MaximalFunction
public import RicciGeometry.Splitting.Lemma172Connected

/-!
# Existence of a good point

Proof route, step 3. On a complete connected
Riemannian `n`-manifold (`n = m + 1`) with `Ric ≥ −(n − 1)`, let `u : M → ℝⁿ` be smooth on
`U = B_1(x₀)` with `|∇u_i| ≤ L` and with small integral Gram defect and Hessian:
`∫_U F ≤ η Vol(U)`, `∫_U ∑_i |Hess u_i|² ≤ η Vol(U)`. If `η` is small (weak-(1,1) bound for the
local maximal function, Lemma 14.7, and Markov), some point `x ∈ B_{ρ₀}(x₀)` has `F(x) ≤ ζ`,
`𝓜F(x) ≤ ζ/2` and `𝓜(∑|Hess u_i|²)(x) ≤ λ`; the one-scale separation
`le_norm_sub_of_small_averages` then holds at every scale `r ≤ 1/4`:

  `c · d(x, y) ≤ ‖u(y) − u(x)‖` for all `y ∈ B̄_{1/4}(x)`,
  `c = (1 − 2θ)(√(1 − nζ) − nH) − 2nLθ`, `θ = 2^{-j}`.

* `lintegral_le_of_not_lt_localMaximalFunction` — averages below a maximal-function bound;
* `hessSumE_le` — `∑ |Hess u_i| ≤ (∑ |Hess u_i|²)/(2a) + n a/2`;
* **`exists_goodPoint`**.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Below a maximal-function bound, every average at scales `0 < s ≤ 2R` is bounded. -/
theorem lintegral_le_of_not_lt_localMaximalFunction {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} {F : X → ℝ} {R t : ℝ} {x : X}
    (h : ¬ ENNReal.ofReal t < localMaximalFunction μ F R x) {s : ℝ} (hs : 0 < s)
    (hsR : s ≤ 2 * R) (hfin : μ (eball x (ENNReal.ofReal s)) ≠ ⊤) :
    ∫⁻ y in eball x (ENNReal.ofReal s), ‖F y‖ₑ ∂μ ≤
      ENNReal.ofReal t * μ (eball x (ENNReal.ofReal s)) := by
  push Not at h
  have hav : ⨍⁻ y in eball x (ENNReal.ofReal s), ‖F y‖ₑ ∂μ ≤ ENNReal.ofReal t :=
    le_trans (le_iSup₂_of_le (f := fun s (_ : s ∈ Ioc (0 : ℝ) (2 * R)) ↦
      ⨍⁻ y in eball x (ENNReal.ofReal s), ‖F y‖ₑ ∂μ) s ⟨hs, hsR⟩ le_rfl) h
  rw [setLAverage_eq] at hav
  by_cases h0 : μ (eball x (ENNReal.ofReal s)) = 0
  · rw [Measure.restrict_eq_zero.2 h0, lintegral_zero_measure]; exact bot_le
  calc ∫⁻ y in eball x (ENNReal.ofReal s), ‖F y‖ₑ ∂μ
      = (∫⁻ y in eball x (ENNReal.ofReal s), ‖F y‖ₑ ∂μ) / μ (eball x (ENNReal.ofReal s)) *
          μ (eball x (ENNReal.ofReal s)) := (ENNReal.div_mul_cancel h0 hfin).symm
    _ ≤ _ := by gcongr

/-- `√h ≤ h/(2a) + a/2` for `h ≥ 0`, `a > 0`. -/
theorem sqrt_le_div_two_mul_add {h a : ℝ} (hh : 0 ≤ h) (ha : 0 < a) : √h ≤ h / (2 * a) + a / 2 := by
  have hs := Real.sq_sqrt hh
  have h1 : 0 ≤ (√h - a) ^ 2 := sq_nonneg _
  rw [div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
  nlinarith

section Manifold

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- The sum of the squared Hessian norms `∑_i |Hess u_i|²`. -/
def hessSqSum (u : M → 𝔼 n) (y : M) : ℝ := ∑ i, hsNormSq (rhess (𝔼 n) (fun z ↦ u z i) y)

theorem hessSqSum_nonneg (u : M → 𝔼 n) (y : M) : 0 ≤ hessSqSum u y :=
  Finset.sum_nonneg fun _ _ ↦ hsNormSq_nonneg _

/-- `∑_i |Hess u_i| ≤ (∑_i |Hess u_i|²)/(2a) + n a/2`. -/
theorem hessSumE_le (u : M → 𝔼 n) (y : M) {a : ℝ} (ha : 0 < a) :
    hessSumE u y ≤ ENNReal.ofReal (hessSqSum u y / (2 * a) + n * (a / 2)) := by
  unfold hessSumE hessNormE
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Real.sqrt_nonneg _]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold hessSqSum
  rw [Finset.sum_div]
  calc ∑ i, √(hsNormSq (rhess (𝔼 n) (fun z ↦ u z i) y))
      ≤ ∑ i, (hsNormSq (rhess (𝔼 n) (fun z ↦ u z i) y) / (2 * a) + a / 2) :=
        Finset.sum_le_sum fun i _ ↦ sqrt_le_div_two_mul_add (hsNormSq_nonneg _) ha
    _ = _ := by rw [Finset.sum_add_distrib]; simp

end Manifold

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M]

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M]
  [ConnectedSpace M] in
/-- The model-curvature form of `Ric ≥ −(n − 1)`. -/
theorem ricciGE_cast_neg_one (hRic : RicciGE (m + 1) M (m * (-1))) :
    RicciGE (m + 1) M ((((m + 1 : ℕ) : ℝ) - 1) * (-1)) := by
  have e : (((m + 1 : ℕ) : ℝ) - 1) * (-1) = (m : ℝ) * (-1) := by push_cast; ring
  rwa [e]

/-- `C_seg(−s²) ≤ C_seg(−1)` for `0 ≤ s ≤ 1`. -/
theorem segConst_le_of_le_one {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    segConst m (-1 * s ^ 2) ≤ segConst m (-1) := by
  unfold segConst
  have h1 : √(-4 * (-1 * s ^ 2)) ≤ √(-4 * (-1)) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have h2 : Real.cosh √(-4 * (-1 * s ^ 2)) ≤ Real.cosh √(-4 * (-1)) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    exact h1
  have h3 : 0 ≤ 2 * Real.cosh √(-4 * (-1 * s ^ 2)) := by positivity
  gcongr

/-- **Existence of a good point.** See the module docstring. -/
theorem exists_goodPoint {μ : Measure M} (hμ : IsRiemannianVolume (m + 1) M μ)
    (hRic : RicciGE (m + 1) M (m * (-1))) {x₀ : M} {u : M → 𝔼 (m + 1)}
    (hs : ∀ i, ContMDiffOn 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ (fun y ↦ u y i) (eball x₀ (ENNReal.ofReal 1)))
    {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ y ∈ eball x₀ (ENNReal.ofReal 1), ∀ i,
      ‖rgrad (E := 𝔼 (m + 1)) (fun z ↦ u z i) y‖ ≤ L)
    {η ζ lam H ρ₀ Dρ : ℝ} {j : ℕ} (hj : 2 ≤ j) (hη : 0 ≤ η) (hζ : 0 < ζ)
    (hnζ : ((m + 1 : ℕ) : ℝ) * ζ < 1) (hlam : 0 < lam) (hρ₀ : 0 < ρ₀) (hρ₀' : ρ₀ ≤ 1 / 4)
    (hDρ : 0 < Dρ)
    (hρvol : μ (eball x₀ (ENNReal.ofReal 1)) ≤ ENNReal.ofReal Dρ * μ (eball x₀ (ENNReal.ofReal ρ₀)))
    (hgI : ∫⁻ y in eball x₀ (ENNReal.ofReal 1), ENNReal.ofReal (gramDefect u y) ∂μ ≤
      ENNReal.ofReal η * μ (eball x₀ (ENNReal.ofReal 1)))
    (hHI : ∫⁻ y in eball x₀ (ENNReal.ofReal 1), ENNReal.ofReal (hessSqSum u y) ∂μ ≤
      ENNReal.ofReal η * μ (eball x₀ (ENNReal.ofReal 1)))
    (hHbig : 4 * segConst m (-1) * (((m + 2 : ℕ) : ℝ) * √lam / 2) *
      (doublingConst (m + 1) (-1) (1 / 2) ^ (j + 2)) ^ 2 < H)
    (hsmall : (2 * maximalConst (m + 1) (-1 * (3 / 8) ^ 2) / ζ +
      maximalConst (m + 1) (-1 * (3 / 8) ^ 2) / lam + 1 / ζ) * η * Dρ < 1) :
    ∃ x ∈ eball x₀ (ENNReal.ofReal ρ₀), gramDefect u x ≤ ζ ∧
      ∀ y ∈ closedEBall x (ENNReal.ofReal (1 / 4)),
        (edist x y).toReal * ((1 - 2 * (1 / 2) ^ j) * (√(1 - ((m + 1 : ℕ) : ℝ) * ζ) -
          ((m + 1 : ℕ) : ℝ) * H) - 2 * ((m + 1 : ℕ) : ℝ) * L * (1 / 2) ^ j) ≤ ‖u y - u x‖ := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 (m + 1)) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set U := eball x₀ (ENNReal.ofReal 1) with hUdef
  have hU : IsOpen U := isOpen_eball
  have hUm : MeasurableSet U := hU.measurableSet
  have hfinB : ∀ (z : M) (ρ : ℝ), μ (eball z (ENNReal.ofReal ρ)) ≠ ⊤ := fun z ρ ↦
    ((measure_mono eball_subset_closedEBall).trans_lt
      (isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) z
        ENNReal.ofReal_ne_top).measure_lt_top).ne
  have hVpos : 0 < μ U := measure_eball_pos hμ x₀ one_pos
  set V := (μ U).toReal with hVdef
  have hV : 0 < V := ENNReal.toReal_pos hVpos.ne' (hfinB x₀ 1)
  have hRic' := ricciGE_cast_neg_one hRic
  set Cm := maximalConst (m + 1) (-1 * (3 / 8) ^ 2) with hCm
  have hCm0 : 0 < Cm := maximalConst_pos _ _
  -- the two integrable functions
  set F : M → ℝ := U.indicator (gramDefect u) with hFdef
  set G : M → ℝ := U.indicator (hessSqSum u) with hGdef
  -- the two integrable functions
  set F : M → ℝ := U.indicator (gramDefect u) with hFdef
  set G : M → ℝ := U.indicator (hessSqSum u) with hGdef
  have hFc : ContinuousOn (gramDefect u) U := continuousOn_gramDefect hU hs
  have hGc : ContinuousOn (hessSqSum u) U := by
    unfold hessSqSum
    exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_hsNormSq_rhess_of_contMDiffOn hU (hs i)
  have hFe : (fun y ↦ ENNReal.ofReal (F y)) =
      U.indicator (fun y ↦ ENNReal.ofReal (gramDefect u y)) := by
    funext y; by_cases hy : y ∈ U <;> simp [hFdef, hy]
  have hGe : (fun y ↦ ENNReal.ofReal (G y)) =
      U.indicator (fun y ↦ ENNReal.ofReal (hessSqSum u y)) := by
    funext y; by_cases hy : y ∈ U <;> simp [hGdef, hy]
  have hFlint : ∫⁻ y, ENNReal.ofReal (F y) ∂μ ≤ ENNReal.ofReal η * μ U := by
    rw [hFe, lintegral_indicator hUm]; exact hgI
  have hGlint : ∫⁻ y, ENNReal.ofReal (G y) ∂μ ≤ ENNReal.ofReal η * μ U := by
    rw [hGe, lintegral_indicator hUm]; exact hHI
  have hF0 : ∀ y, 0 ≤ F y := fun y ↦ by
    by_cases hy : y ∈ U <;> simp [hFdef, hy, gramDefect_nonneg]
  have hG0 : ∀ y, 0 ≤ G y := fun y ↦ by
    by_cases hy : y ∈ U <;> simp [hGdef, hy, hessSqSum_nonneg]
  have hηV : ENNReal.ofReal η * μ U ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfinB x₀ 1)
  have hFint : Integrable F μ := by
    refine ⟨(aestronglyMeasurable_indicator_iff hUm).2 (hFc.aestronglyMeasurable hUm), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hF0)]
    exact hFlint.trans_lt hηV.lt_top
  have hGint : Integrable G μ := by
    refine ⟨(aestronglyMeasurable_indicator_iff hUm).2 (hGc.aestronglyMeasurable hUm), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hG0)]
    exact hGlint.trans_lt hηV.lt_top
  have hintle : ∀ {Φ : M → ℝ}, (∀ y, 0 ≤ Φ y) → Integrable Φ μ →
      ∫⁻ y, ENNReal.ofReal (Φ y) ∂μ ≤ ENNReal.ofReal η * μ U → ∫ y, |Φ y| ∂μ ≤ η * V := by
    intro Φ hΦ0 hΦ hΦl
    have e : ∫ y, |Φ y| ∂μ = ∫ y, Φ y ∂μ := integral_congr_ae
      (Eventually.of_forall fun y ↦ abs_of_nonneg (hΦ0 y))
    rw [e, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hΦ0) hΦ.1]
    have := ENNReal.toReal_mono hηV hΦl
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη] at this
  have hFabs := hintle hF0 hFint hFlint
  have hGabs := hintle hG0 hGint hGlint
  -- the bad sets
  set S1 := {x | x ∈ eball x₀ (ENNReal.ofReal (3 / 8)) ∧
    ENNReal.ofReal (ζ / 2) < localMaximalFunction μ F (3 / 8) x} with hS1
  set S2 := {x | x ∈ eball x₀ (ENNReal.ofReal (3 / 8)) ∧
    ENNReal.ofReal lam < localMaximalFunction μ G (3 / 8) x} with hS2
  set S3 := U ∩ gramDefect u ⁻¹' Ioi ζ with hS3
  have hw1 := measure_lt_localMaximalFunction_le_of_ricciGE (by omega : 1 ≤ m + 1)
    (by norm_num : (-1 : ℝ) ≤ 0) hRic' hμ hFint x₀ (by norm_num : (0 : ℝ) < 3 / 8)
    (by positivity : 0 < ζ / 2)
  have hw2 := measure_lt_localMaximalFunction_le_of_ricciGE (by omega : 1 ≤ m + 1)
    (by norm_num : (-1 : ℝ) ≤ 0) hRic' hμ hGint x₀ (by norm_num : (0 : ℝ) < 3 / 8) hlam
  rw [← hS1, ← hCm] at hw1
  rw [← hS2, ← hCm] at hw2
  have hS3m : MeasurableSet S3 := (hFc.isOpen_inter_preimage hU isOpen_Ioi).measurableSet
  have hS3le : ENNReal.ofReal ζ * μ S3 ≤ ENNReal.ofReal η * μ U := by
    refine le_trans ?_ hgI
    have hind : ∀ z ∈ U, S3.indicator (fun _ ↦ ENNReal.ofReal ζ) z ≤
        ENNReal.ofReal (gramDefect u z) := by
      intro z _
      by_cases hz : z ∈ S3
      · rw [indicator_of_mem hz]; exact ENNReal.ofReal_le_ofReal (le_of_lt hz.2)
      · rw [indicator_of_notMem hz]; exact bot_le
    calc ENNReal.ofReal ζ * μ S3 = ∫⁻ z in U, S3.indicator (fun _ ↦ ENNReal.ofReal ζ) z ∂μ := by
          rw [lintegral_indicator_const hS3m, Measure.restrict_apply hS3m,
            inter_eq_left.2 inter_subset_left]
      _ ≤ _ := setLIntegral_mono' hUm hind
  have hS3fin : μ S3 ≠ ⊤ := ne_top_of_le_ne_top (hfinB x₀ 1) (measure_mono inter_subset_left)
  have hS1fin : μ S1 ≠ ⊤ :=
    ne_top_of_le_ne_top (hfinB x₀ (3 / 8)) (measure_mono fun z hz ↦ hz.1)
  have hS2fin : μ S2 ≠ ⊤ :=
    ne_top_of_le_ne_top (hfinB x₀ (3 / 8)) (measure_mono fun z hz ↦ hz.1)
  have hr1 : (μ S1).toReal ≤ 2 * Cm / ζ * η * V := by
    have h := hw1.trans (mul_le_mul_of_nonneg_left hFabs hCm0.le)
    rw [measureReal_def] at h
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hζ]
    nlinarith
  have hr2 : (μ S2).toReal ≤ Cm / lam * η * V := by
    have h := hw2.trans (mul_le_mul_of_nonneg_left hGabs hCm0.le)
    rw [measureReal_def] at h
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hlam]
    nlinarith
  have hr3 : (μ S3).toReal ≤ 1 / ζ * η * V := by
    have h := ENNReal.toReal_mono hηV hS3le
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hζ.le,
      ENNReal.toReal_ofReal hη] at h
    rw [one_div_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hζ]
    nlinarith
  have hball : V / Dρ ≤ (μ (eball x₀ (ENNReal.ofReal ρ₀))).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfinB x₀ ρ₀)) hρvol
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hDρ.le] at h
    rw [div_le_iff₀ hDρ]; linarith
  have hρU : eball x₀ (ENNReal.ofReal ρ₀) ⊆ eball x₀ (ENNReal.ofReal (3 / 8)) :=
    eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith))
  obtain ⟨x, hxρ, hx1, hx2, hx3⟩ : ∃ x ∈ eball x₀ (ENNReal.ofReal ρ₀), x ∉ S1 ∧ x ∉ S2 ∧
      x ∉ S3 := by
    by_contra hcon
    push Not at hcon
    have hsub : eball x₀ (ENNReal.ofReal ρ₀) ⊆ S1 ∪ S2 ∪ S3 := by
      intro z hz
      by_cases h1 : z ∈ S1
      · exact Or.inl (Or.inl h1)
      by_cases h2 : z ∈ S2
      · exact Or.inl (Or.inr h2)
      exact Or.inr (hcon z hz h1 h2)
    have hm1 := measure_union_le (μ := μ) (S1 ∪ S2) S3
    have hm2 := measure_union_le (μ := μ) S1 S2
    have hm : μ (eball x₀ (ENNReal.ofReal ρ₀)) ≤ μ S1 + μ S2 + μ S3 :=
      (measure_mono hsub).trans (hm1.trans (add_le_add hm2 le_rfl))
    have hm' := ENNReal.toReal_mono (by finiteness) hm
    rw [ENNReal.toReal_add (by finiteness) hS3fin, ENNReal.toReal_add hS1fin hS2fin] at hm'
    have hlt : (2 * Cm / ζ + Cm / lam + 1 / ζ) * η * V < V / Dρ := by
      rw [lt_div_iff₀ hDρ]
      have := mul_lt_mul_of_pos_right hsmall hV
      nlinarith
    linarith
  have hxU : x ∈ U := eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith)) hxρ
  have hx38 : x ∈ eball x₀ (ENNReal.ofReal (3 / 8)) := hρU hxρ
  refine ⟨x, hxρ, ?_, ?_⟩
  · by_contra hcon
    exact hx3 ⟨hxU, lt_of_not_ge hcon⟩
  intro y hy
  set r := (edist x y).toReal with hrdef
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  have hr4 : r ≤ 1 / 4 := by
    rw [hrdef, edist_comm]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hy
  rcases hr0.eq_or_lt with hr | hr
  · rw [← hr, zero_mul]; exact norm_nonneg _
  -- the parameters of the one-scale estimate
  set θ : ℝ := (1 / 2) ^ j with hθdef
  have hθ0 : 0 < θ := by positivity
  have hθ4 : θ ≤ 1 / 4 := by
    calc θ ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
      _ = 1 / 4 := by norm_num
  have hθr4 : θ * r ≤ 1 / 4 * r := mul_le_mul_of_nonneg_right hθ4 hr.le
  set D := doublingConst (m + 1) (-1) (1 / 2) with hD
  have hD0 : 0 < D := doublingConst_pos _ _ _
  set Dc := D ^ (j + 2) with hDc
  have hDc0 : 0 < Dc := by positivity
  set a := √lam with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 hlam
  set β := ((m + 2 : ℕ) : ℝ) * a / 2 with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hdoub : ∀ z : M, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
      μ (eball z (ENNReal.ofReal (2 * ρ))) ≤ ENNReal.ofReal D * μ (eball z (ENNReal.ofReal ρ)) :=
    fun z ρ hρ hρR ↦ measure_eball_two_mul_le (by omega : 1 ≤ m + 1)
      (by norm_num : (-1 : ℝ) ≤ 0) hRic' hμ z hρ hρR
  have h4r : (2 : ℝ) ^ (j + 2) * (θ * r) = 4 * r := by
    have h2 : (2 : ℝ) ^ j * (1 / 2) ^ j = 1 := by rw [← mul_pow]; norm_num
    rw [hθdef, pow_add]
    linear_combination (4 * r) * h2
  have hiter : ∀ z : M, μ (eball z (ENNReal.ofReal (4 * r))) ≤
      ENNReal.ofReal Dc * μ (eball z (ENNReal.ofReal (θ * r))) := by
    intro z
    have h := measure_eball_two_pow_mul_le μ z hD0.le (hdoub z) (by positivity : 0 < θ * r)
      (j + 2) (by rw [h4r]; linarith)
    rwa [h4r] at h
  have hDx : μ (eball x (ENNReal.ofReal (5 / 2 * r))) ≤
      ENNReal.ofReal Dc * μ (eball x (ENNReal.ofReal (θ * r))) :=
    (measure_mono (eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith)))).trans (hiter x)
  have hDy : μ (eball x (ENNReal.ofReal (5 / 2 * r))) ≤
      ENNReal.ofReal Dc * μ (eball y (ENNReal.ofReal (θ * r))) := by
    refine (measure_mono ?_).trans (hiter y)
    intro z hz
    have h1 := toReal_edist_lt_of_mem_eball hz
    have t := toReal_edist_triangle y x z
    rw [edist_comm y x] at t
    rw [mem_eball, edist_comm, ← ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace y z)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  have hU3 : eball x (ENNReal.ofReal (3 * r)) ⊆ U := fun z hz ↦
    mem_eball_of_mem_eball_of_toReal hxρ (toReal_edist_lt_of_mem_eball hz).le (by linarith)
  have hballU : ∀ s : ℝ, s ≤ 3 * r → eball x (ENNReal.ofReal s) ⊆ U := fun s hs ↦
    (eball_subset_eball (ENNReal.ofReal_le_ofReal hs)).trans hU3
  -- the Gram average
  have hF : ∫⁻ z in eball x (ENNReal.ofReal (θ * r)), ENNReal.ofReal (gramDefect u z) ∂μ ≤
      ENNReal.ofReal (ζ / 2) * μ (eball x (ENNReal.ofReal (θ * r))) := by
    have h := lintegral_le_of_not_lt_localMaximalFunction (fun h ↦ hx1 ⟨hx38, h⟩)
      (by positivity : 0 < θ * r) (by linarith) (hfinB x _)
    refine le_trans (le_of_eq ?_) h
    refine setLIntegral_congr_fun isOpen_eball.measurableSet fun z hz ↦ ?_
    rw [hFdef, indicator_of_mem (hballU _ (by linarith) hz),
      Real.enorm_eq_ofReal (gramDefect_nonneg u z)]
  -- the Hessian average
  have hGavg : ∫⁻ z in eball x (ENNReal.ofReal (5 / 2 * r)), ENNReal.ofReal (hessSqSum u z) ∂μ ≤
      ENNReal.ofReal lam * μ (eball x (ENNReal.ofReal (5 / 2 * r))) := by
    have h := lintegral_le_of_not_lt_localMaximalFunction (fun h ↦ hx2 ⟨hx38, h⟩)
      (by positivity : 0 < 5 / 2 * r) (by linarith) (hfinB x _)
    refine le_trans (le_of_eq ?_) h
    refine setLIntegral_congr_fun isOpen_eball.measurableSet fun z hz ↦ ?_
    rw [hGdef, indicator_of_mem (hballU _ (by linarith) hz),
      Real.enorm_eq_ofReal (hessSqSum_nonneg u z)]
  have hf : ∫⁻ z in eball x (ENNReal.ofReal (2 * (5 / 4 * r))), U.indicator (hessSumE u) z ∂μ ≤
      ENNReal.ofReal β * μ (eball x (ENNReal.ofReal (5 / 2 * r))) := by
    rw [show 2 * (5 / 4 * r) = 5 / 2 * r by ring]
    set B := eball x (ENNReal.ofReal (5 / 2 * r)) with hB
    calc ∫⁻ z in B, U.indicator (hessSumE u) z ∂μ
        ≤ ∫⁻ z in B, (ENNReal.ofReal (1 / (2 * a)) * ENNReal.ofReal (hessSqSum u z) +
            ENNReal.ofReal ((m + 1 : ℕ) * (a / 2))) ∂μ := by
          refine setLIntegral_mono' isOpen_eball.measurableSet fun z hz ↦ ?_
          rw [indicator_of_mem (hballU _ (by linarith) hz), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (mul_nonneg (by positivity) (hessSqSum_nonneg u z))
              (by positivity)]
          refine (hessSumE_le u z ha0).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
          ring
      _ = ENNReal.ofReal (1 / (2 * a)) * ∫⁻ z in B, ENNReal.ofReal (hessSqSum u z) ∂μ +
            ENNReal.ofReal ((m + 1 : ℕ) * (a / 2)) * μ B := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            setLIntegral_const]
      _ ≤ ENNReal.ofReal (1 / (2 * a)) * (ENNReal.ofReal lam * μ B) +
            ENNReal.ofReal ((m + 1 : ℕ) * (a / 2)) * μ B := by gcongr
      _ = ENNReal.ofReal β * μ B := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← add_mul,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2
          have haa : a * a = lam := Real.mul_self_sqrt hlam.le
          rw [hβ]
          field_simp
          rw [← haa]
          push_cast
          ring
  -- the threshold
  have hseg1 := segConst_le_of_le_one (m := m) (s := 5 / 4 * r) (by positivity) (by linarith)
  have hS0 : 0 < segConst m (-1 * (5 / 4 * r) ^ 2) := segConst_pos _ _
  have hHbig' : 4 * (segConst m (-1 * (5 / 4 * r) ^ 2) * (5 / 4 * r)) * β * Dc ^ 2 < H := by
    refine lt_of_le_of_lt ?_ hHbig
    have h1 : segConst m (-1 * (5 / 4 * r) ^ 2) * (5 / 4 * r) ≤ segConst m (-1) := by
      calc segConst m (-1 * (5 / 4 * r) ^ 2) * (5 / 4 * r)
          ≤ segConst m (-1 * (5 / 4 * r) ^ 2) * 1 := by gcongr; linarith
        _ ≤ segConst m (-1) := by rw [mul_one]; exact hseg1
    have : 0 ≤ β * Dc ^ 2 := by positivity
    calc 4 * (segConst m (-1 * (5 / 4 * r) ^ 2) * (5 / 4 * r)) * β * Dc ^ 2
        = 4 * (segConst m (-1 * (5 / 4 * r) ^ 2) * (5 / 4 * r)) * (β * Dc ^ 2) := by ring
      _ ≤ 4 * segConst m (-1) * (β * Dc ^ 2) := by gcongr
      _ = _ := by rw [hβ, hDc]; ring
  have hH0 : 0 ≤ H := le_trans (by positivity) hHbig'.le
  exact le_norm_sub_of_small_averages hμ hRic hU hs hL0 hL hr rfl hθ0 hθ4 hU3 hζ hnζ hH0 hβ0 hDc0
    hDx hDy hF hf hHbig'

end RicciGeometry
