module

public import IntermediateCurvature.Analysis.LaplacianComparisonDist4

/-!
# Weak maximum principle: auxiliary lemmas

* `exists_bound_deriv_smoothTransition`: `0 ≤ G' ≤ B` and `G` is `B`-Lipschitz for the smooth step
  `G = Real.smoothTransition` (`G = 0` on `(-∞, 0]`, `G > 0` on `(0, ∞)`);
* `exists_subseq_ae_tendsto_of_integral_sq`: `L²` convergence gives an a.e. convergent subsequence;
* `lipschitzWith_indicator`: the extension by `0` of a bounded Lipschitz function vanishing on
  `Ω \ C` (`C ⊆ Ω` compact) is Lipschitz with compact support in `Ω`;
* `wmpTest`: the test functions `1_Ω G(φ + K - δ)` of the weak maximum principle, with
  `lipschitzWith_wmpTest` and the gradient formula `rgrad_wmpTest`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Bounds for the smooth step `Real.smoothTransition`. -/
theorem exists_bound_deriv_smoothTransition :
    ∃ B : ℝ≥0, 0 < B ∧ (∀ x, 0 ≤ deriv Real.smoothTransition x ∧
      deriv Real.smoothTransition x ≤ B) ∧ LipschitzWith B Real.smoothTransition := by
  have hcd : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hz : ∀ x ∉ Icc (0 : ℝ) 1, deriv Real.smoothTransition x = 0 := by
    intro x hx
    rcases lt_or_gt_of_ne (show x ≠ 0 by rintro rfl; exact hx ⟨le_rfl, zero_le_one⟩) with h | h
    · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds h] with y hy
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [he.deriv_eq, deriv_const]
    · have h1 : 1 < x := lt_of_not_ge fun h' ↦ hx ⟨h.le, h'⟩
      have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds h1] with y hy
        exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
      rw [he.deriv_eq, deriv_const]
  have hcs : HasCompactSupport (deriv Real.smoothTransition) :=
    HasCompactSupport.intro isCompact_Icc hz
  obtain ⟨B₀, hB₀⟩ := (hcd.continuous_deriv le_rfl).bounded_above_of_compact_support hcs
  have hB1 : (0 : ℝ) ≤ max B₀ 1 := le_max_of_le_right zero_le_one
  refine ⟨(max B₀ 1).toNNReal, Real.toNNReal_pos.2 (lt_max_of_lt_right one_pos),
    fun x ↦ ⟨?_, ?_⟩, ?_⟩
  · exact Real.smoothTransition.monotone.deriv_nonneg
  · rw [Real.coe_toNNReal _ hB1]
    exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hB₀ x).trans (le_max_left _ _))
  · refine lipschitzWith_of_nnnorm_deriv_le (hcd.differentiable one_ne_zero) fun x ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hB1]
    exact (hB₀ x).trans (le_max_left _ _)

/-- `L²` convergence gives an a.e. convergent subsequence. -/
theorem exists_subseq_ae_tendsto_of_integral_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : ℕ → α → ℝ} {g : α → ℝ} (hm : ∀ k, AEStronglyMeasurable (f k - g) ν)
    (hi : ∀ k, Integrable (fun x ↦ (f k x - g x) ^ 2) ν)
    (h : Tendsto (fun k ↦ ∫ x, (f k x - g x) ^ 2 ∂ν) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂ν, Tendsto (fun i ↦ f (ns i) x) atTop (𝓝 (g x)) := by
  have hL : Tendsto (fun k ↦ eLpNorm (f k - g) 2 ν) atTop (𝓝 0) := by
    have hup : Tendsto (fun k ↦ ENNReal.ofReal (√(∫ x, (f k x - g x) ^ 2 ∂ν))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto 0).comp h)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun _ ↦ zero_le) fun k ↦ ?_
    refine PDE.eLpNorm_two_le_of_integral_le (hm k) (integral_nonneg fun x ↦ sq_nonneg _) ?_ ?_
    · simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using hi k
    · simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs, le_refl]
  exact (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hL).exists_seq_tendsto_ae

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M]

include n in
/-- The extension by `0` of a bounded Lipschitz function vanishing on `Ω \ C`, `C ⊆ Ω` compact,
is Lipschitz with compact support in `Ω`. -/
theorem lipschitzWith_indicator {Ω : Set M} (hΩ : IsOpen Ω) {u : M → ℝ} {L B : ℝ≥0}
    (hu : LipschitzWith L u) (hub : ∀ y, |u y| ≤ B) {C : Set M} (hC : IsCompact C)
    (hCΩ : C ⊆ Ω) (hz : ∀ y ∈ Ω, y ∉ C → u y = 0) :
    (∃ L' : ℝ≥0, LipschitzWith L' (Ω.indicator u)) ∧ HasCompactSupport (Ω.indicator u) ∧
      tsupport (Ω.indicator u) ⊆ Ω := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  obtain ⟨V', hV'o, hCV', hV'Ω, hV'c⟩ := exists_open_between_and_isCompact_closure hC hΩ hCΩ
  obtain ⟨θ, hθ1, hθ0, hθI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, 𝔼 n)
    (n := ⊤) hC.isClosed (hCV'.trans_eq hV'o.interior_eq.symm)
  have hθs : tsupport θ ⊆ closure V' := closure_mono fun y hy ↦ by
    by_contra h; exact hy (hθ0 y h)
  have hθc : HasCompactSupport θ := hV'c.of_isClosed_subset (isClosed_tsupport _) hθs
  obtain ⟨Kθ, hKθ⟩ := exists_lipschitzWith_of_contMDiff θ.contMDiff hθc
  have heq : Ω.indicator u = fun y ↦ θ y * u y := funext fun y ↦ by
    by_cases hyΩ : y ∈ Ω
    · rw [indicator_of_mem hyΩ]
      by_cases hyC : y ∈ C
      · rw [hθ1.self_of_nhdsSet y hyC, one_mul]
      · rw [hz y hyΩ hyC, mul_zero]
    · rw [indicator_of_notMem hyΩ, hθ0 y fun h ↦ hyΩ (hV'Ω (subset_closure h)), zero_mul]
  rw [heq]
  refine ⟨⟨_, lipschitzWith_mul_of_abs_le hKθ hu (A := 1) (B := B)
      (fun y ↦ by rw [abs_of_nonneg (hθI y).1]; exact_mod_cast (hθI y).2) hub⟩,
    hV'c.of_isClosed_subset (isClosed_tsupport _)
      ((tsupport_mul_subset_left (f := θ) (g := u)).trans hθs),
    (tsupport_mul_subset_left (f := θ) (g := u)).trans (hθs.trans hV'Ω)⟩

/-- The test functions of the weak maximum principle: `1_Ω G(φ + K - δ)`. -/
def wmpTest (Ω : Set M) (φ K : M → ℝ) (δ : ℝ) : M → ℝ :=
  Ω.indicator fun y ↦ Real.smoothTransition (φ y + K y - δ)

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [EMetricSpace M] in
theorem wmpTest_mem_Icc (Ω : Set M) (φ K : M → ℝ) (δ : ℝ) (y : M) :
    wmpTest Ω φ K δ y ∈ Icc (0 : ℝ) 1 := by
  unfold wmpTest
  by_cases hy : y ∈ Ω
  · rw [indicator_of_mem hy]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · rw [indicator_of_notMem hy]; exact ⟨le_rfl, zero_le_one⟩

/-- `1_Ω G(φ + K - δ)` is a Lipschitz test function with compact support in `Ω` when `φ` is a
test function on `Ω`, `K` is Lipschitz with `K ≤ 0` on `∂Ω`, and `δ > 0`. -/
theorem lipschitzWith_wmpTest {Ω : Set M} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    {φ K : M → ℝ} (hφ : PDE.IsTestFnOn (𝔼 n) Ω φ) {L : ℝ≥0} (hK : LipschitzWith L K)
    (hKb : ∀ y ∈ frontier Ω, K y ≤ 0) {δ : ℝ} (hδ : 0 < δ) :
    (∃ L' : ℝ≥0, LipschitzWith L' (wmpTest Ω φ K δ)) ∧ HasCompactSupport (wmpTest Ω φ K δ) ∧
      tsupport (wmpTest Ω φ K δ) ⊆ Ω := by
  obtain ⟨B, -, -, hBL⟩ := exists_bound_deriv_smoothTransition
  obtain ⟨Lφ, hLφ⟩ := exists_lipschitzWith_of_contMDiff hφ.1 hφ.2.1
  have hw : LipschitzWith (Lφ + L + 0) fun y ↦ φ y + K y - δ :=
    (hLφ.add hK).sub (LipschitzWith.const δ)
  set N : Set M := (tsupport φ)ᶜ ∩ {y | K y < δ} with hN
  have hNo : IsOpen N :=
    (isClosed_tsupport φ).isOpen_compl.inter (isOpen_lt hK.continuous continuous_const)
  have hCΩ : closure Ω \ N ⊆ Ω := by
    rintro y ⟨hy, hyN⟩
    by_contra hyΩ
    have hfr : y ∈ frontier Ω := by rw [hΩ.frontier_eq]; exact ⟨hy, hyΩ⟩
    exact hyN ⟨fun h ↦ hyΩ (hφ.2.2 h), lt_of_le_of_lt (hKb y hfr) hδ⟩
  refine lipschitzWith_indicator (n := n) hΩ (hBL.comp hw) (B := 1) (fun y ↦ ?_) (hΩc.diff hNo) hCΩ
    fun y hyΩ hyC ↦ ?_
  · rw [abs_of_nonneg (Real.smoothTransition.nonneg _), NNReal.coe_one]
    exact Real.smoothTransition.le_one _
  · have hyN : y ∈ N := by
      by_contra h; exact hyC ⟨subset_closure hyΩ, h⟩
    refine Real.smoothTransition.zero_of_nonpos ?_
    rw [image_eq_zero_of_notMem_tsupport hyN.1]
    linarith [show K y < δ from hyN.2]

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- Gradient of the test function at points of `Ω` where `K` is differentiable. -/
theorem rgrad_wmpTest {Ω : Set M} (hΩ : IsOpen Ω) {φ K : M → ℝ} (hφ : CMDiff ∞ φ) {δ : ℝ}
    {y : M} (hy : y ∈ Ω) (hKy : MDiffAt K y) :
    rgrad (E := 𝔼 n) (wmpTest Ω φ K δ) y =
      deriv Real.smoothTransition (φ y + K y - δ) •
        (rgrad (E := 𝔼 n) φ y + rgrad (E := 𝔼 n) K y) := by
  have hφy : MDiffAt φ y := (hφ y).mdifferentiableAt (by simp)
  have he : wmpTest Ω φ K δ =ᶠ[𝓝 y] fun z ↦ Real.smoothTransition (φ z + K z - δ) := by
    filter_upwards [hΩ.mem_nhds hy] with z hz
    exact indicator_of_mem hz _
  have hwd : MDiffAt (fun z ↦ φ z + K z - δ) y := (hφy.add hKy).sub mdifferentiableAt_const
  rw [rgrad_congr_of_eventuallyEq he,
    rgrad_comp ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _) hwd]
  congr 1
  have h1 := PDE.rgrad_sub (E := 𝔼 n) (f := fun z ↦ φ z + K z) (g := fun _ ↦ δ) (hφy.add hKy)
    mdifferentiableAt_const
  have h2 := PDE.rgrad_add (E := 𝔼 n) hφy hKy
  have h3 : rgrad (E := 𝔼 n) (fun _ : M ↦ δ) y = 0 := by
    rw [rgrad, mvfderiv_const, map_zero]
  simp only [Pi.sub_def, Pi.add_def] at h1 h2
  rw [h1, h3, sub_zero, h2]

end IntermediateCurvature
