module

public import RicciGeometry.Analysis.RellichL2
public import IntermediateCurvature.PDE.ChartTransfer2
public import IntermediateCurvature.PDE.Sobolev
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

/-!
# Chart covers of a compact set and chart pieces

* `HmCover n M s`: finitely many chart balls `closedBall (ctr i) (rad i) ⊆ (extChartAt (pt i)).target`
  and smooth `chi i ≥ 0` with `∑ chi i = 1` on `s` and `tsupport (chi i)` inside the chart image of the
  open ball (`exists_hmCover`: for a compact `s`, on a σ-compact manifold);
* `hmLift (n := n) x₀ h`: the Euclidean function `y ↦ h (Ψ y)` (`Ψ = (extChartAt x₀).symm`), zero off the target;
* chart comparison with constants independent of `h`: `exists_integral_hmLift_sq_le`,
  `exists_integral_fderiv_hmLift_sq_le` (Euclidean norms bounded by the Riemannian ones) and
  `exists_integral_sq_le_hmLift` (the converse, from the volume formula).
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Manifold Bundle Filter Metric
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable (n : ℕ) (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]

/-- A finite chart-ball cover of `s` with a smooth partition of unity on `s`. -/
structure HmCover (s : Set M) where
  /-- number of charts -/
  N : ℕ
  /-- chart base points -/
  pt : Fin N → M
  /-- centres of the balls in the chart targets -/
  ctr : Fin N → 𝔼 n
  /-- radii -/
  rad : Fin N → ℝ
  rad_pos : ∀ i, 0 < rad i
  closedBall_subset : ∀ i, closedBall (ctr i) (rad i) ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) (pt i)).target
  /-- the partition of unity on `s` -/
  chi : Fin N → M → ℝ
  contMDiff_chi : ∀ i, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (chi i)
  chi_nonneg : ∀ i z, 0 ≤ chi i z
  sum_chi : ∀ z ∈ s, ∑ i, chi i z = 1
  tsupport_chi : ∀ i, tsupport (chi i) ⊆
    (extChartAt 𝓘(ℝ, 𝔼 n) (pt i)).symm '' ball (ctr i) (rad i)

variable {n M}

namespace HmCover

variable {s : Set M} (P : HmCover n M s)

theorem hmBall_subset (i : Fin P.N) :
    ball (P.ctr i) (P.rad i) ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).target :=
  ball_subset_closedBall.trans (P.closedBall_subset i)

theorem hmChi_le_one (i : Fin P.N) {z : M} (hz : z ∈ s) : P.chi i z ≤ 1 := by
  rw [← P.sum_chi z hz]
  exact Finset.single_le_sum (f := fun j ↦ P.chi j z) (fun j _ ↦ P.chi_nonneg j z)
    (Finset.mem_univ i)

end HmCover

/-- **Existence of a chart cover** of a compact set (σ-compact `M` for the smooth partition). -/
theorem exists_hmCover [SigmaCompactSpace M] {s : Set M} (hs : IsCompact s) :
    Nonempty (HmCover n M s) := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have hr : ∀ x : M, ∃ r : ℝ, 0 < r ∧
      ball (extChartAt 𝓘(ℝ, 𝔼 n) x x) (2 * r) ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x).target := by
    intro x
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x) _
      (mem_extChartAt_target x)
    exact ⟨ε / 2, by positivity, by rw [show 2 * (ε / 2) = ε by ring]; simpa using hsub⟩
  choose r hr0 hrt using hr
  set Uo : M → Set M := fun x ↦ (extChartAt 𝓘(ℝ, 𝔼 n) x).source ∩
    extChartAt 𝓘(ℝ, 𝔼 n) x ⁻¹' ball (extChartAt 𝓘(ℝ, 𝔼 n) x x) (r x) with hUo
  have hUoo : ∀ x, IsOpen (Uo x) := fun x ↦
    (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) isOpen_ball
  have hxU : ∀ x, x ∈ Uo x := fun x ↦ ⟨mem_extChartAt_source x, mem_ball_self (hr0 x)⟩
  obtain ⟨t, -, ht⟩ := hs.elim_nhds_subcover Uo (fun x _ ↦ (hUoo x).mem_nhds (hxU x))
  let e := t.equivFin
  let pt : Fin t.card → M := fun i ↦ (e.symm i).1
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, 𝔼 n) hs.isClosed
    (fun i : Fin t.card ↦ Uo (pt i)) (fun i ↦ hUoo _) (by
      intro z hz
      obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (ht hz)
      exact mem_iUnion.2 ⟨e ⟨x, hxt⟩, by simpa [pt] using hzx⟩)
  refine ⟨⟨t.card, pt, fun i ↦ extChartAt 𝓘(ℝ, 𝔼 n) (pt i) (pt i), fun i ↦ r (pt i),
    fun i ↦ hr0 _, fun i ↦ ?_, fun i ↦ ρ i, fun i ↦ (ρ i).contMDiff, fun i z ↦ ρ.nonneg i z,
    fun z hz ↦ ?_, fun i ↦ ?_⟩⟩
  · exact (closedBall_subset_ball (by linarith [hr0 (pt i)])).trans (hrt (pt i))
  · have := ρ.sum_eq_one hz
    rwa [finsum_eq_sum_of_fintype] at this
  · refine (hρ i).trans ?_
    rintro z ⟨hz1, hz2⟩
    exact ⟨_, hz2, (extChartAt 𝓘(ℝ, 𝔼 n) (pt i)).left_inv hz1⟩

/-! ### Chart pieces -/

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- A function on `M` read in the chart of `x₀`, extended by `0` off the chart target. -/
def hmLift (x₀ : M) (h : M → ℝ) : (𝔼 n) → ℝ :=
  Set.indicator (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target fun y ↦ h ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)

/-- `h` is supported in the chart image of the ball `ball c r`. -/
def HmSuppIn (x₀ : M) (c : 𝔼 n) (r : ℝ) (h : M → ℝ) : Prop :=
  ∀ z, h z ≠ 0 → z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm '' ball c r

section Lift

variable {x₀ : M} {c : 𝔼 n} {r : ℝ} {h : M → ℝ}

theorem hmLift_eq_zero (hb : ball c r ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    (hh : HmSuppIn x₀ c r h) {y : 𝔼 n} (hy : y ∉ ball c r) : hmLift (n := n) x₀ h y = 0 := by
  unfold hmLift
  by_cases hT : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target
  · rw [indicator_of_mem hT]
    by_contra hne
    obtain ⟨y', hy', hyy⟩ := hh _ hne
    have := (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm.injOn (hb hy') hT hyy
    exact hy (this ▸ hy')
  · exact indicator_of_notMem hT _

theorem hmLift_apply {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    hmLift (n := n) x₀ h y = h ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) := by
  unfold hmLift; rw [indicator_of_mem hy]

theorem contDiff_hmLift (hb : closedBall c r ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    (hh : HmSuppIn x₀ c r h) (hsm : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h) :
    ContDiff ℝ ∞ (hmLift (n := n) x₀ h) := by
  have hTo : IsOpen (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := isOpen_extChartAt_target x₀
  have hF := contDiffOn_comp_extChartAt_symm hsm x₀
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hK : y ∈ closedBall c r
  · have hyT := hb hK
    refine ((hF y hyT).contDiffAt (hTo.mem_nhds hyT)).congr_of_eventuallyEq ?_
    filter_upwards [hTo.mem_nhds hyT] with y' hy'
    exact indicator_of_mem hy' _
  · have : hmLift (n := n) x₀ h =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hK] with y' hy'
      exact hmLift_eq_zero (ball_subset_closedBall.trans hb) hh
        fun h' ↦ hy' (ball_subset_closedBall h')
    exact contDiffAt_const.congr_of_eventuallyEq this

/-- The Euclidean `L²` norm of the lift is controlled by the `L²(μ)` norm. -/
theorem exists_integral_hmLift_sq_le (hμ : IsRiemannianVolume n M μ)
    (hb : closedBall c r ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : M → ℝ, HmSuppIn x₀ c r h → ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h →
      HasCompactSupport h → ∫ y, hmLift (n := n) x₀ h y ^ 2 ≤ C * ∫ z, h z ^ 2 ∂μ := by
  obtain ⟨d, hd0, hd⟩ := exists_sqrt_det_lower x₀ (isCompact_closedBall c r) hb
  refine ⟨d⁻¹, by positivity, fun h hh hsm hcs ↦ ?_⟩
  have h1 := chart_integral_sq_le hμ x₀ (isCompact_closedBall c r) hb hd hsm hcs
  have h2 : ∫ y, hmLift (n := n) x₀ h y ^ 2 = ∫ y in closedBall c r, ‖h ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)‖ ^ 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall c r)]
    · refine setIntegral_congr_fun measurableSet_closedBall fun y hy ↦ ?_
      simp only [hmLift_apply (hb hy), Real.norm_eq_abs, sq_abs]
    · intro y hy
      rw [hmLift_eq_zero (ball_subset_closedBall.trans hb) hh
        fun h' ↦ hy (ball_subset_closedBall h')]
      simp
  rw [h2, inv_mul_eq_div, le_div_iff₀ hd0, mul_comm]
  exact h1

theorem fderiv_hmLift_eq_zero (hb : closedBall c r ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    (hh : HmSuppIn x₀ c r h) {y : 𝔼 n} (hy : y ∉ closedBall c r) :
    fderiv ℝ (hmLift (n := n) x₀ h) y = 0 := by
  have : hmLift (n := n) x₀ h =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with y' hy'
    exact hmLift_eq_zero (ball_subset_closedBall.trans hb) hh
      fun h' ↦ hy' (ball_subset_closedBall h')
  rw [this.fderiv_eq]; simp

/-- The Euclidean gradient energy of the lift is controlled by the Riemannian one. -/
theorem exists_integral_fderiv_hmLift_sq_le (hμ : IsRiemannianVolume n M μ)
    (hb : closedBall c r ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : M → ℝ, HmSuppIn x₀ c r h → ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h →
      HasCompactSupport h →
      ∫ y, ‖fderiv ℝ (hmLift (n := n) x₀ h) y‖ ^ 2 ≤ C * ∫ z, ‖rgrad (E := 𝔼 n) h z‖ ^ 2 ∂μ := by
  have hK := isCompact_closedBall c r
  obtain ⟨d, hd0, hd⟩ := exists_sqrt_det_lower x₀ hK hb
  obtain ⟨c₀, hc0, hc⟩ := exists_elliptic_chartQ x₀ hK hb
  have hTo := isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x₀
  refine ⟨(d * c₀)⁻¹, by positivity, fun h hh hsm hcs ↦ ?_⟩
  have h1 := chart_integral_grad_sq_le hμ x₀ hK hb hd0.le hd hc hsm hcs
  have h2 : ∫ y, ‖fderiv ℝ (hmLift (n := n) x₀ h) y‖ ^ 2 =
      ∫ y in closedBall c r, ‖gradient (h ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y‖ ^ 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall c r)]
    · refine setIntegral_congr_fun measurableSet_closedBall fun y hy ↦ ?_
      have hev : hmLift (n := n) x₀ h =ᶠ[𝓝 y] h ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm := by
        filter_upwards [hTo.mem_nhds (hb hy)] with y' hy'
        exact hmLift_apply hy'
      rw [hev.fderiv_eq]
      have : ‖gradient (h ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y‖ =
          ‖fderiv ℝ (h ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y‖ :=
        LinearIsometryEquiv.norm_map _ _
      rw [this]
    · intro y hy
      rw [fderiv_hmLift_eq_zero hb hh hy]; simp
  rw [h2, inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < d * c₀)]
  rw [integral_const_mul] at h1
  calc _ = d * (c₀ * ∫ y in closedBall c r, ‖gradient (h ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y‖ ^ 2) := by
        ring
    _ ≤ _ := h1

/-- The converse comparison, from the volume formula in the chart. -/
theorem exists_integral_sq_le_hmLift (hμ : IsRiemannianVolume n M μ)
    (hb : closedBall c r ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ h : M → ℝ, HmSuppIn x₀ c r h → ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h →
      ∫ z, h z ^ 2 ∂μ ≤ D * ∫ y, hmLift (n := n) x₀ h y ^ 2 := by
  have hK := isCompact_closedBall c r
  have hTo := isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x₀
  have hcdet : ContinuousOn (fun y ↦ √(chartGram x₀ y).det) (closedBall c r) :=
    (contDiffOn_sqrt_det_chartGram (n := n) (M := M) x₀).continuousOn.mono hb
  obtain ⟨D0, hD0⟩ := hK.bddAbove_image hcdet
  refine ⟨max D0 0, le_max_right _ _, fun h hh hsm ↦ ?_⟩
  have hsrc : ∀ z ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source, h z ^ 2 = 0 := by
    intro z hz
    by_contra hne
    obtain ⟨y, hy, rfl⟩ := hh z (fun h0 ↦ hne (by rw [h0]; norm_num))
    exact hz ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target (hb (ball_subset_closedBall hy)))
  have hch := integral_eq_chart hμ x₀ (h := fun z ↦ h z ^ 2) (hsm.continuous.pow 2).measurable hsrc
  have hcont : ContinuousOn (fun y ↦ h ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) ^ 2) (closedBall c r) :=
    (hsm.continuous.comp_continuousOn ((continuousOn_extChartAt_symm x₀).mono hb)).pow 2
  have h3 : ∫ y in (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target, √(chartGram x₀ y).det *
        h ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) ^ 2 =
      ∫ y in closedBall c r, √(chartGram x₀ y).det * h ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) ^ 2 := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hTo.measurableSet hb fun y hy ↦ ?_
    obtain ⟨hyT, hyK⟩ := hy
    have : h ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) = 0 := by
      by_contra hne
      obtain ⟨y', hy', hyy⟩ := hh _ hne
      have := (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm.injOn (hb (ball_subset_closedBall hy')) hyT hyy
      exact hyK (this ▸ ball_subset_closedBall hy')
    rw [this, zero_pow two_ne_zero, mul_zero]
  have h4 : ∫ y in closedBall c r, √(chartGram x₀ y).det * h ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) ^ 2
      ≤ ∫ y in closedBall c r, max D0 0 * h ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) ^ 2 := by
    refine setIntegral_mono_on ((hcdet.mul hcont).integrableOn_compact hK)
      ((continuousOn_const.mul hcont).integrableOn_compact hK) measurableSet_closedBall
      fun y hy ↦ ?_
    exact mul_le_mul_of_nonneg_right ((hD0 ⟨y, hy, rfl⟩).trans (le_max_left _ _)) (sq_nonneg _)
  have h5 : ∫ y, hmLift (n := n) x₀ h y ^ 2 = ∫ y in closedBall c r, h ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) ^ 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall c r)]
    · refine setIntegral_congr_fun measurableSet_closedBall fun y hy ↦ ?_
      simp only [hmLift_apply (hb hy)]
    · intro y hy
      rw [hmLift_eq_zero (ball_subset_closedBall.trans hb) hh
        fun h' ↦ hy (ball_subset_closedBall h')]
      simp
  rw [h5, ← integral_const_mul]
  exact hch.trans_le (h3.le.trans h4)

end Lift

end RicciGeometry
