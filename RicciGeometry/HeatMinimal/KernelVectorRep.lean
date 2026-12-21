module

public import RicciGeometry.HeatMinimal.KernelVectorBound

/-!
# Smooth representatives and kernel vectors

* `hm_glue_local`: local smooth representatives glue to a smooth representative on `U`;
* `hmSG_smoothRep`: `P_s g` has a representative smooth on `U` (`s > 0`);
* `hmSGRep E s g`: a chosen smooth representative; linear in `g` on `U`;
* `hmSGRep_localBound`: the domain-uniform local `C^m` bound for the chosen representative;
* `hmKer E s x ∈ L²(U)`: the Riesz vector of `g ↦ (P_s g)~(x)` (zero off `U` or for `s ≤ 0`),
  with `⟪hmKer E s x, g⟫ = hmSGRep E s g x` (`hmKer_inner`).
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Manifold Bundle Filter Metric Function
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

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
  {hμ : IsRiemannianVolume n M μ} {U : Set M}

/-- Local smooth representatives glue to a smooth representative on `U`. -/
theorem hm_glue_local [SigmaCompactSpace M] (hμ : IsRiemannianVolume n M μ) (hU : IsOpen U)
    {F : M → ℝ}
    (h : ∀ z ∈ U, ∃ N : Set M, IsOpen N ∧ z ∈ N ∧ ∃ f : M → ℝ,
      ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f N ∧ ∀ᵐ w ∂μ, w ∈ N → f w = F w) :
    ∃ u : M → ℝ, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u U ∧ u =ᵐ[μ.restrict U] F := by
  classical
  choose! N hNo hzN f hf hae using h
  have := isOpenPosMeasure_of_isRiemannianVolume hμ
  have hover : ∀ z ∈ U, ∀ z' ∈ U, EqOn (f z) (f z') (N z ∩ N z') := fun z hz z' hz' ↦ by
    refine Measure.eqOn_open_of_ae_eq (μ := μ) ?_ ((hNo z hz).inter (hNo z' hz'))
      ((hf z hz).continuousOn.mono inter_subset_left)
      ((hf z' hz').continuousOn.mono inter_subset_right)
    refine (ae_restrict_iff' ((hNo z hz).inter (hNo z' hz')).measurableSet).2 ?_
    filter_upwards [hae z hz, hae z' hz'] with w h1 h2 hw
    rw [h1 hw.1, h2 hw.2]
  refine ⟨fun w ↦ f w w, fun z hz ↦ ?_, ?_⟩
  · refine (((hf z hz).contMDiffAt ((hNo z hz).mem_nhds (hzN z hz))).congr_of_eventuallyEq
      ?_).contMDiffWithinAt
    filter_upwards [((hNo z hz).inter hU).mem_nhds ⟨hzN z hz, hz⟩] with w hw
    exact hover w hw.2 z hz ⟨hzN w hw.2, hw.1⟩
  · rw [Filter.EventuallyEq, ae_restrict_iff' hU.measurableSet]
    refine ae_of_forall_nhds (U := U) (P := fun x ↦ f x x = F x) fun z hz ↦
      ⟨N z, (hNo z hz).mem_nhds (hzN z hz), ?_⟩
    filter_upwards [hae z hz] with x hx hxN hxU
    rw [hover x hxU z hz ⟨hzN x hxU, hxN⟩]
    exact hx hxN

/-- A closed ball around the chart image of `z ∈ U` inside `chartΩ z U`. -/
theorem hm_exists_ball (hU : IsOpen U) {z : M} (hz : z ∈ U) :
    ∃ r > 0, closedBall (extChartAt 𝓘(ℝ, 𝔼 n) z z) r ⊆ chartΩ (n := n) z U := by
  have hmem : extChartAt 𝓘(ℝ, 𝔼 n) z z ∈ chartΩ (n := n) z U :=
    mem_chartΩ_of_mem ⟨hz, mem_extChartAt_source z⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (isOpen_chartΩ (n := n) z hU) _ hmem
  exact ⟨r / 2, by positivity, (closedBall_subset_ball (half_lt_self hr)).trans hsub⟩

variable {hU : IsOpen U}

/-- Local smooth representative of `P_s g` around `z ∈ U`. -/
theorem hm_local_rep (E : HmEig hμ hU) {s : ℝ} (hs : 0 < s) (g : HmL2 μ U) {z : M} (hz : z ∈ U) :
    ∃ N : Set M, IsOpen N ∧ z ∈ N ∧ ∃ f : M → ℝ,
      ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f N ∧ ∀ᵐ w ∂μ, w ∈ N → f w = ⇑(hmSG E.b E.hl s g) w := by
  obtain ⟨r, hr, hrΩ⟩ := hm_exists_ball (n := n) hU hz
  have hKT : closedBall (extChartAt 𝓘(ℝ, 𝔼 n) z z) r ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) z).target :=
    hrΩ.trans inter_subset_left
  have hρ : 0 < r / 2 := by positivity
  have hρε : r / 2 < r := half_lt_self hr
  have hall : ∀ m : ℕ, ∃ f : (𝔼 n) → ℝ, ContDiff ℝ m f ∧
      ∀ᵐ y, y ∈ ball (extChartAt 𝓘(ℝ, 𝔼 n) z z) (r / 2) →
        f y = (⇑(hmSG E.b E.hl s g)) ((extChartAt 𝓘(ℝ, 𝔼 n) z).symm y) := fun m ↦ by
    obtain ⟨C, _, hC⟩ := hmSG_localBound hμ z hρ hρε hKT hs m
    obtain ⟨f, hf, hae, _⟩ := hC U hU E hrΩ g _ EventuallyEq.rfl
    exact ⟨f, hf, hae⟩
  choose f hf hae using hall
  have heq : ∀ m, EqOn (f m) (f 0) (ball (extChartAt 𝓘(ℝ, 𝔼 n) z z) (r / 2)) := fun m ↦ by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_ball
      (hf m).continuous.continuousOn (hf 0).continuous.continuousOn
    refine (ae_restrict_iff' measurableSet_ball).2 ?_
    filter_upwards [hae m, hae 0] with y h1 h2 hy
    rw [h1 hy, h2 hy]
  have hsm : ContDiffOn ℝ ∞ (f 0) (ball (extChartAt 𝓘(ℝ, 𝔼 n) z z) (r / 2)) :=
    contDiffOn_infty.2 fun m ↦ ((hf m).contDiffOn).congr fun y hy ↦ (heq m hy).symm
  refine ⟨(extChartAt 𝓘(ℝ, 𝔼 n) z).source ∩
      extChartAt 𝓘(ℝ, 𝔼 n) z ⁻¹' ball (extChartAt 𝓘(ℝ, 𝔼 n) z z) (r / 2),
    isOpen_extChartAt_preimage' z isOpen_ball, ⟨mem_extChartAt_source z, mem_ball_self hρ⟩,
    fun w ↦ f 0 (extChartAt 𝓘(ℝ, 𝔼 n) z w), ?_, ?_⟩
  · intro w hw
    have hws : w ∈ (chartAt (𝔼 n) z).source := by
      rw [← extChartAt_source (I := 𝓘(ℝ, 𝔼 n))]; exact hw.1
    exact ((hsm.contDiffAt (isOpen_ball.mem_nhds hw.2)).comp_contMDiffAt
      (contMDiffAt_extChartAt' hws)).contMDiffWithinAt
  · have h1 := ae_source_of_ae_chart hμ z
      (P := fun w ↦ w ∈ (extChartAt 𝓘(ℝ, 𝔼 n) z).source ∩
        extChartAt 𝓘(ℝ, 𝔼 n) z ⁻¹' ball (extChartAt 𝓘(ℝ, 𝔼 n) z z) (r / 2) →
        f 0 (extChartAt 𝓘(ℝ, 𝔼 n) z w) = ⇑(hmSG E.b E.hl s g) w) (by
      filter_upwards [hae 0] with y hy hyT hyN
      have h2 := hyN.2
      rw [mem_preimage, (extChartAt 𝓘(ℝ, 𝔼 n) z).right_inv hyT] at h2
      rw [(extChartAt 𝓘(ℝ, 𝔼 n) z).right_inv hyT]
      exact hy h2)
    filter_upwards [h1] with w hw hwN using hw hwN.1 hwN

variable [SigmaCompactSpace M]

/-- **Smooth representative of `P_s g`.** -/
theorem hmSG_smoothRep (E : HmEig hμ hU) {s : ℝ} (hs : 0 < s) (g : HmL2 μ U) :
    ∃ u : M → ℝ, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u U ∧
      u =ᵐ[μ.restrict U] ⇑(hmSG E.b E.hl s g) :=
  hm_glue_local hμ hU fun _ hz ↦ hm_local_rep E hs g hz

/-- A chosen smooth representative of `P_s g` (and `0` for `s ≤ 0`). -/
def hmSGRep (E : HmEig hμ hU) (s : ℝ) (g : HmL2 μ U) : M → ℝ :=
  if hs : 0 < s then Classical.choose (hmSG_smoothRep E hs g) else 0

theorem hmSGRep_spec (E : HmEig hμ hU) {s : ℝ} (hs : 0 < s) (g : HmL2 μ U) :
    ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (hmSGRep E s g) U ∧
      hmSGRep E s g =ᵐ[μ.restrict U] ⇑(hmSG E.b E.hl s g) := by
  have := Classical.choose_spec (hmSG_smoothRep E hs g)
  simpa only [hmSGRep, hs, ↓reduceDIte] using this

/-- Continuous functions that agree a.e. on `U` agree on `U`. -/
theorem hm_eqOn_of_ae (hμ : IsRiemannianVolume n M μ) (hU : IsOpen U) {a b : M → ℝ}
    (ha : ContinuousOn a U) (hb : ContinuousOn b U) (h : a =ᵐ[μ.restrict U] b) : EqOn a b U := by
  have := isOpenPosMeasure_of_isRiemannianVolume hμ
  exact Measure.eqOn_open_of_ae_eq h hU ha hb

theorem hmSGRep_add (E : HmEig hμ hU) {s : ℝ} (hs : 0 < s) (g g' : HmL2 μ U) {x : M} (hx : x ∈ U) :
    hmSGRep E s (g + g') x = hmSGRep E s g x + hmSGRep E s g' x := by
  obtain ⟨h1, h2⟩ := hmSGRep_spec E hs g
  obtain ⟨h1', h2'⟩ := hmSGRep_spec E hs g'
  obtain ⟨h3, h4⟩ := hmSGRep_spec E hs (g + g')
  refine hm_eqOn_of_ae hμ hU h3.continuousOn (h1.add h1').continuousOn ?_ hx
  rw [map_add] at h4
  filter_upwards [h2, h2', h4, Lp.coeFn_add ((hmSG E.b E.hl s) g)
    ((hmSG E.b E.hl s) g')] with y a1 a2 a3 a4
  simp only [Pi.add_apply]
  rw [a3, a4, Pi.add_apply, a1, a2]

theorem hmSGRep_smul (E : HmEig hμ hU) {s : ℝ} (hs : 0 < s) (c : ℝ) (g : HmL2 μ U) {x : M}
    (hx : x ∈ U) : hmSGRep E s (c • g) x = c * hmSGRep E s g x := by
  obtain ⟨h1, h2⟩ := hmSGRep_spec E hs g
  obtain ⟨h3, h4⟩ := hmSGRep_spec E hs (c • g)
  refine hm_eqOn_of_ae hμ hU (b := fun x ↦ c * hmSGRep E s g x) h3.continuousOn
    (continuousOn_const.mul h1.continuousOn) ?_ hx
  rw [map_smul] at h4
  filter_upwards [h2, h4, Lp.coeFn_smul c ((hmSG E.b E.hl s) g)] with y a1 a3 a4
  show _ = c * _
  rw [a3, a4, Pi.smul_apply, smul_eq_mul, a1]

/-- The evaluation functional `g ↦ (P_s g)~(x)` for `x ∈ U`, as a linear map. -/
def hmEvalLin (E : HmEig hμ hU) {s : ℝ} (hs : 0 < s) {x : M} (hx : x ∈ U) :
    HmL2 μ U →ₗ[ℝ] ℝ where
  toFun g := hmSGRep E s g x
  map_add' g g' := hmSGRep_add E hs g g' hx
  map_smul' c g := hmSGRep_smul E hs c g hx

theorem hmEvalLin_apply (E : HmEig hμ hU) {s : ℝ} (hs : 0 < s) {x : M} (hx : x ∈ U)
    (g : HmL2 μ U) : hmEvalLin E hs hx g = hmSGRep E s g x := rfl

/-- **Domain-uniform local `C^m` bound for the chosen representative**: it coincides with the
`C^m` function `f` of `hmSG_localBound` on the open ball. -/
theorem hmSGRep_localBound (hμ : IsRiemannianVolume n M μ) (x₀ : M) {y₀ : 𝔼 n} {ε ρ : ℝ}
    (hρ : 0 < ρ) (hρε : ρ < ε) (hKT : closedBall y₀ ε ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    {s : ℝ} (hs : 0 < s) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Set M) (hU : IsOpen U) (E : HmEig hμ hU),
      closedBall y₀ ε ⊆ chartΩ (n := n) x₀ U → ∀ g : HmL2 μ U,
      ∃ f : (𝔼 n) → ℝ, ContDiff ℝ m f ∧
        (∀ y ∈ ball y₀ ρ, f y = hmSGRep E s g ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) ∧
        ∀ i ≤ m, ∀ y ∈ closedBall y₀ ρ, ‖iteratedFDeriv ℝ i f y‖ ≤ C * ‖g‖ := by
  obtain ⟨C, hC0, hC⟩ := hmSG_localBound hμ x₀ hρ hρε hKT hs m
  refine ⟨C, hC0, fun U hU E hKΩ g ↦ ?_⟩
  obtain ⟨hsm, hae⟩ := hmSGRep_spec E hs g
  obtain ⟨f, hf, hfae, hb⟩ := hC U hU E hKΩ g _ hae
  refine ⟨f, hf, fun y hy ↦ ?_, hb⟩
  have hBΩ : ball y₀ ρ ⊆ chartΩ (n := n) x₀ U :=
    (ball_subset_ball hρε.le).trans (ball_subset_closedBall.trans hKΩ)
  have hcomp : ContinuousOn (fun y ↦ hmSGRep E s g ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
      (ball y₀ ρ) :=
    hsm.continuousOn.comp ((continuousOn_extChartAt_symm x₀).mono (fun y hy ↦ (hBΩ hy).1))
      (fun y hy ↦ (hBΩ hy).2)
  have := isOpenPosMeasure_of_isRiemannianVolume hμ
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_ball hf.continuous.continuousOn hcomp hy
  exact (ae_restrict_iff' measurableSet_ball).2 hfae

end RicciGeometry
