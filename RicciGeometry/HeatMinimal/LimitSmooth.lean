module

public import RicciGeometry.HeatMinimal.LimitSmoothAux

/-!
# The minimal heat kernel: smoothness and the heat equation

Fields `smooth` and `heat` of `IsHeatKernel` for `minHeatKer hμ Ω`:

* `hmLim_chart_data`: around `((x, y), t)`, `t > 0`, take closed chart balls `closedBall (Ψ₁⁻¹ x) ε₁`,
  `closedBall (Ψ₂⁻¹ y) ε₂` inside the chart targets and `k₀` such that `Ω k₀` contains their preimages;
  on the ball of radius `r = min (ε₁/2, ε₂/2, t/2)` around the chart point the chart readings of
  `p_{Ω (j + k₀)}` are `C^∞`, have `C^m` bounds uniform in `j` (`hmHeatKer_chart_triple_bound`) and
  converge pointwise to the chart reading of `minHeatKer` (`minHeatKer_tendsto`);
* `minHeatKer_smooth`: by `contDiffOn_of_tendsto_of_bounded` the chart reading of
  `minHeatKer` is `C^∞` there, and the chart criterion `hm_contMDiffAt_of_chart_triple` gives joint
  smoothness;
* `minHeatKer_heat`: `∂ₜ p_k(x, y, t) = Δ p_k(·, y, t)(x)` (`hmHeatKer_heat`); the time derivatives
  converge (locally uniform convergence of the derivatives), and so do both terms of the chart
  formula `rlap_eq_chart` for the Laplacian (applied to the slices and to their gradients,
  `hm_gradient_tendsto`); the identity passes to the limit.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Manifold Bundle Filter Metric Function
open scoped ENNReal NNReal Manifold ContDiff Topology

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

/-- A kernel `K` read in the charts at `x` and `y` (and the time variable). -/
def hmChartKer (K : M → M → ℝ → ℝ) (x y : M) (q : ((𝔼 n) × (𝔼 n)) × ℝ) : ℝ :=
  K ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm q.1.1) ((extChartAt 𝓘(ℝ, 𝔼 n) y).symm q.1.2) q.2

theorem hmChartKer_slice (K : M → M → ℝ → ℝ) (x y : M) (t : ℝ) :
    (fun z ↦ K z y t) ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x).symm =
      fun v ↦ hmChartKer K x y ((v, extChartAt 𝓘(ℝ, 𝔼 n) y y), t) := by
  funext v
  simp only [comp_apply, hmChartKer, extChartAt_to_inv]

theorem hmChartKer_time (K : M → M → ℝ → ℝ) (x y : M) :
    (fun s ↦ K x y s) = hmChartKer K x y ∘
      fun s ↦ ((extChartAt 𝓘(ℝ, 𝔼 n) x x, extChartAt 𝓘(ℝ, 𝔼 n) y y), s) := by
  funext s
  simp only [comp_apply, hmChartKer, extChartAt_to_inv]

/-- The chart formula of the Laplacian at `x` (`rlap_eq_chart`), applied to a chart reading `W`. -/
def hmChartLap (x : M) (W : (𝔼 n) → ℝ) : ℝ :=
  trCLM n ((chartQ x (extChartAt 𝓘(ℝ, 𝔼 n) x x)).comp
    (fderiv ℝ (gradient W) (extChartAt 𝓘(ℝ, 𝔼 n) x x))) +
  chartLin x (extChartAt 𝓘(ℝ, 𝔼 n) x x) (gradient W (extChartAt 𝓘(ℝ, 𝔼 n) x x))

/-- The chart formula is continuous in the gradient and its derivative at the chart point. -/
theorem hmChartLap_tendsto (x : M) {w : ℕ → (𝔼 n) → ℝ} {W : (𝔼 n) → ℝ}
    (h1 : Tendsto (fun j ↦ gradient (w j) (extChartAt 𝓘(ℝ, 𝔼 n) x x)) atTop
      (𝓝 (gradient W (extChartAt 𝓘(ℝ, 𝔼 n) x x))))
    (h2 : Tendsto (fun j ↦ fderiv ℝ (gradient (w j)) (extChartAt 𝓘(ℝ, 𝔼 n) x x)) atTop
      (𝓝 (fderiv ℝ (gradient W) (extChartAt 𝓘(ℝ, 𝔼 n) x x)))) :
    Tendsto (fun j ↦ hmChartLap x (w j)) atTop (𝓝 (hmChartLap x W)) := by
  have hv₀ := mem_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x
  unfold hmChartLap
  refine Tendsto.add ?_ ?_
  · exact ((trCLM n).continuous.tendsto _).comp
      (((continuous_const.clm_comp continuous_id).tendsto _).comp h2)
  · rw [← chartLinL_apply x hv₀]
    exact (((chartLinL x hv₀).continuous.tendsto _).comp h1).congr
      fun j ↦ chartLinL_apply x hv₀ _

theorem hm_rlap_eq_chartLap (x : M) {g : M → ℝ} (hg : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ g x) :
    rlap (𝔼 n) g x = hmChartLap x (g ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x).symm) := by
  rw [rlap_eq_chart x (mem_extChartAt_source x) hg]
  rfl

variable [ConnectedSpace M] [SigmaCompactSpace M] {Ω : ℕ → Set M}

/-- **Chart data of the limit** at `((x, y), t)`, `t > 0`: the inputs of
`contDiffOn_of_tendsto_of_bounded` for the chart readings of `p_{Ω (j + k₀)}` on a ball around the
chart point. -/
theorem hmLim_chart_data (hμ : IsRiemannianVolume n M μ) (hΩ : IsHmExhaustion Ω) (x y : M) {t : ℝ}
    (ht : 0 < t) :
    ∃ r > 0, ∃ k₀ : ℕ, x ∈ Ω k₀ ∧ y ∈ Ω k₀ ∧
      (∀ j, ContDiffOn ℝ ∞ (hmChartKer (hmHeatKer hμ (Ω (j + k₀))) x y)
        (ball ((extChartAt 𝓘(ℝ, 𝔼 n) x x, extChartAt 𝓘(ℝ, 𝔼 n) y y), t) r)) ∧
      (∀ m, ∃ C, ∀ j, ∀ q ∈ ball ((extChartAt 𝓘(ℝ, 𝔼 n) x x, extChartAt 𝓘(ℝ, 𝔼 n) y y), t) r,
        ‖iteratedFDeriv ℝ m (hmChartKer (hmHeatKer hμ (Ω (j + k₀))) x y) q‖ ≤ C) ∧
      ∀ q ∈ ball ((extChartAt 𝓘(ℝ, 𝔼 n) x x, extChartAt 𝓘(ℝ, 𝔼 n) y y), t) r,
        Tendsto (fun j ↦ hmChartKer (hmHeatKer hμ (Ω (j + k₀))) x y q) atTop
          (𝓝 (hmChartKer (minHeatKer hμ Ω) x y q)) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := hm_exists_ball (n := n) (U := (univ : Set M)) isOpen_univ (mem_univ x)
  obtain ⟨ε₂, hε₂, h₂⟩ := hm_exists_ball (n := n) (U := (univ : Set M)) isOpen_univ (mem_univ y)
  have hT₁ : closedBall (extChartAt 𝓘(ℝ, 𝔼 n) x x) ε₁ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x).target :=
    h₁.trans inter_subset_left
  have hT₂ : closedBall (extChartAt 𝓘(ℝ, 𝔼 n) y y) ε₂ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) y).target :=
    h₂.trans inter_subset_left
  choose C hC using fun m ↦ hmHeatKer_chart_triple_bound hμ x y (half_pos hε₁)
    (half_lt_self hε₁) (half_pos hε₂) (half_lt_self hε₂) hT₁ hT₂ (half_pos ht) m
  obtain ⟨k₀, hk₀⟩ := hΩ.2 _ ((hm_isCompact_chart_preimage x hT₁).union
    (hm_isCompact_chart_preimage y hT₂))
  have hsub : ∀ j, ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm '' closedBall (extChartAt 𝓘(ℝ, 𝔼 n) x x) ε₁ ∪
      (extChartAt 𝓘(ℝ, 𝔼 n) y).symm '' closedBall (extChartAt 𝓘(ℝ, 𝔼 n) y y) ε₂) ⊆
        Ω (j + k₀) := fun j ↦ hk₀.trans (hΩ.monotone (Nat.le_add_left k₀ j))
  have hc₁ : ∀ j, closedBall (extChartAt 𝓘(ℝ, 𝔼 n) x x) ε₁ ⊆ chartΩ (n := n) x (Ω (j + k₀)) :=
    fun j ↦ hm_closedBall_subset_chartΩ x hT₁ (subset_union_left.trans (hsub j))
  have hc₂ : ∀ j, closedBall (extChartAt 𝓘(ℝ, 𝔼 n) y y) ε₂ ⊆ chartΩ (n := n) y (Ω (j + k₀)) :=
    fun j ↦ hm_closedBall_subset_chartΩ y hT₂ (subset_union_right.trans (hsub j))
  set r := min (min (ε₁ / 2) (ε₂ / 2)) (t / 2) with hr_def
  have hr : 0 < r := lt_min (lt_min (half_pos hε₁) (half_pos hε₂)) (half_pos ht)
  have hr₁ : r ≤ ε₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hr₂ : r ≤ ε₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hr₃ : r ≤ t / 2 := min_le_right _ _
  have hmem : ∀ q ∈ ball ((extChartAt 𝓘(ℝ, 𝔼 n) x x, extChartAt 𝓘(ℝ, 𝔼 n) y y), t) r,
      q ∈ (closedBall (extChartAt 𝓘(ℝ, 𝔼 n) x x) (ε₁ / 2) ×ˢ
        closedBall (extChartAt 𝓘(ℝ, 𝔼 n) y y) (ε₂ / 2)) ×ˢ Ici (t / 2) := by
    intro q hq
    rw [← ball_prod_same, ← ball_prod_same] at hq
    obtain ⟨⟨hq1, hq2⟩, hq3⟩ := hq
    refine ⟨⟨ball_subset_closedBall (ball_subset_ball hr₁ hq1),
      ball_subset_closedBall (ball_subset_ball hr₂ hq2)⟩, ?_⟩
    rw [mem_ball, Real.dist_eq] at hq3
    have := (abs_lt.1 hq3).1
    simp only [mem_Ici]
    linarith
  have hin : ∀ j, ∀ q ∈ ball ((extChartAt 𝓘(ℝ, 𝔼 n) x x, extChartAt 𝓘(ℝ, 𝔼 n) y y), t) r,
      q.1.1 ∈ chartΩ (n := n) x (Ω (j + k₀)) ∧ q.1.2 ∈ chartΩ (n := n) y (Ω (j + k₀)) ∧
        0 < q.2 := by
    intro j q hq
    obtain ⟨⟨hq1, hq2⟩, hq3⟩ := hmem q hq
    refine ⟨hc₁ j (closedBall_subset_closedBall (half_le_self hε₁.le) hq1),
      hc₂ j (closedBall_subset_closedBall (half_le_self hε₂.le) hq2), ?_⟩
    have : t / 2 ≤ q.2 := hq3
    linarith
  refine ⟨r, hr, k₀,
    hk₀ (Or.inl ⟨_, mem_closedBall_self hε₁.le, extChartAt_to_inv x⟩),
    hk₀ (Or.inr ⟨_, mem_closedBall_self hε₂.le, extChartAt_to_inv y⟩), ?_, ?_, ?_⟩
  · intro j q hq
    obtain ⟨h1, h2, h3⟩ := hin j q hq
    have hO : IsOpen ((Ω (j + k₀) ×ˢ Ω (j + k₀)) ×ˢ Ioi (0 : ℝ)) :=
      (((hΩ.1 _).1).prod (hΩ.1 _).1).prod isOpen_Ioi
    have hP : (((extChartAt 𝓘(ℝ, 𝔼 n) x).symm q.1.1, (extChartAt 𝓘(ℝ, 𝔼 n) y).symm q.1.2), q.2) ∈
        (Ω (j + k₀) ×ˢ Ω (j + k₀)) ×ˢ Ioi (0 : ℝ) := ⟨⟨h1.2, h2.2⟩, h3⟩
    have hF := (hmHeatKer_smooth hμ (hΩ.1 (j + k₀)).1 (hΩ.1 (j + k₀)).2.2.1).contMDiffAt
      (hO.mem_nhds hP)
    exact (hm_contDiffAt_chart_triple x y h1.1 h2.1 hF).contDiffWithinAt
  · intro m
    exact ⟨C m, fun j q hq ↦ hC m (Ω (j + k₀)) (hΩ.1 _).1 (hΩ.1 _).2.2.1 (hc₁ j) (hc₂ j) q
      (hmem q hq)⟩
  · intro q _
    exact (minHeatKer_tendsto hμ hΩ _ _ _).comp (tendsto_add_atTop_nat k₀)

/-- **Joint smoothness** of the minimal heat kernel (field `smooth` of `IsHeatKernel`). -/
theorem minHeatKer_smooth (hμ : IsRiemannianVolume n M μ) (hΩ : IsHmExhaustion Ω) :
    ContMDiffOn ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun q : (M × M) × ℝ ↦ minHeatKer hμ Ω q.1.1 q.1.2 q.2) (univ ×ˢ Ioi 0) := by
  rintro ⟨⟨x, y⟩, t⟩ ⟨-, ht⟩
  obtain ⟨r, hr, k₀, -, -, hf, hb, hlim⟩ := hmLim_chart_data hμ hΩ x y ht
  obtain ⟨hG, -, -⟩ := contDiffOn_of_tendsto_of_bounded hf hb hlim
  exact (hm_contMDiffAt_of_chart_triple (((x, y), t) : (M × M) × ℝ)
    (hG.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr)))).contMDiffWithinAt

/-- **Heat equation** for the minimal heat kernel (field `heat` of `IsHeatKernel`). -/
theorem minHeatKer_heat (hμ : IsRiemannianVolume n M μ) (hΩ : IsHmExhaustion Ω) :
    ∀ x y t, 0 < t →
      HasDerivAt (fun s ↦ minHeatKer hμ Ω x y s)
        (rlap (𝔼 n) (fun z ↦ minHeatKer hμ Ω z y t) x) t := by
  intro x y t ht
  obtain ⟨r, hr, k₀, hx, hy, hf, hb, hlim⟩ := hmLim_chart_data hμ hΩ x y ht
  obtain ⟨hG, hU, -⟩ := contDiffOn_of_tendsto_of_bounded hf hb hlim
  have hQ : ((extChartAt 𝓘(ℝ, 𝔼 n) x x, extChartAt 𝓘(ℝ, 𝔼 n) y y), t) ∈
      ball ((extChartAt 𝓘(ℝ, 𝔼 n) x x, extChartAt 𝓘(ℝ, 𝔼 n) y y), t) r := mem_ball_self hr
  -- time derivative of a kernel whose chart reading is smooth at the chart point
  have hdt : ∀ K : M → M → ℝ → ℝ, ContDiffAt ℝ ∞ (hmChartKer K x y)
      ((extChartAt 𝓘(ℝ, 𝔼 n) x x, extChartAt 𝓘(ℝ, 𝔼 n) y y), t) →
      HasDerivAt (fun s ↦ K x y s) (fderiv ℝ (hmChartKer K x y)
        ((extChartAt 𝓘(ℝ, 𝔼 n) x x, extChartAt 𝓘(ℝ, 𝔼 n) y y), t)
        ((0, 1) : ((𝔼 n) × (𝔼 n)) × ℝ)) t := by
    intro K hK
    have h2 : HasDerivAt (fun s : ℝ ↦
        (((extChartAt 𝓘(ℝ, 𝔼 n) x x, extChartAt 𝓘(ℝ, 𝔼 n) y y), s) : ((𝔼 n) × (𝔼 n)) × ℝ))
        ((0, 1) : ((𝔼 n) × (𝔼 n)) × ℝ) t :=
      (hasDerivAt_const t _).prodMk (hasDerivAt_id t)
    rw [hmChartKer_time (n := n) K x y]
    exact (hK.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t h2
  -- smoothness of a slice `z ↦ K z y t` at `x`
  have hsl : ∀ (K : M → M → ℝ → ℝ) (S : Set M), IsOpen S → x ∈ S → y ∈ S →
      ContMDiffOn ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
        (fun q : (M × M) × ℝ ↦ K q.1.1 q.1.2 q.2) ((S ×ˢ S) ×ˢ Ioi 0) →
      ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (fun z ↦ K z y t) x := by
    intro K S hS hxS hyS hK
    have hP : (((x, y), t) : (M × M) × ℝ) ∈ (S ×ˢ S) ×ˢ Ioi (0 : ℝ) := ⟨⟨hxS, hyS⟩, ht⟩
    have h1 := hK.contMDiffAt (((hS.prod hS).prod isOpen_Ioi).mem_nhds hP)
    have h2 : ContMDiffAt 𝓘(ℝ, 𝔼 n) ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) ∞
        (fun z : M ↦ (((z, y), t) : (M × M) × ℝ)) x :=
      (contMDiffAt_id.prodMk contMDiffAt_const).prodMk contMDiffAt_const
    exact h1.comp x h2
  -- the identity `∂ₜ p = Δ p` for the approximating kernels, in chart form
  have hj : ∀ j, fderiv ℝ (hmChartKer (hmHeatKer hμ (Ω (j + k₀))) x y)
      ((extChartAt 𝓘(ℝ, 𝔼 n) x x, extChartAt 𝓘(ℝ, 𝔼 n) y y), t)
      ((0, 1) : ((𝔼 n) × (𝔼 n)) × ℝ) =
        hmChartLap x (fun v ↦ hmChartKer (hmHeatKer hμ (Ω (j + k₀))) x y
          ((v, extChartAt 𝓘(ℝ, 𝔼 n) y y), t)) := by
    intro j
    have hxj : x ∈ Ω (j + k₀) := hΩ.monotone (Nat.le_add_left k₀ j) hx
    have hyj : y ∈ Ω (j + k₀) := hΩ.monotone (Nat.le_add_left k₀ j) hy
    have h1 := hmHeatKer_heat hμ (hΩ.1 (j + k₀)).1 (hΩ.1 (j + k₀)).2.2.1 hxj y ht
    rw [hm_rlap_eq_chartLap x (hsl _ _ (hΩ.1 _).1 hxj hyj
      (hmHeatKer_smooth hμ (hΩ.1 _).1 (hΩ.1 _).2.2.1)), hmChartKer_slice (n := n)] at h1
    exact (hdt _ ((hf j).contDiffAt (isOpen_ball.mem_nhds hQ))).unique h1
  -- convergence of the time derivatives
  have hT : Tendsto (fun j ↦ fderiv ℝ (hmChartKer (hmHeatKer hμ (Ω (j + k₀))) x y)
      ((extChartAt 𝓘(ℝ, 𝔼 n) x x, extChartAt 𝓘(ℝ, 𝔼 n) y y), t)
      ((0, 1) : ((𝔼 n) × (𝔼 n)) × ℝ)) atTop
      (𝓝 (fderiv ℝ (hmChartKer (minHeatKer hμ Ω) x y)
        ((extChartAt 𝓘(ℝ, 𝔼 n) x x, extChartAt 𝓘(ℝ, 𝔼 n) y y), t)
        ((0, 1) : ((𝔼 n) × (𝔼 n)) × ℝ))) :=
    ((continuous_eval_const ((0, 1) : ((𝔼 n) × (𝔼 n)) × ℝ)).tendsto _).comp
      (hm_tendsto_fderiv_of_iter1 ((hU 1).tendsto_at hQ))
  -- convergence of the chart Laplacians
  have hball : ∀ v ∈ ball (extChartAt 𝓘(ℝ, 𝔼 n) x x) r,
      ((v, extChartAt 𝓘(ℝ, 𝔼 n) y y), t) ∈
        ball ((extChartAt 𝓘(ℝ, 𝔼 n) x x, extChartAt 𝓘(ℝ, 𝔼 n) y y), t) r := by
    intro v hv
    rw [← ball_prod_same, ← ball_prod_same]
    exact ⟨⟨hv, mem_ball_self hr⟩, mem_ball_self hr⟩
  have haff : ContDiff ℝ ∞ (fun v : 𝔼 n ↦
      (((v, extChartAt 𝓘(ℝ, 𝔼 n) y y), t) : ((𝔼 n) × (𝔼 n)) × ℝ)) :=
    (contDiff_id.prodMk contDiff_const).prodMk contDiff_const
  obtain ⟨hg1, hg2⟩ := hm_gradient_tendsto
    (w := fun j v ↦ hmChartKer (hmHeatKer hμ (Ω (j + k₀))) x y
      ((v, extChartAt 𝓘(ℝ, 𝔼 n) y y), t))
    (W := fun v ↦ hmChartKer (minHeatKer hμ Ω) x y ((v, extChartAt 𝓘(ℝ, 𝔼 n) y y), t)) hr
    (fun j ↦ (hf j).comp haff.contDiffOn hball)
    (fun m ↦ by
      obtain ⟨C, hC⟩ := hb m
      exact ⟨C, fun j v hv ↦ hm_slice_iteratedFDeriv_le isOpen_ball (hf j) _ t m (hC j)
        (hball v hv)⟩)
    (fun v hv ↦ hlim _ (hball v hv))
  have hlim_eq := tendsto_nhds_unique hT
    ((hmChartLap_tendsto x hg1 hg2).congr fun j ↦ (hj j).symm)
  have hH := hdt _ (hG.contDiffAt (isOpen_ball.mem_nhds hQ))
  rw [hm_rlap_eq_chartLap x (hsl _ univ isOpen_univ (mem_univ x) (mem_univ y)
    ((minHeatKer_smooth hμ hΩ).mono fun q hq ↦ ⟨trivial, hq.2⟩)), hmChartKer_slice, ← hlim_eq]
  exact hH

end RicciGeometry
