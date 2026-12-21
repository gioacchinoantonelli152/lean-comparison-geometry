module

public import RicciGeometry.Cone.ConeLimit
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Limits of equi-Lipschitz maps along a pointed GH convergent sequence

Lecture notes, p. 110 (proof of Theorem 17.1): "Passing to subsequences, Ascoli–Arzelà and Gromov
precompactness give `(M_j, p_j) → (X, x)` and a `1`-Lipschitz function `u_∞`". This file proves
the Arzelà–Ascoli step for maps `U j : X j → ℝᵏ` which are `L`-Lipschitz on `B_8(x_j)` with
`U j (x j) = 0`, along a sequence converging by approximations (`GHApproxSeq`, the unpacked form of
`PointedGHCloseConverges`):

* `GHApproxSeq.exists_lift`, `GHApproxSeq.tendsto_dist` — lifts of limit points and convergence
  of their distances;
* **`GHApproxSeq.exists_limit_map`** — after passing to a subsequence there is `u : Y → ℝᵏ` such
  that `U j (s j) → u(w)` along every further subsequence and every lift `s` of every
  `w ∈ B_8(y)` (Tychonoff on a countable dense set, then Cauchy at every point).
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped Topology

universe u v

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {X : ℕ → Type u} [∀ j, MetricSpace (X j)] {x : ∀ j, X j} {Y : Type v} [MetricSpace Y]
  {y : Y} {T ε : ℕ → ℝ} {f : ∀ j, X j → Y}

/-- Pointed GH convergence by approximations, unpacked (`PointedGHCloseConverges`). -/
structure GHApproxSeq (x : ∀ j, X j) (y : Y) (T ε : ℕ → ℝ) (f : ∀ j, X j → Y) : Prop where
  hT : Tendsto T atTop atTop
  hε : Tendsto ε atTop (𝓝 0)
  hev : ∀ᶠ j in atTop, dist (f j (x j)) y ≤ ε j ∧ DistortionLE (f j) (closedBall (x j) (T j)) (ε j) ∧
    ∀ w ∈ closedBall y (T j - ε j), ∃ a ∈ closedBall (x j) (T j), dist (f j a) w ≤ ε j

namespace GHApproxSeq

variable (G : GHApproxSeq x y T ε f)
include G

theorem comp {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    GHApproxSeq (X := fun j ↦ X (σ j)) (fun j ↦ x (σ j)) y (T ∘ σ) (ε ∘ σ) (fun j ↦ f (σ j)) :=
  ⟨G.hT.comp hσ.tendsto_atTop, G.hε.comp hσ.tendsto_atTop, hσ.tendsto_atTop.eventually G.hev⟩

theorem exists_lift (w : Y) : ∃ s : ∀ j, X j, (∀ᶠ j in atTop, s j ∈ closedBall (x j) (T j)) ∧
    Tendsto (fun j ↦ dist (f j (s j)) w) atTop (𝓝 0) := by
  obtain ⟨s, hs⟩ := exists_isLift G.hT G.hε (G.hev.mono fun j hj ↦ hj.2.2) w
  exact ⟨s, hs.mono fun j hj ↦ hj.1,
    squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) (hs.mono fun j hj ↦ hj.2) G.hε⟩

theorem base_mem : ∀ᶠ j in atTop, x j ∈ closedBall (x j) (T j) :=
  (G.hT.eventually (eventually_ge_atTop 0)).mono fun _ hj ↦ mem_closedBall_self hj

theorem tendsto_base : Tendsto (fun j ↦ dist (f j (x j)) y) atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) (G.hev.mono fun _ hj ↦ hj.1) G.hε

/-- Distances of lifts converge to the distance of the limit points. -/
theorem tendsto_dist {s s' : ∀ j, X j} {w w' : Y}
    (hs : ∀ᶠ j in atTop, s j ∈ closedBall (x j) (T j))
    (hs' : ∀ᶠ j in atTop, s' j ∈ closedBall (x j) (T j))
    (hw : Tendsto (fun j ↦ dist (f j (s j)) w) atTop (𝓝 0))
    (hw' : Tendsto (fun j ↦ dist (f j (s' j)) w') atTop (𝓝 0)) :
    Tendsto (fun j ↦ dist (s j) (s' j)) atTop (𝓝 (dist w w')) := by
  refine tendsto_of_abs_sub_le (e := fun j ↦ ε j + dist (f j (s j)) w + dist (f j (s' j)) w')
    (by simpa using (G.hε.add hw).add hw') ?_
  filter_upwards [G.hev, hs, hs'] with j hj h1 h2
  have k1 := hj.2.1 _ h1 _ h2
  have k2 : |dist (f j (s j)) (f j (s' j)) - dist w w'| ≤
      dist (f j (s j)) w + dist (f j (s' j)) w' := by
    have := dist_dist_dist_le (f j (s j)) (f j (s' j)) w w'
    rwa [Real.dist_eq] at this
  calc |dist (s j) (s' j) - dist w w'|
      ≤ |dist (f j (s j)) (f j (s' j)) - dist (s j) (s' j)| +
          |dist (f j (s j)) (f j (s' j)) - dist w w'| := by
        rw [abs_sub_comm (dist (f j (s j)) (f j (s' j))) (dist (s j) (s' j))]
        exact abs_sub_le _ _ _
    _ ≤ ε j + (dist (f j (s j)) w + dist (f j (s' j)) w') := add_le_add k1 k2
    _ = _ := by ring

theorem tendsto_dist_base {s : ∀ j, X j} {w : Y}
    (hs : ∀ᶠ j in atTop, s j ∈ closedBall (x j) (T j))
    (hw : Tendsto (fun j ↦ dist (f j (s j)) w) atTop (𝓝 0)) :
    Tendsto (fun j ↦ dist (x j) (s j)) atTop (𝓝 (dist y w)) :=
  G.tendsto_dist G.base_mem hs G.tendsto_base hw

theorem eventually_mem_of_dist_lt {s : ∀ j, X j} {R : ℝ}
    (h : ∀ᶠ j in atTop, dist (x j) (s j) < R) : ∀ᶠ j in atTop, s j ∈ closedBall (x j) (T j) := by
  filter_upwards [h, G.hT.eventually (eventually_ge_atTop R)] with j h1 h2
  rw [mem_closedBall, dist_comm]
  linarith

/-- Comparison of `L`-Lipschitz maps along two lifts. -/
theorem eventually_norm_sub_le {k : ℕ} (U : ∀ j, X j → 𝔼 k) {L : ℝ} (hL : 0 ≤ L)
    (hUL : ∀ j a b, dist (x j) a < 8 → dist (x j) b < 8 → ‖U j a - U j b‖ ≤ L * dist a b)
    {s s' : ∀ j, X j} {w w' : Y}
    (hs : ∀ᶠ j in atTop, dist (x j) (s j) < 8) (hs' : ∀ᶠ j in atTop, dist (x j) (s' j) < 8)
    (hw : Tendsto (fun j ↦ dist (f j (s j)) w) atTop (𝓝 0))
    (hw' : Tendsto (fun j ↦ dist (f j (s' j)) w') atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ‖U j (s j) - U j (s' j)‖ ≤ L * (dist w w' + δ) := by
  have ht := G.tendsto_dist (G.eventually_mem_of_dist_lt hs) (G.eventually_mem_of_dist_lt hs') hw hw'
  filter_upwards [hs, hs', ht.eventually (ge_mem_nhds (show dist w w' < dist w w' + δ by linarith))]
    with j h1 h2 h3
  exact (hUL j _ _ h1 h2).trans (mul_le_mul_of_nonneg_left h3 hL)

end GHApproxSeq

theorem cauchySeq_of_forall_eventually {E : Type*} [PseudoMetricSpace E] {a : ℕ → E}
    (h : ∀ η > 0, ∃ c : E, ∀ᶠ j in atTop, dist (a j) c < η / 2) : CauchySeq a := by
  rw [Metric.cauchySeq_iff]
  intro η hη
  obtain ⟨c, hc⟩ := h η hη
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have := dist_triangle_right (a m) (a n) c
  linarith [hN m hm, hN n hn]

/-- **Arzelà–Ascoli along a pointed GH convergent sequence.** -/
theorem GHApproxSeq.exists_limit_map [ProperSpace Y] (G : GHApproxSeq x y T ε f) {k : ℕ}
    (U : ∀ j, X j → 𝔼 k) {L : ℝ} (hL : 0 ≤ L)
    (hUL : ∀ j a b, dist (x j) a < 8 → dist (x j) b < 8 → ‖U j a - U j b‖ ≤ L * dist a b)
    (hU0 : ∀ j, U j (x j) = 0) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ u : Y → 𝔼 k, ∀ w, dist y w < 8 → ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ s : ∀ j, X (ψ (σ j)), (∀ᶠ j in atTop, dist (x (ψ (σ j))) (s j) < 8) →
        Tendsto (fun j ↦ dist (f (ψ (σ j)) (s j)) w) atTop (𝓝 0) →
        Tendsto (fun j ↦ U (ψ (σ j)) (s j)) atTop (𝓝 (u w)) := by
  classical
  -- canonical lifts
  choose sl hsl1 hsl2 using G.exists_lift
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense Y
  have : Countable D := hDc.to_subtype
  set r : D → ℝ := fun d ↦ L * (dist y (d : Y) + 1) with hr
  let g : ℕ → D → 𝔼 k := fun j d ↦
    if ‖U j (sl d j)‖ ≤ r d then U j (sl d j) else 0
  have hgK : ∀ j, g j ∈ Set.pi univ fun d ↦ closedBall (0 : 𝔼 k) (r d) := by
    intro j d _
    rw [mem_closedBall, dist_zero_right]
    by_cases h : ‖U j (sl d j)‖ ≤ r d
    · simp only [g, h, ↓reduceIte]
    · simp only [g, h, ↓reduceIte, norm_zero]
      have : 0 ≤ r d := by simp only [hr]; positivity
      exact this
  obtain ⟨Lim, -, ψ, hψ, hlim⟩ :=
    (isCompact_univ_pi fun d ↦ isCompact_closedBall (0 : 𝔼 k) (r d)).tendsto_subseq hgK
  -- convergence at points of `D ∩ B_8(y)`
  have hD : ∀ d : D, dist y (d : Y) < 8 →
      Tendsto (fun j ↦ U (ψ j) (sl d (ψ j))) atTop (𝓝 (Lim d)) := by
    intro d hd
    have h1 : Tendsto (fun j ↦ g (ψ j) d) atTop (𝓝 (Lim d)) :=
      ((continuous_apply d).tendsto Lim).comp hlim
    refine h1.congr' ?_
    have ht := (G.tendsto_dist_base (hsl1 d) (hsl2 d)).comp hψ.tendsto_atTop
    filter_upwards [ht.eventually (gt_mem_nhds (show dist y (d : Y) < min 8 (dist y d + 1) from
      lt_min hd (by linarith)))] with j hj
    have hj8 : dist (x (ψ j)) (sl d (ψ j)) < 8 := lt_of_lt_of_le hj (min_le_left _ _)
    have hj1 : dist (x (ψ j)) (sl d (ψ j)) < dist y d + 1 := lt_of_lt_of_le hj (min_le_right _ _)
    have hb : ‖U (ψ j) (sl d (ψ j))‖ ≤ r d := by
      have := hUL (ψ j) _ _ hj8 (by rw [dist_self]; norm_num)
      rw [hU0, sub_zero] at this
      refine this.trans ?_
      simp only [hr]
      exact mul_le_mul_of_nonneg_left (by rw [dist_comm]; linarith) hL
    simp only [g, hb, ↓reduceIte]
  -- the canonical lifts along `ψ ∘ σ`
  have hcan : ∀ w, dist y w < 8 → ∀ σ : ℕ → ℕ, StrictMono σ →
      (∀ᶠ j in atTop, dist (x (ψ (σ j))) (sl w (ψ (σ j))) < 8) ∧
      Tendsto (fun j ↦ dist (f (ψ (σ j)) (sl w (ψ (σ j)))) w) atTop (𝓝 0) := by
    intro w hw σ hσ
    have hρ : StrictMono (ψ ∘ σ) := hψ.comp hσ
    have h2 := (hsl2 w).comp hρ.tendsto_atTop
    have h1 := hρ.tendsto_atTop.eventually (hsl1 w)
    have ht := (G.comp hρ).tendsto_dist_base h1 h2
    exact ⟨ht.eventually (gt_mem_nhds hw), h2⟩
  -- Cauchy along every subsequence and every lift
  have hcauchy : ∀ w, dist y w < 8 → ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ s : ∀ j, X (ψ (σ j)), (∀ᶠ j in atTop, dist (x (ψ (σ j))) (s j) < 8) →
        Tendsto (fun j ↦ dist (f (ψ (σ j)) (s j)) w) atTop (𝓝 0) →
        CauchySeq (fun j ↦ U (ψ (σ j)) (s j)) := by
    intro w hw σ hσ s hs hsw
    have hρ : StrictMono (ψ ∘ σ) := hψ.comp hσ
    refine cauchySeq_of_forall_eventually fun η hη ↦ ?_
    set τ := min ((8 - dist y w) / 2) (η / (8 * (L + 1))) with hτ
    have hτ0 : 0 < τ := lt_min (by linarith) (by positivity)
    obtain ⟨d, hdD, hwd⟩ := hDd.exists_dist_lt w hτ0
    have hyd : dist y d < 8 := by
      have := dist_triangle y w d
      have := min_le_left ((8 - dist y w) / 2) (η / (8 * (L + 1)))
      linarith
    have hcd := hcan d hyd σ hσ
    have hcmp := (G.comp hρ).eventually_norm_sub_le (fun j ↦ U (ψ (σ j))) hL
      (fun j a b ↦ hUL (ψ (σ j)) a b) hs hcd.1 hsw hcd.2 hτ0
    have hDl := (hD ⟨d, hdD⟩ hyd).comp hσ.tendsto_atTop
    refine ⟨Lim ⟨d, hdD⟩, ?_⟩
    filter_upwards [hcmp, hDl.eventually (Metric.ball_mem_nhds _ (show 0 < η / 4 by positivity))]
      with j h1 h2
    have hτη : L * (dist w d + τ) < η / 4 := by
      have e1 : τ ≤ η / (8 * (L + 1)) := min_le_right _ _
      have e2 : L * (dist w d + τ) ≤ L * (2 * (η / (8 * (L + 1)))) :=
        mul_le_mul_of_nonneg_left (by linarith) hL
      have e3 : L * (2 * (η / (8 * (L + 1)))) < η / 4 := by
        rw [show L * (2 * (η / (8 * (L + 1)))) = η / 4 * (L / (L + 1)) by field_simp; ring]
        have : L / (L + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
        nlinarith
      linarith
    have := dist_triangle (U (ψ (σ j)) (s j)) (U (ψ (σ j)) (sl d (ψ (σ j)))) (Lim ⟨d, hdD⟩)
    rw [← dist_eq_norm] at h1
    simp only [Function.comp_apply] at h2
    linarith
  -- the limit map
  let u : Y → 𝔼 k := fun w ↦ if hw : dist y w < 8 then
    limUnder atTop (fun j ↦ U (ψ j) (sl w (ψ j))) else 0
  have hu : ∀ w (hw : dist y w < 8),
      Tendsto (fun j ↦ U (ψ j) (sl w (ψ j))) atTop (𝓝 (u w)) := by
    intro w hw
    have hc := hcan w hw id strictMono_id
    have hC := hcauchy w hw id strictMono_id (fun j ↦ sl w (ψ j)) hc.1 hc.2
    simp only [u, hw, ↓reduceDIte]
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hC)
  refine ⟨ψ, hψ, u, fun w hw σ hσ s hs hsw ↦ ?_⟩
  have hρ : StrictMono (ψ ∘ σ) := hψ.comp hσ
  have hc := hcan w hw σ hσ
  have hcan' : Tendsto (fun j ↦ U (ψ (σ j)) (sl w (ψ (σ j)))) atTop (𝓝 (u w)) :=
    (hu w hw).comp hσ.tendsto_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero] at hcan' ⊢
  have hdiff : Tendsto (fun j ↦ ‖U (ψ (σ j)) (s j) - U (ψ (σ j)) (sl w (ψ (σ j)))‖) atTop
      (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    have hcmp := (G.comp hρ).eventually_norm_sub_le (fun j ↦ U (ψ (σ j))) hL
      (fun j a b ↦ hUL (ψ (σ j)) a b) hs hc.1 hsw hc.2 (show 0 < η / (2 * (L + 1)) by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hcmp
    refine ⟨N, fun j hj ↦ ?_⟩
    have h1 := hN j hj
    rw [dist_self, zero_add] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have : L * (η / (2 * (L + 1))) < η := by
      rw [show L * (η / (2 * (L + 1))) = η * (L / (2 * (L + 1))) by field_simp]
      have : L / (2 * (L + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
      nlinarith
    linarith
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) (by simpa using hdiff.add hcan')
  have := norm_sub_le_norm_sub_add_norm_sub (U (ψ (σ j)) (s j)) (U (ψ (σ j)) (sl w (ψ (σ j))))
    (u w)
  exact this

end RicciGeometry
