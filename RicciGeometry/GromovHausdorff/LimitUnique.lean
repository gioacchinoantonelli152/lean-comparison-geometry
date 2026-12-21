module

public import IntermediateCurvature.Metric.Gromov
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Uniqueness of pointed limits of proper metric spaces

The step "`d_pGH(B_R(x), B_R((0,z))) = 0` for every `R`, hence `X ≅ ℝ × Z`" of the proof of
Theorem 16.2 (lecture notes p. 96) is formalized as a rigidity statement for the
strong diagonal convergence `IntermediateCurvature.PointedConverges`:

* `exists_isometryEquiv_of_pointedConverges` — if the constant sequence `(X, a)` converges
  (`PointedConverges`) to `(W, b)`, with `X` and `W` proper metric spaces, then there is an
  isometric equivalence `e : X ≃ᵢ W` with `e a = b`.

Proof: along a diagonal subsequence the approximations converge on a countable dense subset of
`X` (Tychonoff on a product of compact balls); they are then Cauchy at every point, the pointwise
limit is distance preserving, and it is onto by Bolzano–Weierstrass in `X`.

Also: `properSpace_withLp_prod` — the `ℓ²` product of two proper spaces is proper.
-/

@[expose] public section

open Set Metric Filter
open scoped Topology

noncomputable section

universe u v

namespace RicciGeometry

open IntermediateCurvature

/-- A real sequence within `e j → 0` of `c` (eventually) converges to `c`. -/
theorem tendsto_of_abs_sub_le {u e : ℕ → ℝ} {c : ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ j in atTop, |u j - c| ≤ e j) : Tendsto u atTop (𝓝 c) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
    (h.mono fun j hj ↦ by rwa [Real.dist_eq]) he

/-- The `ℓ²` product of two proper metric spaces is proper. -/
theorem properSpace_withLp_prod (A : Type u) (B : Type v) [MetricSpace A] [MetricSpace B]
    [ProperSpace A] [ProperSpace B] : ProperSpace (WithLp 2 (A × B)) := by
  refine ⟨fun p r ↦ ?_⟩
  have hK : IsCompact (WithLp.toLp 2 '' (closedBall p.fst r ×ˢ closedBall p.snd r)) :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image
      (WithLp.prod_continuous_toLp 2 A B)
  refine hK.of_isClosed_subset isClosed_closedBall fun q hq ↦ ?_
  rw [mem_closedBall] at hq
  refine ⟨WithLp.ofLp q, ⟨?_, ?_⟩, by simp⟩
  · exact mem_closedBall.2 ((dist_fst_le_withLp_two q p).trans hq)
  · exact mem_closedBall.2 ((dist_snd_le_withLp_two q p).trans hq)

section Rigidity

variable {X : Type u} {W : Type v} [MetricSpace X] [MetricSpace W]

/-- Eventual properties of the approximations of a constant sequence. -/
theorem PointedConverges.eventually_const {a : X} {b : W}
    {T ε : ℕ → ℝ} {f : ℕ → X → W} (hT : Tendsto T atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (hf : ∀ᶠ i in atTop, IsPointedApprox (f i) a b (T i) (ε i)) (R η : ℝ) (hη : 0 < η) :
    ∀ᶠ i in atTop, IsPointedApprox (f i) a b (T i) (ε i) ∧ R ≤ T i ∧ ε i ≤ η :=
  hf.and ((hT.eventually_ge_atTop R).and (hε.eventually (ge_mem_nhds hη)))

/-- **Uniqueness of pointed limits (rigidity of a constant sequence).** If the constant sequence
`(X, a)` converges to `(W, b)` in the strong diagonal sense (`PointedConverges`), with `X`, `W`
proper metric spaces, then there is an isometric equivalence `e : X ≃ᵢ W` with `e a = b`. -/
theorem exists_isometryEquiv_of_pointedConverges [ProperSpace X] [ProperSpace W] {a : X} {b : W}
    (h : PointedConverges (Z := fun _ : ℕ ↦ X) (fun _ ↦ a) b) : ∃ e : X ≃ᵢ W, e a = b := by
  classical
  obtain ⟨T₀, ε₀, f₀, hT₀, hε₀, hf₀⟩ := h
  -- a countable dense subset of `X`
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense X
  have : Countable D := hDc.to_subtype
  -- truncated values on `D`, lying in a compact product
  set r : D → ℝ := fun s ↦ dist (s : X) a + 1 with hr
  let g : ℕ → D → W := fun i s ↦ if f₀ i s ∈ closedBall b (r s) then f₀ i s else b
  have hgK : ∀ i, g i ∈ Set.pi univ fun s ↦ closedBall b (r s) := by
    intro i s _
    by_cases hs : f₀ i s ∈ closedBall b (r s)
    · have hs' : dist (f₀ i s) b ≤ r s := hs
      have e : g i s = f₀ i s := by simp [g, hs']
      rw [e]; exact hs
    · have hs' : ¬ dist (f₀ i s) b ≤ r s := hs
      have e : g i s = b := by simp [g, hs']
      rw [e]; exact mem_closedBall_self (by positivity)
  obtain ⟨L, -, φ, hφ, hlim⟩ :=
    (isCompact_univ_pi fun s ↦ isCompact_closedBall b (r s)).tendsto_subseq hgK
  -- the subsequence
  set T : ℕ → ℝ := fun j ↦ T₀ (φ j)
  set ε : ℕ → ℝ := fun j ↦ ε₀ (φ j)
  set f : ℕ → X → W := fun j ↦ f₀ (φ j)
  have hT : Tendsto T atTop atTop := hT₀.comp hφ.tendsto_atTop
  have hε : Tendsto ε atTop (𝓝 0) := hε₀.comp hφ.tendsto_atTop
  have hf : ∀ᶠ j in atTop, IsPointedApprox (f j) a b (T j) (ε j) := hφ.tendsto_atTop.eventually hf₀
  have hev := PointedConverges.eventually_const hT hε hf
  -- distance bounds for good indices
  have hfd : ∀ {j : ℕ} {x y : X} {R η : ℝ},
      (IsPointedApprox (f j) a b (T j) (ε j) ∧ R ≤ T j ∧ ε j ≤ η) →
      dist x a ≤ R → dist y a ≤ R → |dist (f j x) (f j y) - dist x y| ≤ ε j := by
    rintro j x y R η ⟨hj, hRT, -⟩ hx hy
    exact hj.distortion x (mem_closedBall.2 (hx.trans hRT)) y (mem_closedBall.2 (hy.trans hRT))
  -- convergence on `D`
  have hD : ∀ s : D, Tendsto (fun j ↦ f j s) atTop (𝓝 (L s)) := by
    intro s
    have h1 : Tendsto (fun j ↦ g (φ j) s) atTop (𝓝 (L s)) :=
      ((continuous_apply s).tendsto L).comp hlim
    refine h1.congr' ?_
    filter_upwards [hev (r s) 1 one_pos] with j hj
    have hrs : r s = dist (s : X) a + 1 := rfl
    have hmem : dist (f₀ (φ j) s) b ≤ r s := by
      have := hfd hj (x := s) (y := a) (by rw [hrs]; linarith) (by rw [hrs, dist_self]; positivity)
      rw [abs_le, hj.1.map_base] at this
      simp only [f] at this
      linarith [hj.2.2]
    simp [g, f, hmem]
  -- Cauchy at every point
  have hcauchy : ∀ x : X, CauchySeq fun j ↦ f j x := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨s, hsD, hxs⟩ := hDd.exists_dist_lt x (by positivity : 0 < δ / 4)
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.1 (hD ⟨s, hsD⟩).cauchySeq (δ / 4) (by positivity)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hev (dist x a + dist s a) (δ / 8) (by positivity))
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    have hm₁ := hN₂ m (le_of_max_le_right hm)
    have hn₁ := hN₂ n (le_of_max_le_right hn)
    have k1 := hfd hm₁ (x := x) (y := s) (by linarith [dist_nonneg (x := s) (y := a)])
      (by linarith [dist_nonneg (x := x) (y := a)])
    have k2 := hfd hn₁ (x := x) (y := s) (by linarith [dist_nonneg (x := s) (y := a)])
      (by linarith [dist_nonneg (x := x) (y := a)])
    have k3 := hN₁ m (le_of_max_le_left hm) n (le_of_max_le_left hn)
    rw [abs_le] at k1 k2
    have t := dist_triangle4 (f m x) (f m s) (f n s) (f n x)
    rw [dist_comm (f n s) (f n x)] at t
    simp only at k3
    linarith [hm₁.2.2, hn₁.2.2]
  have hlimx : ∀ x : X, ∃ y : W, Tendsto (fun j ↦ f j x) atTop (𝓝 y) :=
    fun x ↦ cauchySeq_tendsto_of_complete (hcauchy x)
  choose F hF using hlimx
  -- `F` preserves distances
  have hdist : ∀ x y : X, Tendsto (fun j ↦ dist (f j x) (f j y)) atTop (𝓝 (dist x y)) := by
    intro x y
    refine tendsto_of_abs_sub_le hε ?_
    filter_upwards [hev (dist x a + dist y a) 1 one_pos] with j hj
    exact hfd hj (by linarith [dist_nonneg (x := y) (y := a)])
      (by linarith [dist_nonneg (x := x) (y := a)])
  have hFi : Isometry F := Isometry.of_dist_eq fun x y ↦
    tendsto_nhds_unique ((hF x).dist (hF y)) (hdist x y)
  have hFa : F a = b := by
    refine tendsto_nhds_unique (hF a) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hf] with j hj
    exact hj.map_base.symm
  -- `F` is onto
  have hsurj : Function.Surjective F := by
    intro w
    have hA : ∀ j, ∃ x : X, (IsPointedApprox (f j) a b (T j) (ε j) ∧ dist w b + 1 ≤ T j ∧
        ε j ≤ 1) → dist x a ≤ dist w b + 2 ∧ dist (f j x) w ≤ ε j ∧ dist x a ≤ T j := by
      intro j
      by_cases hj : IsPointedApprox (f j) a b (T j) (ε j) ∧ dist w b + 1 ≤ T j ∧ ε j ≤ 1
      · obtain ⟨x, hx, hxw⟩ := hj.1.dense w (mem_closedBall.2 (by linarith [hj.2.1]))
        refine ⟨x, fun _ ↦ ⟨?_, hxw, mem_closedBall.1 hx⟩⟩
        have k := hj.1.distortion.dist_le hx
          (mem_closedBall_self (by linarith [hj.2.1, dist_nonneg (x := w) (y := b)]))
        rw [hj.1.map_base] at k
        linarith [dist_triangle (f j x) w b, hj.2.2]
      · exact ⟨a, fun h' ↦ absurd h' hj⟩
    choose A hA using hA
    have hgood := hev (dist w b + 1) 1 one_pos
    have hAb : ∃ᶠ j in atTop, A j ∈ closedBall a (dist w b + 2) :=
      (hgood.mono fun j hj ↦ mem_closedBall.2 (hA j hj).1).frequently
    obtain ⟨x, -, ψ, hψ, hAψ⟩ := tendsto_subseq_of_frequently_bounded isBounded_closedBall hAb
    refine ⟨x, ?_⟩
    -- `f (ψ k) (A (ψ k))` tends both to `w` and to `F x`
    have hgoodψ := hψ.tendsto_atTop.eventually
      (hev (dist w b + dist x a + 3) 1 one_pos)
    have hεψ : Tendsto (fun k ↦ ε (ψ k)) atTop (𝓝 0) := hε.comp hψ.tendsto_atTop
    have h1 : Tendsto (fun k ↦ f (ψ k) (A (ψ k))) atTop (𝓝 w) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hεψ
      filter_upwards [hgoodψ] with k hk
      exact (hA (ψ k) ⟨hk.1, by linarith [hk.2.1, dist_nonneg (x := x) (y := a)], hk.2.2⟩).2.1
    have hxA : Tendsto (fun k ↦ dist (A (ψ k)) x) atTop (𝓝 0) :=
      (tendsto_iff_dist_tendsto_zero).1 hAψ
    have hFx : Tendsto (fun k ↦ dist (f (ψ k) x) (F x)) atTop (𝓝 0) :=
      (tendsto_iff_dist_tendsto_zero).1 ((hF x).comp hψ.tendsto_atTop)
    have h2 : Tendsto (fun k ↦ f (ψ k) (A (ψ k))) atTop (𝓝 (F x)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hsum : Tendsto (fun k ↦ dist (A (ψ k)) x + ε (ψ k) + dist (f (ψ k) x) (F x)) atTop
          (𝓝 0) := by simpa using (hxA.add hεψ).add hFx
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hsum
      filter_upwards [hgoodψ] with k hk
      have hAk := hA (ψ k) ⟨hk.1, by linarith [hk.2.1, dist_nonneg (x := x) (y := a)], hk.2.2⟩
      have k1 := hfd hk (x := A (ψ k)) (y := x)
        (by linarith [hAk.1, dist_nonneg (x := x) (y := a)])
        (by linarith [dist_nonneg (x := w) (y := b)])
      rw [abs_le] at k1
      linarith [dist_triangle (f (ψ k) (A (ψ k))) (f (ψ k) x) (F x)]
    exact tendsto_nhds_unique h2 h1
  exact ⟨{ toEquiv := Equiv.ofBijective F ⟨hFi.injective, hsurj⟩, isometry_toFun := hFi }, hFa⟩

end Rigidity

end RicciGeometry
