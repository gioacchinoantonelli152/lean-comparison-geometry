module

public import IntermediateCurvature.Metric.GHApprox

/-!
# Covering numbers for Theorem 16.2

Two covering lemmas used to apply Gromov precompactness to the residual factors `Z i` of the
splittings in the proof of Theorem 16.2:

* `exists_uniform_cover_of_eventually` — covering bounds of the balls `B̄_R(z i)` that hold for all
  large `i` (depending on `R`, `θ`) give bounds for all `i`, because each `B̄_R(z i)` of a proper
  space has finite covers.
* `subset_cover_of_isPointedApprox` — if `F` is a pointed `e`-approximation
  `B̄_T(q) → B̄_T((v₀, z)) ⊂ V × Z` (`ℓ²`), then a cover of `B̄_{R+1}(q)` by `θ/2`-balls with centres
  `c` gives a cover of `B̄_R(z)` by the `θ`-balls with centres `(F c).2`.
-/

@[expose] public section

open Set Metric Filter

noncomputable section

universe u

namespace RicciGeometry

open IntermediateCurvature

/-- **Eventually uniform covering bounds are uniform.** -/
theorem exists_uniform_cover_of_eventually {Z : ℕ → Type u} [∀ i, PseudoMetricSpace (Z i)]
    [∀ i, ProperSpace (Z i)] (z : ∀ i, Z i)
    (h : ∀ R θ : ℝ, 0 < R → 0 < θ → ∃ N : ℕ, ∀ᶠ i in atTop, ∃ s : Finset (Z i), s.card ≤ N ∧
      closedBall (z i) R ⊆ ⋃ w ∈ s, closedBall w θ) :
    ∃ N : ℝ → ℝ → ℕ, ∀ i (R θ : ℝ), 0 < R → 0 < θ → ∃ s : Finset (Z i), s.card ≤ N R θ ∧
      closedBall (z i) R ⊆ ⋃ w ∈ s, closedBall w θ := by
  classical
  have h1 : ∀ R θ : ℝ, ∃ N i₀ : ℕ, 0 < R → 0 < θ → ∀ i ≥ i₀, ∃ s : Finset (Z i), s.card ≤ N ∧
      closedBall (z i) R ⊆ ⋃ w ∈ s, closedBall w θ := by
    intro R θ
    by_cases hRθ : 0 < R ∧ 0 < θ
    · obtain ⟨N, hN⟩ := h R θ hRθ.1 hRθ.2
      obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 hN
      exact ⟨N, i₀, fun _ _ ↦ hi₀⟩
    · exact ⟨0, 0, fun hR hθ ↦ absurd ⟨hR, hθ⟩ hRθ⟩
  choose N i₀ hN using h1
  have h2 : ∀ i (R θ : ℝ), ∃ c : ℕ, 0 < θ → ∃ s : Finset (Z i), s.card ≤ c ∧
      closedBall (z i) R ⊆ ⋃ w ∈ s, closedBall w θ := by
    intro i R θ
    by_cases hθ : 0 < θ
    · obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (z i) R) hθ
      refine ⟨ht.toFinset.card, fun _ ↦ ⟨ht.toFinset, le_rfl, fun y hy ↦ ?_⟩⟩
      obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.1 (hcov hy)
      exact mem_iUnion₂.2 ⟨w, ht.mem_toFinset.2 hw, ball_subset_closedBall hyw⟩
    · exact ⟨0, fun h' ↦ absurd h' hθ⟩
  choose c hc using h2
  refine ⟨fun R θ ↦ max (N R θ) ((Finset.range (i₀ R θ)).sup fun i ↦ c i R θ),
    fun i R θ hR hθ ↦ ?_⟩
  by_cases hi : i₀ R θ ≤ i
  · obtain ⟨s, hs, hcov⟩ := hN R θ hR hθ i hi
    exact ⟨s, hs.trans (le_max_left _ _), hcov⟩
  · obtain ⟨s, hs, hcov⟩ := hc i R θ hθ
    refine ⟨s, hs.trans ((Finset.le_sup (f := fun i ↦ c i R θ)
      (Finset.mem_range.2 (not_le.1 hi))).trans (le_max_right _ _)), hcov⟩

/-- **Covers of the residual factor through a product approximation.** -/
theorem subset_cover_of_isPointedApprox {C V Z : Type*} [PseudoMetricSpace C]
    [PseudoMetricSpace V] [PseudoMetricSpace Z] [DecidableEq Z] {F : C → WithLp 2 (V × Z)} {q : C} {v₀ : V}
    {z : Z} {T e : ℝ} (hF : IsPointedApprox F q (WithLp.toLp 2 (v₀, z)) T e) {R θ : ℝ}
    {s₀ : Finset C} (hs₀ : closedBall q (R + 1) ⊆ ⋃ c ∈ s₀, closedBall c (θ / 2))
    (hθ : 0 < θ) (hRT : R + 1 + θ ≤ T) (he : e ≤ θ / 4) (he1 : e ≤ 1 / 2) :
    closedBall z R ⊆ ⋃ w ∈ s₀.image (fun c ↦ (F c).snd), closedBall w θ := by
  intro y hy
  rw [mem_closedBall] at hy
  have hR : 0 ≤ R := dist_nonneg.trans hy
  have hyT : WithLp.toLp 2 (v₀, y) ∈ closedBall (WithLp.toLp 2 (v₀, z)) T := by
    rw [mem_closedBall, dist_toLp_same_fst]
    linarith
  obtain ⟨a, ha, hay⟩ := hF.dense _ hyT
  have hq : q ∈ closedBall q T := mem_closedBall_self (by linarith)
  have haq : dist a q ≤ R + 1 := by
    have k := hF.distortion.dist_le ha hq
    rw [hF.map_base] at k
    have t := dist_triangle (F a) (WithLp.toLp 2 (v₀, y)) (WithLp.toLp 2 (v₀, z))
    rw [dist_toLp_same_fst] at t
    linarith
  obtain ⟨c, hc, hac⟩ := mem_iUnion₂.1 (hs₀ (mem_closedBall.2 haq))
  rw [mem_closedBall] at hac
  have hcT : c ∈ closedBall q T := by
    rw [mem_closedBall]
    linarith [dist_triangle c a q, dist_comm c a]
  refine mem_iUnion₂.2 ⟨(F c).snd, Finset.mem_image_of_mem _ hc, mem_closedBall.2 ?_⟩
  have k1 := hF.distortion.dist_map_le ha hcT
  have k2 := dist_snd_le_withLp_two (WithLp.toLp 2 (v₀, y)) (F c)
  have k3 := dist_triangle (WithLp.toLp 2 (v₀, y)) (F a) (F c)
  simp only [WithLp.toLp_snd] at k2
  rw [dist_comm (WithLp.toLp 2 (v₀, y)) (F a)] at k3
  linarith

end RicciGeometry
