module

public import RicciGeometry.GromovHausdorff.Precompactness
public import RicciGeometry.Comparison.LimitVolumeBoundsPacking
public import RicciGeometry.Comparison.LimitVolumeBoundsBall

/-!
# Scale-invariant covers of Ricci limits (ingredients)

* `exists_cover_scale_pointedComponent` — Theorem 9.5(ii) iterated at every scale: for `n ≥ 1`,
  `Ric ≥ −1`, `R, θ > 0` there is `N` such that for every complete Riemannian `n`-manifold `M`,
  `p ∈ M`, `0 < r ≤ 1`, the ball `B̄_{R r}(p)` of the component of `p` is covered by at most `N`
  closed balls of radius `θ r`;
* `exists_finset_cover_limit` — transfer of such a cover to the Gromov–Hausdorff limit through the
  third clause of Definition 9.6 (the radius degrades from `θ` to `2θ + 2ε`).
-/

@[expose] public section

noncomputable section

open Set Metric Manifold Bundle Filter
open scoped ENNReal Manifold ContDiff Topology

universe u v w

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local instance instLocallyConnectedSpaceEuclideanRLPA (n : ℕ) :
    LocallyConnectedSpace (𝔼 n) := inferInstance

/-- **Scale-invariant covering numbers** (Theorem 9.5(ii), iterated): for `n ≥ 1`, `R, θ > 0` there
is `N` such that every ball `B̄_{R r}(p)` of the component of `p` in a complete Riemannian
`n`-manifold with `Ric ≥ −1` and `0 < r ≤ 1` is covered by at most `N` closed balls of radius
`θ r`. -/
theorem exists_cover_scale_pointedComponent (n : ℕ) (hn : 1 ≤ n) {R θ : ℝ} (hR : 0 < R)
    (hθ : 0 < θ) :
    ∃ N : ℕ, ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M], RicciGE n M (-1) →
      ∀ (p : M) (r : ℝ), 0 < r → r ≤ 1 →
        ∃ s : Finset (PointedComponent n p), s.card ≤ N ∧
          closedBall (PointedComponent.base n p) (R * r) ⊆ ⋃ w ∈ s, closedBall w (θ * r) := by
  obtain ⟨C, hC⟩ := exists_finset_cover.{u} n hn (lvbK n) (lvbK_nonpos hn) (4 * R) (by linarith)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * R / θ < 2 ^ m := pow_unbounded_of_one_lt (2 * R / θ) one_lt_two
  refine ⟨⌈C ^ m⌉₊, fun M _ _ _ _ _ _ _ hRic p r hr hr1 ↦ ?_⟩
  have hRic' : RicciGE n M (((n : ℝ) - 1) * lvbK n) := ricciGE_model_of_neg hn hRic
  have hC' : ∀ w : PointedComponent n p, ∀ r : ℝ, 0 < r → r < 4 * R →
      ∃ s : Finset (PointedComponent n p), (s.card : ℝ) ≤ C ∧
        ball w r ⊆ ⋃ z ∈ s, ball z (r / 2) := by
    intro w r hr hrR
    obtain ⟨s, hs, hcov⟩ := hC (componentOpens (𝔼 n) p)
      (ricciGE_restrict (componentOpens (𝔼 n) p) hRic') (ofMetricOf w) r hr hrR
    refine ⟨s.map ⟨toMetricOf, fun _ _ h ↦ h⟩, by simpa using hs, fun y hy ↦ ?_⟩
    have hy' : ofMetricOf y ∈ eball (ofMetricOf w) (ENNReal.ofReal r) :=
      mem_eball_iff_toMetricOf.2 hy
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 (hcov hy')
    exact mem_iUnion₂.2 ⟨toMetricOf c, Finset.mem_map_of_mem _ hc,
      mem_eball_iff_toMetricOf.1 hyc⟩
  obtain ⟨s, hs, hcov⟩ := exists_finset_cover_ball_pow hC' m (PointedComponent.base n p)
    (r := 2 * R * r) (by positivity) (by nlinarith)
  have hrad : 2 * R * r / 2 ^ m ≤ θ * r := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hθ] at hm
    nlinarith
  refine ⟨s, ?_, fun y hy ↦ ?_⟩
  · exact_mod_cast hs.trans (Nat.le_ceil _)
  · have hy2 : y ∈ ball (PointedComponent.base n p) (2 * R * r) := by
      rw [mem_closedBall] at hy
      rw [mem_ball]
      nlinarith
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hcov hy2)
    exact mem_iUnion₂.2 ⟨z, hz, ball_subset_closedBall.trans (closedBall_subset_closedBall hrad)
      hyz⟩

section Transfer

variable {Ai : ℕ → Type u} [∀ i, MetricSpace (Ai i)] [∀ i, ProperSpace (Ai i)]
  {X : Type v} [MetricSpace X] {Z : Type w} [MetricSpace Z]

/-- **Transfer of covers to the limit.** If for all `i` the ball `B̄_{ρ+ε}(a_i)` is covered by at
most `N` closed `θ`-balls, then `B̄_ρ(x)` is covered by at most `N` closed balls of radius
`2θ + 2ε` centred in `B̄_ρ(x)`. -/
theorem exists_finset_cover_limit {a : ∀ i, Ai i} {x : X} {Ψi : ∀ i, Ai i → Z} {Ψ : X → Z}
    (hΨi : ∀ i, Isometry (Ψi i)) (hΨ : Isometry Ψ)
    (hclause : ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
        dist (Ψi i (a i)) (Ψ x) ≤ ε ∧
        Ψi i '' closedBall (a i) R ⊆ cthickening ε (Ψ '' closedBall x (R + ε)) ∧
        Ψ '' closedBall x R ⊆ cthickening ε (Ψi i '' closedBall (a i) (R + ε)))
    {ρ θ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) {N : ℕ}
    (hcov : ∀ i, ∃ s : Finset (Ai i), s.card ≤ N ∧
      closedBall (a i) (ρ + ε) ⊆ ⋃ w ∈ s, closedBall w θ) :
    ∃ S : Finset X, S.card ≤ N ∧ closedBall x ρ ⊆ ⋃ y ∈ S, closedBall y (2 * θ + 2 * ε) := by
  classical
  obtain ⟨i, hi⟩ := (exists_near_ball_of_clause hΨi hclause hρ hε).exists
  have : Nonempty (Ai i) := ⟨a i⟩
  choose! b hbmem hbd using hi
  obtain ⟨s, hs, hsc⟩ := hcov i
  have hc : ∀ w : Ai i, ∃ c : X, (∃ z ∈ closedBall x ρ, b z ∈ closedBall w θ) →
      (c ∈ closedBall x ρ ∧ b c ∈ closedBall w θ) := by
    intro w
    by_cases h : ∃ z ∈ closedBall x ρ, b z ∈ closedBall w θ
    · obtain ⟨z, hz, hzw⟩ := h
      exact ⟨z, fun _ ↦ ⟨hz, hzw⟩⟩
    · exact ⟨x, fun h' ↦ absurd h' h⟩
  choose c hc using hc
  refine ⟨s.image c, Finset.card_image_le.trans hs, fun z hz ↦ ?_⟩
  obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (hsc (hbmem z hz))
  obtain ⟨hcx, hcw⟩ := hc w ⟨z, hz, hzw⟩
  refine mem_iUnion₂.2 ⟨c w, Finset.mem_image_of_mem _ hw, ?_⟩
  rw [mem_closedBall] at hzw hcw ⊢
  have e1 := hbd z hz
  have e2 := hbd (c w) hcx
  have e0 := (hΨi i).dist_eq (b z) (b (c w))
  have e3 := hΨ.dist_eq z (c w)
  have h4 := dist_triangle4 (Ψ z) (Ψi i (b z)) (Ψi i (b (c w))) (Ψ (c w))
  have h5 := dist_triangle (b z) w (b (c w))
  rw [dist_comm (Ψ z) (Ψi i (b z))] at h4
  rw [dist_comm w] at h5
  linarith

end Transfer

end RicciGeometry
