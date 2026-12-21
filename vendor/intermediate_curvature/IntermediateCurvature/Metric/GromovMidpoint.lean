module

public import IntermediateCurvature.Metric.GromovApprox

/-!
# Gromov precompactness from approximate midpoints

A variant of `gromovPrecompactness` (`Metric/GromovApprox.lean`) for spaces which are **not**
assumed geodesic, only to have `τ i`-approximate midpoints on balls `B̄_{R i}(z i)` with
`R i → ∞`, `τ i → 0` (e.g. finite nets of a manifold).

* `CoveredBy a₀ N`: every ball `B̄_R(a₀)` (`R, θ > 0`) is covered by at most `N R θ` closed
  `θ`-balls (the uniform covering hypothesis of `GromovPrecompactnessStatement`).
* `HasMidpointsOn S τ`: any two points `x, y ∈ S` have a `τ`-approximate midpoint
  `m` (`d(x,m), d(m,y) ≤ d(x,y)/2 + τ`; `m` need not lie in `S`).
* `Gromov.Setup.exists_D_midpoint_of_midpoints`: the pigeonhole step of
  `Gromov.Setup.exists_D_midpoint`, with an extra `τ` term.
* `Gromov.Setup.isGeodesicSpace_of_midpoints`: the limit space is geodesic.
* **`gromovPrecompactness_of_midpoints`**: a subsequence converges in the pointed sense to a proper
  geodesic space in the same universe.
-/

@[expose] public section

open Set Metric Filter
open scoped Topology

noncomputable section

universe u

namespace IntermediateCurvature

/-- Uniform covering: every ball `B̄_R(a₀)` (`R, θ > 0`) is covered by at most `N R θ` closed
`θ`-balls. -/
def CoveredBy {A : Type*} [PseudoMetricSpace A] (a₀ : A) (N : ℝ → ℝ → ℕ) : Prop :=
  ∀ R θ : ℝ, 0 < R → 0 < θ → ∃ s : Finset A, s.card ≤ N R θ ∧
    closedBall a₀ R ⊆ ⋃ w ∈ s, closedBall w θ

/-- `τ`-approximate midpoints for pairs of points of `S`. -/
def HasMidpointsOn {A : Type*} [PseudoMetricSpace A] (S : Set A) (τ : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ m : A, dist x m ≤ dist x y / 2 + τ ∧ dist m y ≤ dist x y / 2 + τ

theorem HasMidpointsOn.mono {A : Type*} [PseudoMetricSpace A] {S S' : Set A} {τ τ' : ℝ}
    (h : HasMidpointsOn S τ) (hS : S' ⊆ S) (hτ : τ ≤ τ') : HasMidpointsOn S' τ' := by
  intro x hx y hy
  obtain ⟨m, h1, h2⟩ := h x (hS hx) y (hS hy)
  exact ⟨m, by linarith, by linarith⟩

namespace Gromov

namespace Setup

variable {Z : ℕ → Type u} [∀ i, PseudoMetricSpace (Z i)] {z : ∀ i, Z i} (G : Setup Z z)

/-- Approximate midpoints between indices, from approximate midpoints in the `Z i`. -/
theorem exists_D_midpoint_of_midpoints {R τ : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hτ : Tendsto τ atTop (𝓝 0)) (hmid : ∀ i, HasMidpointsOn (closedBall (z i) (R i)) (τ i))
    (s₁ s₂ : ℕ × ℕ) (ℓ : ℕ) (h : G.D s₁ G.s₀ + G.D s₁ s₂ / 2 < rad ℓ) :
    ∃ b < G.K ℓ, G.D s₁ (ℓ, b) ≤ G.D s₁ s₂ / 2 + 3 * mesh ℓ ∧
      G.D (ℓ, b) s₂ ≤ G.D s₁ s₂ / 2 + 3 * mesh ℓ := by
  by_contra! hcon
  set c := G.D s₁ s₂ / 2 + 3 * mesh ℓ with hc
  have hm := mesh_pos ℓ
  have hRφ : Tendsto (fun j => R (G.φ j)) atTop atTop := hR.comp G.strictMono.tendsto_atTop
  have hτφ : Tendsto (fun j => τ (G.φ j)) atTop (𝓝 0) := hτ.comp G.strictMono.tendsto_atTop
  have e0 : ∀ᶠ j in atTop, rad s₁.1 + rad s₂.1 ≤ R (G.φ j) := hRφ.eventually_ge_atTop _
  have e0' : ∀ᶠ j in atTop, τ (G.φ j) < mesh ℓ / 2 :=
    hτφ.eventually (gt_mem_nhds (by linarith))
  have e1 : ∀ᶠ j in atTop,
      dist (G.p (G.φ j) s₁) (z (G.φ j)) + dist (G.p (G.φ j) s₁) (G.p (G.φ j) s₂) / 2 +
        τ (G.φ j) < rad ℓ :=
    (((G.tendsto_dist_base s₁).add ((G.tendsto s₁ s₂).div_const 2)).add hτφ).eventually
      (gt_mem_nhds (by simpa using h))
  have e2 : ∀ᶠ j in atTop, dist (G.p (G.φ j) s₁) (G.p (G.φ j) s₂) < G.D s₁ s₂ + mesh ℓ :=
    (G.tendsto s₁ s₂).eventually (gt_mem_nhds (by linarith))
  have e3 : ∀ᶠ j in atTop, ∀ b ∈ Finset.range (G.K ℓ),
      c < dist (G.p (G.φ j) s₁) (G.p (G.φ j) (ℓ, b)) ∨
        c < dist (G.p (G.φ j) (ℓ, b)) (G.p (G.φ j) s₂) := by
    refine (eventually_all_finset _).2 fun b hb => ?_
    rcases le_or_gt (G.D s₁ (ℓ, b)) c with h1 | h1
    · exact ((G.tendsto (ℓ, b) s₂).eventually
        (lt_mem_nhds (hcon b (Finset.mem_range.1 hb) h1))).mono fun _ h => Or.inr h
    · exact ((G.tendsto s₁ (ℓ, b)).eventually (lt_mem_nhds h1)).mono fun _ h => Or.inl h
  obtain ⟨j, hj0, hj0', hj1, hj2, hj3⟩ := (e0.and (e0'.and (e1.and (e2.and e3)))).exists
  set i := G.φ j
  set x₁ := G.p i s₁
  set x₂ := G.p i s₂
  have hrad : ∀ s, 0 ≤ rad s := fun s => (rad_pos s).le
  have hx₁ : x₁ ∈ closedBall (z i) (R i) := by
    rw [mem_closedBall]; linarith [G.dist_le i s₁, hrad s₂.1]
  have hx₂ : x₂ ∈ closedBall (z i) (R i) := by
    rw [mem_closedBall]; linarith [G.dist_le i s₂, hrad s₁.1]
  obtain ⟨w, hw1, hw2⟩ := hmid i x₁ hx₁ x₂ hx₂
  set d := dist x₁ x₂
  have hwz : dist w (z i) ≤ rad ℓ := by
    have := dist_triangle w x₁ (z i)
    rw [dist_comm] at hw1
    linarith
  obtain ⟨b, hb, hdb⟩ := G.cover i ℓ _ hwz
  have k1 := dist_triangle x₁ w (G.p i (ℓ, b))
  have k2 := dist_triangle (G.p i (ℓ, b)) w x₂
  have k3 := dist_comm w (G.p i (ℓ, b))
  rcases hj3 b (Finset.mem_range.2 hb) with h3 | h3 <;> linarith

/-- Approximate midpoints in the limit space. -/
theorem exists_approx_midpoint_of_midpoints {R τ : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hτ : Tendsto τ atTop (𝓝 0)) (hmid : ∀ i, HasMidpointsOn (closedBall (z i) (R i)) (τ i))
    (y₁ y₂ : G.Space) {ε : ℝ} (hε : 0 < ε) :
    ∃ w, dist y₁ w ≤ dist y₁ y₂ / 2 + ε ∧ dist w y₂ ≤ dist y₁ y₂ / 2 + ε := by
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨s₁, hs₁⟩ := G.exists_dist_pt_lt y₁ hδ
  obtain ⟨s₂, hs₂⟩ := G.exists_dist_pt_lt y₂ hδ
  obtain ⟨ℓ, hr, hm⟩ := exists_level (G.D s₁ G.s₀ + G.D s₁ s₂ / 2) (show 0 < ε / 9 by positivity)
  obtain ⟨b, -, hb1, hb2⟩ := G.exists_D_midpoint_of_midpoints hR hτ hmid s₁ s₂ ℓ hr
  refine ⟨G.pt (ℓ, b), ?_, ?_⟩
  all_goals
    have h12 : G.D s₁ s₂ ≤ dist y₁ y₂ + 2 * (ε / 3) := by
      rw [← G.dist_pt]
      have := dist_triangle4 (G.pt s₁) y₁ y₂ (G.pt s₂)
      linarith [dist_comm (G.pt s₁) y₁]
  · have := dist_triangle y₁ (G.pt s₁) (G.pt (ℓ, b))
    rw [G.dist_pt] at this
    linarith
  · have := dist_triangle (G.pt (ℓ, b)) (G.pt s₂) y₂
    rw [G.dist_pt, dist_comm (G.pt s₂)] at this
    linarith

/-- The limit space is geodesic when the `Z i` have `τ i`-midpoints on `B̄_{R i}(z i)`,
`R i → ∞`, `τ i → 0`. -/
theorem isGeodesicSpace_of_midpoints {R τ : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hτ : Tendsto τ atTop (𝓝 0)) (hmid : ∀ i, HasMidpointsOn (closedBall (z i) (R i)) (τ i)) :
    IsGeodesicSpace G.Space :=
  IntermediateCurvature.isGeodesicSpace_of_midpoints
    (exists_midpoint_of_approx fun _ _ _ hε =>
      G.exists_approx_midpoint_of_midpoints hR hτ hmid _ _ hε)

end Setup

end Gromov

/-- **Gromov precompactness from approximate midpoints.** Pointed metric spaces `(Z i, z i)` with
uniform coverings and `τ i`-approximate midpoints on `B̄_{R i}(z i)` (`R i → ∞`, `τ i → 0`) have
a subsequence converging (Def C.5.1) to a pointed proper geodesic space in the same universe. -/
theorem gromovPrecompactness_of_midpoints {Z : ℕ → Type u} [∀ i, MetricSpace (Z i)]
    (z : ∀ i, Z i) (N : ℝ → ℝ → ℕ) (R τ : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hτ : Tendsto τ atTop (𝓝 0)) (hmid : ∀ i, HasMidpointsOn (closedBall (z i) (R i)) (τ i))
    (hcov : ∀ i, CoveredBy (z i) N) :
    ∃ (φ : ℕ → ℕ) (Y : Type u) (_ : MetricSpace Y) (y : Y), StrictMono φ ∧ ProperSpace Y ∧
      IsGeodesicSpace Y ∧ PointedConverges (Z := fun j ↦ Z (φ j)) (fun j ↦ z (φ j)) y := by
  obtain ⟨G⟩ := Gromov.Setup.exists' z N hcov
  obtain ⟨ψ, hψ, hψP⟩ := G.exists_stage
  have hY := G.isGeodesicSpace_of_midpoints hR hτ hmid
  have hex : ∀ ℓ, ∃ g : Z (G.φ (ψ ℓ)) → G.Space, 2 ≤ ℓ →
      IsPointedApprox g (z (G.φ (ψ ℓ))) G.base (ℓ - 4 * Gromov.mesh ℓ)
        (7 * (6 * Gromov.mesh ℓ)) := by
    intro ℓ
    by_cases hℓ : 2 ≤ ℓ
    · obtain ⟨g, hg⟩ := G.exists_isPointedApprox hY _ ℓ hℓ (hψP ℓ)
      exact ⟨g, fun _ => hg⟩
    · exact ⟨fun _ => G.base, fun h => absurd h hℓ⟩
  choose g hg using hex
  refine ⟨G.φ ∘ ψ, G.Space, inferInstance, G.base, G.strictMono.comp hψ, inferInstance, hY,
    fun ℓ => ℓ - 4 * Gromov.mesh ℓ, fun ℓ => 7 * (6 * Gromov.mesh ℓ), g, ?_, ?_,
    eventually_atTop.2 ⟨2, fun ℓ hℓ => hg ℓ hℓ⟩⟩
  · refine tendsto_atTop_mono (fun ℓ => ?_)
      (tendsto_atTop_add_const_right _ (-4) tendsto_natCast_atTop_atTop)
    linarith [Gromov.mesh_le_one ℓ]
  · simpa using (Gromov.tendsto_mesh.const_mul 6).const_mul 7

end IntermediateCurvature
