module

public import RicciGeometry.GromovHausdorff.ConvergenceGluing

/-!
# Gromov precompactness (lecture notes, Theorem 9.7)

Theorem 9.7 (p. 52, sketch p. 53), read with
the standing assumption of §9 (every metric space is complete, separable and proper;
proper metric spaces are complete and separable, so the assumption is `[ProperSpace]`) and the
sequential reading of "precompact":

> Let `C` be a class of pointed metric spaces. Suppose that for every `R > 0` there is a function
> `N_R : (0, α(R)) → (0, ∞)` such that for every `(X, d, x) ∈ C` the minimum number
> `Cov_{B̄_R(x)}(ε)` of `ε`-balls needed to cover `B̄_R(x)` satisfies `Cov_{B̄_R(x)}(ε) ≤ N_R(ε)`
> for every `ε ∈ (0, α(R))`. Then `C` is precompact in the pointed Gromov–Hausdorff topology.

Formal reading: a class is rendered as an arbitrary sequence of its members (the hypothesis is
uniform over the class); `α(R) > 0` for `R > 0`; "`Cov ≤ N_R(ε)`" is "there is a cover of
`B̄_R(x)` by at most `N_R(ε)` closed `ε`-balls centred in `X`" (`IntermediateCurvature.CoveredBy`
convention; open/closed variants are equivalent up to `ε ↦ ε/2`); the codomain `(0, ∞)` of `N_R`
is not imposed (a cover of the nonempty ball `B̄_R(x)` has at least one ball, so `N_R(ε) ≥ 1` is
forced by the hypothesis whenever it holds). The conclusion: a subsequence converges in the sense
of Definition 9.6 (`PointedGHConverges`) to a pointed proper (hence complete, separable) metric
space in the universe of the `X i`.

No length or geodesic hypothesis is needed. The source theorem
`IntermediateCurvature.gromovPrecompactness` assumes geodesic spaces only to upgrade weak
approximations to pointed approximations (Lemma C.4.1); here the weak approximations of the
source construction `IntermediateCurvature.Gromov.Setup` (`exists_weak_map`) feed directly into
the gluing bridge `PointedGHCloseConverges.pointedGHConverges`.

* `GromovSetup.exists_weak_map` — weak `6 mesh ℓ`-maps from the level-`ℓ` nets (no geodesy).
* `exists_subseq_pointedGHConverges_of_coveredBy` — precompactness under covering numbers for
  all radii and all scales.
* `exists_subseq_pointedGHConverges_of_cov_le` — **Theorem 9.7**.
-/

@[expose] public section

open Set Metric Filter
open scoped Topology

noncomputable section

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.Gromov

namespace GromovSetup

variable {Z : ℕ → Type u} [∀ i, PseudoMetricSpace (Z i)] {z : ∀ i, Z i} (G : Setup Z z)

/-- **Weak approximation maps of the Gromov construction** (no geodesic hypothesis). If the
distances between the level-`ℓ` net points of `Z i` are `mesh ℓ`-close to their limits, the
nearest-net-point map `f : Z i → G.Space` satisfies `d(f(z i), base) ≤ 6 mesh ℓ`, has distortion
`≤ 6 mesh ℓ` on `B̄_ℓ(z i)`, and every point of `B̄_{ℓ - 4 mesh ℓ}(base)` is within `6 mesh ℓ` of
`f(B̄_ℓ(z i))`. (These are the hypotheses of Lemma C.4.1 in the source proof
`IntermediateCurvature.Gromov.Setup.exists_isPointedApprox`.) -/
theorem exists_weak_map (i ℓ : ℕ)
    (hi : ∀ a ≤ G.K ℓ, ∀ b ≤ G.K ℓ,
      |dist (G.p i (ℓ, a)) (G.p i (ℓ, b)) - G.D (ℓ, a) (ℓ, b)| ≤ mesh ℓ) :
    ∃ f : Z i → G.Space, dist (f (z i)) G.base ≤ 6 * mesh ℓ ∧
      DistortionLE f (closedBall (z i) ℓ) (6 * mesh ℓ) ∧
      ∀ y ∈ closedBall G.base (ℓ - 4 * mesh ℓ),
        ∃ x ∈ closedBall (z i) ℓ, dist (f x) y ≤ 6 * mesh ℓ := by
  classical
  have hm := mesh_pos ℓ
  have hℓr : (ℓ : ℝ) ≤ rad ℓ := by unfold rad; linarith
  -- the index map
  let σ : Z i → ℕ := fun x =>
    if h : dist x (z i) ≤ rad ℓ ∧ x ≠ z i then (G.cover i ℓ x h.1).choose else G.K ℓ
  have hσK : ∀ x, σ x ≤ G.K ℓ := by
    intro x
    simp only [σ]
    split_ifs with h
    · exact (G.cover i ℓ x h.1).choose_spec.1.le
    · exact le_rfl
  have hσd : ∀ x, dist x (z i) ≤ rad ℓ → dist x (G.p i (ℓ, σ x)) ≤ 2 * mesh ℓ := by
    intro x hx
    by_cases hxz : x = z i
    · have : σ x = G.K ℓ := by simp only [σ]; rw [dite_eq_right]; exact fun h => h.2 hxz
      rw [this, G.pad i ℓ _ le_rfl, hxz, dist_self]
      positivity
    · have h : dist x (z i) ≤ rad ℓ ∧ x ≠ z i := ⟨hx, hxz⟩
      have : σ x = (G.cover i ℓ x h.1).choose := by simp only [σ]; rw [dite_eq_left h]
      rw [this]
      exact (G.cover i ℓ x h.1).choose_spec.2
  have hσz : σ (z i) = G.K ℓ := by simp only [σ]; rw [dite_eq_right]; exact fun h => h.2 rfl
  let f : Z i → G.Space := fun x => G.pt (ℓ, σ x)
  refine ⟨f, ?_, ?_, ?_⟩
  · simp only [f, hσz, G.pt_pad le_rfl, dist_self]
    positivity
  · intro x hx x' hx'
    rw [mem_closedBall] at hx hx'
    simp only [f, G.dist_pt]
    have k1 := hi _ (hσK x) _ (hσK x')
    have k2 := hσd x (hx.trans hℓr)
    have k3 := hσd x' (hx'.trans hℓr)
    have t1 := dist_triangle4 x (G.p i (ℓ, σ x)) (G.p i (ℓ, σ x')) x'
    have t2 := dist_triangle4 (G.p i (ℓ, σ x)) x x' (G.p i (ℓ, σ x'))
    rw [abs_le] at k1 ⊢
    constructor <;>
      linarith [dist_comm x (G.p i (ℓ, σ x)), dist_comm x' (G.p i (ℓ, σ x'))]
  · intro y hy
    rw [mem_closedBall] at hy
    have hyr : dist y G.base < rad ℓ := by unfold rad; linarith
    obtain ⟨a, ha, hya⟩ := G.exists_dist_pt_le y ℓ hyr
    have hxz : dist (G.p i (ℓ, a)) (z i) ≤ ℓ := by
      have k1 := hi a ha.le (G.K ℓ) le_rfl
      rw [G.pad i ℓ _ le_rfl, ← G.dist_pt, G.pt_pad le_rfl, abs_le] at k1
      have := dist_triangle (G.pt (ℓ, a)) y G.base
      linarith [dist_comm y (G.pt (ℓ, a))]
    refine ⟨G.p i (ℓ, a), mem_closedBall.2 hxz, ?_⟩
    have k1 := hi _ (hσK (G.p i (ℓ, a))) a ha.le
    have k2 := hσd (G.p i (ℓ, a)) (hxz.trans hℓr)
    rw [abs_le] at k1
    have := dist_triangle (f (G.p i (ℓ, a))) (G.pt (ℓ, a)) y
    simp only [f, G.dist_pt] at this ⊢
    linarith [dist_comm y (G.pt (ℓ, a)), dist_comm (G.p i (ℓ, a)) (G.p i (ℓ, σ (G.p i (ℓ, a))))]

end GromovSetup

/-- **Gromov precompactness under uniform covering numbers at all scales** (no length
hypothesis). If every closed ball `B̄_R(x i)` (`R, θ > 0`) is covered by at most `N R θ` closed
`θ`-balls, a subsequence converges in the sense of Definition 9.6 to a pointed proper metric
space in the same universe. -/
theorem exists_subseq_pointedGHConverges_of_coveredBy {X : ℕ → Type u}
    [∀ i, MetricSpace (X i)] [∀ i, ProperSpace (X i)] (x : ∀ i, X i) (N : ℝ → ℝ → ℕ)
    (hcov : ∀ i (R θ : ℝ), 0 < R → 0 < θ → ∃ s : Finset (X i), s.card ≤ N R θ ∧
      closedBall (x i) R ⊆ ⋃ w ∈ s, closedBall w θ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Y : Type u) (_ : MetricSpace Y) (_ : ProperSpace Y) (y : Y),
      PointedGHConverges (fun j ↦ x (φ j)) y := by
  classical
  obtain ⟨G⟩ := Setup.exists' x N hcov
  obtain ⟨ψ, hψ, hψP⟩ := G.exists_stage
  have hex : ∀ ℓ, ∃ f : X (G.φ (ψ ℓ)) → G.Space,
      dist (f (x (G.φ (ψ ℓ)))) G.base ≤ 6 * mesh ℓ ∧
      DistortionLE f (closedBall (x (G.φ (ψ ℓ))) ℓ) (6 * mesh ℓ) ∧
      ∀ y ∈ closedBall G.base (ℓ - 4 * mesh ℓ),
        ∃ a ∈ closedBall (x (G.φ (ψ ℓ))) ℓ, dist (f a) y ≤ 6 * mesh ℓ :=
    fun ℓ ↦ GromovSetup.exists_weak_map G _ ℓ (hψP ℓ)
  choose f hf using hex
  refine ⟨G.φ ∘ ψ, G.strictMono.comp hψ, G.Space, inferInstance, inferInstance, G.base, ?_⟩
  refine PointedGHCloseConverges.pointedGHConverges
    ⟨fun ℓ ↦ (ℓ : ℝ), fun ℓ ↦ 6 * mesh ℓ, f, tendsto_natCast_atTop_atTop, ?_, ?_⟩
  · simpa using tendsto_mesh.const_mul 6
  · refine Eventually.of_forall fun ℓ ↦ ⟨(hf ℓ).1, (hf ℓ).2.1, fun w hw ↦ (hf ℓ).2.2 w ?_⟩
    refine closedBall_subset_closedBall ?_ hw
    linarith [mesh_pos ℓ]

/-- **Theorem 9.7** (Gromov precompactness, lecture notes p. 52; sketch p. 53), with the standing
assumption of §9 (proper, hence complete and separable, metric spaces) and the sequential
reading of precompactness. Let `(X i, x i)` be pointed proper metric spaces (a sequence of
members of the class `C`). Suppose that for every `R > 0` there are `α(R) > 0` and
`N_R : (0, α(R)) → ℝ` such that for every `i` and every `ε ∈ (0, α(R))` the ball `B̄_R(x i)` is
covered by at most `N_R(ε)` closed `ε`-balls. Then a subsequence converges in the sense of
Definition 9.6 to a pointed proper metric space `(Y, y)` (in the universe of the `X i`). -/
theorem exists_subseq_pointedGHConverges_of_cov_le {X : ℕ → Type u}
    [∀ i, MetricSpace (X i)] [∀ i, ProperSpace (X i)] (x : ∀ i, X i) (α : ℝ → ℝ)
    (N : ℝ → ℝ → ℝ) (hα : ∀ R, 0 < R → 0 < α R)
    (hcov : ∀ i, ∀ R, 0 < R → ∀ ε, 0 < ε → ε < α R → ∃ s : Finset (X i),
      (s.card : ℝ) ≤ N R ε ∧ closedBall (x i) R ⊆ ⋃ w ∈ s, closedBall w ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Y : Type u) (_ : MetricSpace Y) (_ : ProperSpace Y) (y : Y),
      PointedGHConverges (fun j ↦ x (φ j)) y := by
  refine exists_subseq_pointedGHConverges_of_coveredBy x
    (fun R θ ↦ ⌈N R (min θ (α R / 2))⌉₊) fun i R θ hR hθ ↦ ?_
  have hαR := hα R hR
  have hpos : 0 < min θ (α R / 2) := lt_min hθ (by linarith)
  have hlt : min θ (α R / 2) < α R := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨s, hs, hsub⟩ := hcov i R hR _ hpos hlt
  refine ⟨s, Nat.cast_le.1 (hs.trans (Nat.le_ceil _)), hsub.trans ?_⟩
  exact iUnion₂_mono fun w _ ↦ closedBall_subset_closedBall (min_le_left _ _)

end RicciGeometry
