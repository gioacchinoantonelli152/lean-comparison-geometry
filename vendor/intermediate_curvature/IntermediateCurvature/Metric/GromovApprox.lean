module

public import IntermediateCurvature.Metric.GromovNets

/-!
# Gromov precompactness, part 2: the approximation maps and the theorem

* `isPointedApprox_of_margin` — if
  `d(f a, b) ≤ η`, the distortion of `f` on `B̄_T(a)` is `≤ η`, every point of `B̄_{T-θ}(b)` is
  `η`-close to `f(B̄_T(a))`, the target is geodesic and `0 ≤ R ≤ T - θ`, then there is a pointed
  `7η`-approximation `B̄_R(a) → B̄_R(b)` moving `f` by at most `2η` on `B̄_R(a)`.
* `Gromov.Setup.exists_stage` — a further subsequence along which, at stage `ℓ`, all distances
  between level-`ℓ` net points are `mesh ℓ`-close to their limits.
* `Gromov.Setup.exists_isPointedApprox` — at such a stage (`2 ≤ ℓ`), a pointed
  `42 mesh ℓ`-approximation `B̄_{ℓ - 4 mesh ℓ}(z_i) → B̄_{ℓ - 4 mesh ℓ}(base)`.
* `gromovPrecompactness` — **`GromovPrecompactnessStatement` holds**.
-/

@[expose] public section

open Set Metric Filter
open scoped Topology

noncomputable section

universe u

namespace IntermediateCurvature

/-- **Lemma C.4.1** (restriction to a pointed approximation; target geodesic). -/
theorem isPointedApprox_of_margin {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hY : IsGeodesicSpace Y) {f : X → Y} {a : X} {b : Y} {T θ η R : ℝ}
    (h1 : dist (f a) b ≤ η) (h2 : DistortionLE f (closedBall a T) η)
    (h3 : ∀ y ∈ closedBall b (T - θ), ∃ x ∈ closedBall a T, dist (f x) y ≤ η)
    (hθ : 0 ≤ θ) (hR : 0 ≤ R) (hRT : R ≤ T - θ) :
    ∃ g : X → Y, IsPointedApprox g a b R (7 * η) ∧
      ∀ x ∈ closedBall a R, dist (g x) (f x) ≤ 2 * η := by
  classical
  have hη : 0 ≤ η := dist_nonneg.trans h1
  have hsub : closedBall a R ⊆ closedBall a T := closedBall_subset_closedBall (by linarith)
  -- the retraction onto `B̄_R(b)` along segments from `b`
  let ρ : Y → Y := fun y => if dist b y ≤ R then y else (hY b y).choose R
  have hρ : ∀ y, dist b (ρ y) ≤ R ∧ ∀ c, 0 ≤ c → dist b y ≤ R + c → dist (ρ y) y ≤ c := by
    intro y
    by_cases hy : dist b y ≤ R
    · simp only [ρ, ite_eq_left hy, dist_self]
      exact ⟨hy, fun c hc _ => hc⟩
    · simp only [ρ, ite_eq_right hy]
      push Not at hy
      obtain ⟨h0, h1', hγ⟩ := (hY b y).choose_spec
      have hRm : R ∈ Icc 0 (dist b y) := ⟨hR, hy.le⟩
      have e1 := hγ 0 ⟨le_rfl, dist_nonneg⟩ R hRm
      have e2 := hγ R hRm (dist b y) ⟨dist_nonneg, le_rfl⟩
      rw [h0] at e1
      rw [h1'] at e2
      refine ⟨by rw [e1, zero_sub, abs_neg, abs_of_nonneg hR], fun c _ hc => ?_⟩
      rw [e2, abs_of_nonpos (by linarith)]
      linarith
  let g : X → Y := fun x => if x = a then b else ρ (f x)
  have hga : g a = b := ite_eq_left rfl
  have hdisp : ∀ x ∈ closedBall a R, dist (g x) (f x) ≤ 2 * η := by
    intro x hx
    by_cases hxa : x = a
    · subst hxa
      rw [hga, dist_comm]
      linarith
    · simp only [g, ite_eq_right hxa]
      refine (hρ (f x)).2 _ (by linarith) ?_
      have := h2.dist_map_le (hsub hx) (hsub (mem_closedBall_self hR))
      have := dist_triangle (f x) (f a) b
      rw [mem_closedBall] at hx
      linarith [dist_comm b (f x)]
  refine ⟨g, ⟨fun x hx => ?_, hga, fun x hx x' hx' => ?_, fun y hy => ?_⟩, hdisp⟩
  · by_cases hxa : x = a
    · rw [hxa, hga]
      exact mem_closedBall_self hR
    · simp only [g, ite_eq_right hxa]
      rw [mem_closedBall, dist_comm]
      exact (hρ _).1
  · have d1 := hdisp x hx
    have d2 := hdisp x' hx'
    have d3 := h2 x (hsub hx) x' (hsub hx')
    have t1 := dist_triangle4 (g x) (f x) (f x') (g x')
    have t2 := dist_triangle4 (f x) (g x) (g x') (f x')
    rw [abs_le] at d3 ⊢
    constructor <;> linarith [dist_comm (g x) (f x), dist_comm (g x') (f x')]
  · rw [mem_closedBall] at hy
    set Dy := dist b y with hDy
    by_cases hD : Dy ≤ 4 * η
    · refine ⟨a, mem_closedBall_self hR, ?_⟩
      rw [hga]
      linarith [dist_comm b y]
    · push Not at hD
      obtain ⟨γ, h0, h1', hγ⟩ := hY b y
      have hmem : Dy - 4 * η ∈ Icc 0 Dy := ⟨by linarith, by linarith⟩
      have e1 := hγ 0 ⟨le_rfl, dist_nonneg⟩ _ hmem
      have e2 := hγ _ hmem Dy ⟨dist_nonneg, le_rfl⟩
      rw [h0] at e1
      rw [h1'] at e2
      rw [zero_sub, abs_neg, abs_of_nonneg hmem.1] at e1
      rw [abs_of_nonpos (by linarith)] at e2
      set y' := γ (Dy - 4 * η)
      have hy' : y' ∈ closedBall b (T - θ) := by
        rw [mem_closedBall, dist_comm, e1]
        linarith [dist_comm b y]
      obtain ⟨x, hx, hxy⟩ := h3 y' hy'
      have hxR : x ∈ closedBall a R := by
        have k1 := h2.dist_le hx (mem_closedBall_self (le_trans hR (by linarith)))
        have k2 := dist_triangle4 (f x) y' b (f a)
        rw [mem_closedBall]
        linarith [dist_comm b y', dist_comm b (f a), dist_comm b y]
      refine ⟨x, hxR, ?_⟩
      have := hdisp x hxR
      have := dist_triangle4 (g x) (f x) y' y
      linarith

namespace Gromov

namespace Setup

variable {Z : ℕ → Type u} [∀ i, PseudoMetricSpace (Z i)] {z : ∀ i, Z i} (G : Setup Z z)

/-- A further subsequence along which, at stage `ℓ`, the distances between level-`ℓ` net points
are `mesh ℓ`-close to their limits. -/
theorem exists_stage : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ ℓ, ∀ a ≤ G.K ℓ, ∀ b ≤ G.K ℓ,
    |dist (G.p (G.φ (ψ ℓ)) (ℓ, a)) (G.p (G.φ (ψ ℓ)) (ℓ, b)) - G.D (ℓ, a) (ℓ, b)| ≤ mesh ℓ := by
  refine extraction_forall_of_eventually (P := fun ℓ j => ∀ a ≤ G.K ℓ, ∀ b ≤ G.K ℓ,
    |dist (G.p (G.φ j) (ℓ, a)) (G.p (G.φ j) (ℓ, b)) - G.D (ℓ, a) (ℓ, b)| ≤ mesh ℓ) fun ℓ => ?_
  have h : ∀ᶠ j in atTop, ∀ a ∈ Finset.range (G.K ℓ + 1), ∀ b ∈ Finset.range (G.K ℓ + 1),
      |dist (G.p (G.φ j) (ℓ, a)) (G.p (G.φ j) (ℓ, b)) - G.D (ℓ, a) (ℓ, b)| ≤ mesh ℓ := by
    refine (eventually_all_finset _).2 fun a _ => (eventually_all_finset _).2 fun b _ => ?_
    have := (tendsto_iff_norm_sub_tendsto_zero.1 (G.tendsto (ℓ, a) (ℓ, b))).eventually
      (ge_mem_nhds (mesh_pos ℓ))
    simpa only [Real.norm_eq_abs] using this
  exact h.mono fun j hj a ha b hb =>
    hj a (Finset.mem_range.2 (Nat.lt_succ_of_le ha)) b (Finset.mem_range.2 (Nat.lt_succ_of_le hb))

/-- **G4: the approximation maps.** If the distances between the level-`ℓ` net points of `Z i`
are `mesh ℓ`-close to their limits and `2 ≤ ℓ`, there is a pointed `42 mesh ℓ`-approximation
`B̄_{ℓ - 4 mesh ℓ}(z i) → B̄_{ℓ - 4 mesh ℓ}(base)` (the limit space being geodesic). -/
theorem exists_isPointedApprox (hY : IsGeodesicSpace G.Space) (i ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (hi : ∀ a ≤ G.K ℓ, ∀ b ≤ G.K ℓ,
      |dist (G.p i (ℓ, a)) (G.p i (ℓ, b)) - G.D (ℓ, a) (ℓ, b)| ≤ mesh ℓ) :
    ∃ g : Z i → G.Space,
      IsPointedApprox g (z i) G.base (ℓ - 4 * mesh ℓ) (7 * (6 * mesh ℓ)) := by
  classical
  have hm := mesh_pos ℓ
  have hℓr : (ℓ : ℝ) ≤ rad ℓ := by unfold rad; linarith
  have hℓ2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have h4m : 4 * mesh ℓ ≤ ℓ := by
    unfold mesh
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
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
  -- the hypotheses of C.4.1
  have h1 : dist (f (z i)) G.base ≤ 6 * mesh ℓ := by
    simp only [f, hσz, G.pt_pad le_rfl, dist_self]
    positivity
  have h2 : DistortionLE f (closedBall (z i) ℓ) (6 * mesh ℓ) := by
    intro x hx x' hx'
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
  have h3 : ∀ y ∈ closedBall G.base (ℓ - 4 * mesh ℓ),
      ∃ x ∈ closedBall (z i) ℓ, dist (f x) y ≤ 6 * mesh ℓ := by
    intro y hy
    rw [mem_closedBall] at hy
    obtain ⟨a, ha, hya⟩ := G.exists_dist_pt_le y ℓ (by linarith)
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
  obtain ⟨g, hg, -⟩ := isPointedApprox_of_margin hY h1 h2 h3 (by positivity) (by linarith)
    le_rfl
  exact ⟨g, hg⟩

end Setup

end Gromov

/-- **E-GROMOV** (pointed Gromov precompactness): `GromovPrecompactnessStatement` holds. -/
theorem gromovPrecompactness : GromovPrecompactnessStatement.{u} := by
  intro Z _ z N _ hgeo hcov
  obtain ⟨G⟩ := Gromov.Setup.exists' z N hcov
  obtain ⟨ψ, hψ, hψP⟩ := G.exists_stage
  have hY := G.isGeodesicSpace hgeo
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
