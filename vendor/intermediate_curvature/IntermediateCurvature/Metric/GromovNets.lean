module

public import IntermediateCurvature.Metric.Gromov
public import Mathlib.Topology.MetricSpace.Completion

/-!
# Gromov precompactness, part 1: nets, the diagonal limit and the limit space

Direct construction (BBI §7.4/§8.1 style).

* `Gromov.rad ℓ = ℓ + 1`, `Gromov.mesh ℓ = 1/(ℓ + 1)`: radius and mesh of the level-`ℓ` net.
* `Gromov.exists_net`: from a covering of `B̄_R(z)` by `K` closed `θ`-balls, a sequence
  `q : ℕ → Z` of points of `B̄_R(z)`, equal to `z` from index `K` on, which is a `2θ`-net of
  `B̄_R(z)` already among its first `K` terms.
* `Gromov.Setup Z z`: level nets `p i (ℓ, a)` of every `Z i`, a subsequence `φ`, and the
  limits `D s t = lim_j d(p (φ j) s, p (φ j) t)` for all pairs of indices `s, t ∈ ℕ × ℕ`.
  `Gromov.Setup.exists'`: such data exist under the uniform covering hypothesis of
  `GromovPrecompactnessStatement` (diagonal Bolzano–Weierstrass `exists_subseq_tendsto_pi`).
* `G.Pre`: the index set `ULift (ℕ × ℕ)` (universe `u` of the `Z i`) with the pseudometric
  `D`; `G.Space`: its metric completion (Mathlib `UniformSpace.Completion`, a `MetricSpace`);
  `G.pt s`: the image of the index `s`; `G.base`: the image of the base point.
* `Gromov.Setup.exists_dist_pt_le`: every point of `B_{rad ℓ}(base)` is within
  `3 mesh ℓ` of one of the finitely many level-`ℓ` points `G.pt (ℓ, a)`, `a < K ℓ`.
* `Gromov.Setup.properSpace`: `G.Space` is proper (complete and totally bounded balls).
* `Gromov.Setup.isGeodesicSpace`: if all `Z i` are geodesic, `G.Space` is geodesic
  (approximate midpoints ⇒ exact midpoints by properness ⇒ geodesic, via the dyadic construction
  `exists_constSpeed_geodesic_of_midpoints` and Hopf–Rinow `IsLengthSpace.isGeodesicSpace`).
-/

@[expose] public section

open Set Metric Filter
open scoped Topology

noncomputable section

universe u

namespace IntermediateCurvature

/-! ### Generic metric lemmas -/

section Generic

variable {X : Type*}

/-- In a proper space, approximate midpoints give exact midpoints. -/
theorem exists_midpoint_of_approx [PseudoMetricSpace X] [ProperSpace X]
    (h : ∀ x y : X, ∀ ε > 0, ∃ w, dist x w ≤ dist x y / 2 + ε ∧ dist w y ≤ dist x y / 2 + ε)
    (x y : X) : ∃ w, dist x w = dist x y / 2 ∧ dist w y = dist x y / 2 := by
  choose w hw1 hw2 using fun n : ℕ => h x y (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hK := isCompact_closedBall x (dist x y / 2 + 1)
  have hmem : ∀ n, w n ∈ closedBall x (dist x y / 2 + 1) := fun n => by
    rw [mem_closedBall, dist_comm]
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith [hw1 n]
  obtain ⟨m, -, ψ, hψ, hlim⟩ := hK.tendsto_subseq hmem
  have hε : Tendsto (fun n => (1 : ℝ) / ((ψ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop
  have hc : Tendsto (fun n => dist x y / 2 + 1 / ((ψ n : ℝ) + 1)) atTop (𝓝 (dist x y / 2)) := by
    simpa using (tendsto_const_nhds (x := dist x y / 2)).add hε
  have h1 : dist x m ≤ dist x y / 2 :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.dist hlim) hc
      (Eventually.of_forall fun n => hw1 (ψ n))
  have h2 : dist m y ≤ dist x y / 2 :=
    le_of_tendsto_of_tendsto (hlim.dist tendsto_const_nhds) hc
      (Eventually.of_forall fun n => hw2 (ψ n))
  have := dist_triangle x m y
  exact ⟨m, by linarith, by linarith⟩

/-- A proper metric space with exact midpoints is geodesic. -/
theorem isGeodesicSpace_of_midpoints [MetricSpace X] [ProperSpace X]
    (hmid : ∀ a b : X, ∃ w, dist a w = dist a b / 2 ∧ dist w b = dist a b / 2) :
    IsGeodesicSpace X := by
  refine IsLengthSpace.isGeodesicSpace (IsLengthSpace.of_forall_exists_lt fun x y r hr => ?_)
  obtain ⟨γ, h0, h1, hγ⟩ := exists_constSpeed_geodesic_of_midpoints hmid x y
  refine ⟨γ, ?_, h0, h1, by rw [eVariationOn_eq_of_constSpeed h0 h1 hγ]; exact hr⟩
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨dist x y, dist_nonneg⟩)
    fun s hs t ht => ?_).continuousOn
  rw [hγ s hs t ht, Real.dist_eq]
  exact le_of_eq (mul_comm _ _)

end Generic

namespace Gromov

/-! ### Levels -/

/-- Radius of the level-`ℓ` net. -/
def rad (ℓ : ℕ) : ℝ := ℓ + 1

/-- Mesh of the level-`ℓ` net. -/
def mesh (ℓ : ℕ) : ℝ := 1 / ((ℓ : ℝ) + 1)

theorem rad_pos (ℓ : ℕ) : 0 < rad ℓ := by unfold rad; positivity

theorem mesh_pos (ℓ : ℕ) : 0 < mesh ℓ := by unfold mesh; positivity

theorem mesh_le_one (ℓ : ℕ) : mesh ℓ ≤ 1 := by
  unfold mesh
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]

theorem tendsto_mesh : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- Levels with large radius and small mesh exist. -/
theorem exists_level (r : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ ℓ, r < rad ℓ ∧ mesh ℓ < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max r (1 / ε))
  have h1 := (le_max_left r (1 / ε)).trans_lt hn
  have h2 := (le_max_right r (1 / ε)).trans_lt hn
  refine ⟨n, by unfold rad; linarith, ?_⟩
  unfold mesh
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at h2
  nlinarith

/-! ### G1: finite nets -/

/-- **Finite nets** (G1). From a covering of `B̄_R(z)` by at most `K` closed `θ`-balls: a sequence
of points of `B̄_R(z)`, equal to `z` from index `K` on, whose first `K` terms form a `2θ`-net of
`B̄_R(z)`. -/
theorem exists_net {Z : Type*} [PseudoMetricSpace Z] (z : Z) {R θ : ℝ} {K : ℕ}
    (h : ∃ s : Finset Z, s.card ≤ K ∧ closedBall z R ⊆ ⋃ w ∈ s, closedBall w θ) (hR : 0 ≤ R) :
    ∃ q : ℕ → Z, (∀ a, dist (q a) z ≤ R) ∧ (∀ a, K ≤ a → q a = z) ∧
      ∀ x, dist x z ≤ R → ∃ a < K, dist x (q a) ≤ 2 * θ := by
  classical
  obtain ⟨s, hs, hcov⟩ := h
  have hL : s.toList.length = s.card := Finset.length_toList s
  let q : ℕ → Z := fun a => if ha : a < s.toList.length then
    (if h' : ∃ x, dist x z ≤ R ∧ dist x s.toList[a] ≤ θ then h'.choose else z) else z
  refine ⟨q, fun a => ?_, fun a ha => ?_, fun x hx => ?_⟩
  · simp only [q]
    split_ifs with h1 h2
    · exact h2.choose_spec.1
    · simpa using hR
    · simpa using hR
  · simp only [q]
    rw [dite_eq_right (by omega)]
  · obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 (hcov (mem_closedBall.2 hx))
    obtain ⟨k, hk, hkw⟩ := List.mem_iff_getElem.1 (Finset.mem_toList.2 hw)
    have hex : ∃ x', dist x' z ≤ R ∧ dist x' s.toList[k] ≤ θ := ⟨x, hx, by rw [hkw]; exact hxw⟩
    refine ⟨k, by omega, ?_⟩
    have hqk : q k = hex.choose := by simp only [q]; rw [dite_eq_left hk, dite_eq_left hex]
    rw [hqk]
    have h1 := hex.choose_spec.2
    have h2 : dist x s.toList[k] ≤ θ := by rw [hkw]; exact hxw
    linarith [dist_triangle_right x hex.choose s.toList[k]]

/-! ### G1–G2: the data of the construction -/

/-- The data of the Gromov construction: level-`ℓ` nets `p i (ℓ, a)` (`a < K ℓ`; padded by the
base point) of `B̄_{rad ℓ}(z i)` with mesh `2 mesh ℓ`, a subsequence `φ`, and the limit
`D s t` of the distances `d(p (φ j) s, p (φ j) t)` for every pair of indices. -/
structure Setup (Z : ℕ → Type u) [∀ i, PseudoMetricSpace (Z i)] (z : ∀ i, Z i) where
  /-- Number of points of the level-`ℓ` net. -/
  K : ℕ → ℕ
  /-- Net points. -/
  p : ∀ i, ℕ × ℕ → Z i
  /-- The subsequence. -/
  φ : ℕ → ℕ
  /-- The limit distances. -/
  D : ℕ × ℕ → ℕ × ℕ → ℝ
  strictMono : StrictMono φ
  dist_le : ∀ i s, dist (p i s) (z i) ≤ rad s.1
  pad : ∀ i ℓ a, K ℓ ≤ a → p i (ℓ, a) = z i
  cover : ∀ i ℓ x, dist x (z i) ≤ rad ℓ → ∃ a < K ℓ, dist x (p i (ℓ, a)) ≤ 2 * mesh ℓ
  tendsto : ∀ s t, Tendsto (fun j => dist (p (φ j) s) (p (φ j) t)) atTop (𝓝 (D s t))

/-- **Existence of the data** (G1 nets + G2 diagonal subsequence). -/
theorem Setup.exists' {Z : ℕ → Type u} [∀ i, PseudoMetricSpace (Z i)] (z : ∀ i, Z i)
    (N : ℝ → ℝ → ℕ)
    (hcov : ∀ i (R θ : ℝ), 0 < R → 0 < θ → ∃ s : Finset (Z i), s.card ≤ N R θ ∧
      closedBall (z i) R ⊆ ⋃ w ∈ s, closedBall w θ) : Nonempty (Setup Z z) := by
  have hnet : ∀ i ℓ, ∃ q : ℕ → Z i, (∀ a, dist (q a) (z i) ≤ rad ℓ) ∧
      (∀ a, N (rad ℓ) (mesh ℓ) ≤ a → q a = z i) ∧
      ∀ x, dist x (z i) ≤ rad ℓ → ∃ a < N (rad ℓ) (mesh ℓ), dist x (q a) ≤ 2 * mesh ℓ :=
    fun i ℓ => exists_net (z i) (hcov i _ _ (rad_pos ℓ) (mesh_pos ℓ)) (rad_pos ℓ).le
  choose q hq1 hq2 hq3 using hnet
  let p : ∀ i, ℕ × ℕ → Z i := fun i s => q i s.1 s.2
  obtain ⟨φ, L, hφ, hL⟩ := exists_subseq_tendsto_pi (S := (ℕ × ℕ) × (ℕ × ℕ))
    (fun i st => dist (p i st.1) (p i st.2)) (fun st => rad st.1.1 + rad st.2.1) (by
      intro i st
      rw [abs_of_nonneg dist_nonneg]
      exact (dist_triangle_right _ _ (z i)).trans (add_le_add (hq1 _ _ _) (hq1 _ _ _)))
  exact ⟨⟨fun ℓ => N (rad ℓ) (mesh ℓ), p, φ, fun s t => L (s, t), hφ,
    fun i s => hq1 i s.1 s.2, fun i ℓ a h => hq2 i ℓ a h, fun i ℓ x h => hq3 i ℓ x h,
    fun s t => hL (s, t)⟩⟩

namespace Setup

variable {Z : ℕ → Type u} [∀ i, PseudoMetricSpace (Z i)] {z : ∀ i, Z i} (G : Setup Z z)

/-- The base index. -/
def s₀ : ℕ × ℕ := (0, G.K 0)

theorem p_s₀ (i : ℕ) : G.p i G.s₀ = z i := G.pad i 0 _ le_rfl

theorem D_self (s : ℕ × ℕ) : G.D s s = 0 :=
  tendsto_nhds_unique (G.tendsto s s) (by simp)

theorem D_comm (s t : ℕ × ℕ) : G.D s t = G.D t s :=
  tendsto_nhds_unique (G.tendsto s t) (by simpa [dist_comm] using G.tendsto t s)

theorem D_triangle (s t r : ℕ × ℕ) : G.D s r ≤ G.D s t + G.D t r :=
  le_of_tendsto_of_tendsto' (G.tendsto s r) ((G.tendsto s t).add (G.tendsto t r))
    fun _ => dist_triangle _ _ _

theorem tendsto_dist_base (s : ℕ × ℕ) :
    Tendsto (fun j => dist (G.p (G.φ j) s) (z (G.φ j))) atTop (𝓝 (G.D s G.s₀)) := by
  simpa [G.p_s₀] using G.tendsto s G.s₀

/-! ### G3: the limit space -/

/-- The index set with the limit pseudometric (lifted to universe `u`). -/
def Pre (_G : Setup Z z) : Type u := ULift.{u} (ℕ × ℕ)

instance : PseudoMetricSpace G.Pre where
  dist s t := G.D s.down t.down
  dist_self s := G.D_self _
  dist_comm s t := G.D_comm _ _
  dist_triangle s t r := G.D_triangle _ _ _

/-- The limit space: the metric completion of `(ℕ × ℕ, D)`. -/
abbrev Space := UniformSpace.Completion G.Pre

/-- The point of the limit space represented by the index `s`. -/
def pt (s : ℕ × ℕ) : G.Space := UniformSpace.Completion.coe' (α := G.Pre) (ULift.up s)

/-- The base point of the limit space. -/
def base : G.Space := G.pt G.s₀

theorem dist_pt (s t : ℕ × ℕ) : dist (G.pt s) (G.pt t) = G.D s t :=
  UniformSpace.Completion.dist_eq (α := G.Pre) _ _

theorem exists_dist_pt_lt (y : G.Space) {ε : ℝ} (hε : 0 < ε) : ∃ s, dist y (G.pt s) < ε := by
  obtain ⟨x, hx⟩ := Metric.denseRange_iff.1 (UniformSpace.Completion.denseRange_coe (α := G.Pre))
    y ε hε
  exact ⟨x.down, hx⟩

theorem pt_pad {ℓ a : ℕ} (h : G.K ℓ ≤ a) : G.pt (ℓ, a) = G.base := by
  refine dist_le_zero.1 ?_
  rw [base, dist_pt]
  refine le_of_eq (tendsto_nhds_unique (G.tendsto _ _) ?_)
  simp [G.pad _ _ _ h, G.p_s₀]

/-! ### Nets of the limit space -/

/-- An index at distance `< rad ℓ` from the base is `2 mesh ℓ`-close to a level-`ℓ` index. -/
theorem exists_D_le (s : ℕ × ℕ) (ℓ : ℕ) (hs : G.D s G.s₀ < rad ℓ) :
    ∃ a < G.K ℓ, G.D s (ℓ, a) ≤ 2 * mesh ℓ := by
  by_contra! hcon
  have h1 : ∀ᶠ j in atTop, dist (G.p (G.φ j) s) (z (G.φ j)) < rad ℓ :=
    (G.tendsto_dist_base s).eventually (gt_mem_nhds hs)
  have h2 : ∀ᶠ j in atTop, ∀ a ∈ Finset.range (G.K ℓ),
      2 * mesh ℓ < dist (G.p (G.φ j) s) (G.p (G.φ j) (ℓ, a)) :=
    (eventually_all_finset _).2 fun a ha =>
      (G.tendsto s (ℓ, a)).eventually (lt_mem_nhds (hcon a (Finset.mem_range.1 ha)))
  obtain ⟨j, hj1, hj2⟩ := (h1.and h2).exists
  obtain ⟨a, ha, hda⟩ := G.cover _ ℓ _ hj1.le
  exact absurd hda (not_le.2 (hj2 a (Finset.mem_range.2 ha)))

/-- **Nets of the limit space**: every point of `B_{rad ℓ}(base)` is within `3 mesh ℓ` of some
`G.pt (ℓ, a)`, `a < K ℓ`. -/
theorem exists_dist_pt_le (y : G.Space) (ℓ : ℕ) (hy : dist y G.base < rad ℓ) :
    ∃ a < G.K ℓ, dist y (G.pt (ℓ, a)) ≤ 3 * mesh ℓ := by
  have hpos : 0 < min (mesh ℓ) (rad ℓ - dist y G.base) := lt_min (mesh_pos ℓ) (sub_pos.2 hy)
  obtain ⟨s, hs⟩ := G.exists_dist_pt_lt y hpos
  have hm1 := min_le_left (mesh ℓ) (rad ℓ - dist y G.base)
  have hm2 := min_le_right (mesh ℓ) (rad ℓ - dist y G.base)
  have hsD : G.D s G.s₀ < rad ℓ := by
    rw [← G.dist_pt]
    show dist (G.pt s) G.base < rad ℓ
    have := dist_triangle (G.pt s) y G.base
    linarith [dist_comm (G.pt s) y]
  obtain ⟨a, ha, hD⟩ := G.exists_D_le s ℓ hsD
  refine ⟨a, ha, ?_⟩
  have := dist_triangle y (G.pt s) (G.pt (ℓ, a))
  rw [G.dist_pt] at this
  linarith

/-! ### G5: properness -/

theorem isCompact_closedBall_base (r : ℝ) : IsCompact (closedBall G.base r) := by
  refine TotallyBounded.isCompact_of_isClosed ?_ isClosed_closedBall
  refine Metric.totallyBounded_iff.2 fun ε hε => ?_
  obtain ⟨ℓ, hr, hm⟩ := exists_level r (show 0 < ε / 3 by positivity)
  refine ⟨(fun a => G.pt (ℓ, a)) '' Iio (G.K ℓ), (finite_Iio _).image _, fun y hy => ?_⟩
  obtain ⟨a, ha, hya⟩ := G.exists_dist_pt_le y ℓ ((mem_closedBall.1 hy).trans_lt hr)
  exact mem_iUnion₂.2 ⟨_, mem_image_of_mem _ ha, mem_ball.2 (by linarith)⟩

/-- **G5**: the limit space is proper. -/
instance properSpace : ProperSpace G.Space := by
  refine ProperSpace.of_isCompact_closedBall_of_le 0 fun x r _ => ?_
  exact (G.isCompact_closedBall_base (r + dist x G.base)).of_isClosed_subset isClosed_closedBall
    (closedBall_subset_closedBall' le_rfl)

/-! ### G6: geodesic -/

/-- Approximate midpoints between indices, from midpoints in the geodesic spaces `Z i`. -/
theorem exists_D_midpoint (hgeo : ∀ i, IsGeodesicSpace (Z i)) (s₁ s₂ : ℕ × ℕ) (ℓ : ℕ)
    (h : G.D s₁ G.s₀ + G.D s₁ s₂ / 2 < rad ℓ) :
    ∃ b < G.K ℓ, G.D s₁ (ℓ, b) ≤ G.D s₁ s₂ / 2 + 3 * mesh ℓ ∧
      G.D (ℓ, b) s₂ ≤ G.D s₁ s₂ / 2 + 3 * mesh ℓ := by
  by_contra! hcon
  set c := G.D s₁ s₂ / 2 + 3 * mesh ℓ with hc
  have hm := mesh_pos ℓ
  have e1 : ∀ᶠ j in atTop,
      dist (G.p (G.φ j) s₁) (z (G.φ j)) + dist (G.p (G.φ j) s₁) (G.p (G.φ j) s₂) / 2 < rad ℓ :=
    ((G.tendsto_dist_base s₁).add ((G.tendsto s₁ s₂).div_const 2)).eventually (gt_mem_nhds h)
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
  obtain ⟨j, hj1, hj2, hj3⟩ := (e1.and (e2.and e3)).exists
  set i := G.φ j
  set x₁ := G.p i s₁
  set x₂ := G.p i s₂
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := hgeo i x₁ x₂
  set d := dist x₁ x₂
  have hd : 0 ≤ d := dist_nonneg
  have hmem : d / 2 ∈ Icc 0 d := ⟨by positivity, by linarith⟩
  have hm1 : dist x₁ (γ (d / 2)) = d / 2 := by
    have := hγ 0 ⟨le_rfl, hd⟩ (d / 2) hmem
    rw [hγ0] at this
    rw [this, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  have hm2 : dist (γ (d / 2)) x₂ = d / 2 := by
    have := hγ (d / 2) hmem d ⟨hd, le_rfl⟩
    rw [hγ1] at this
    rw [this, abs_of_nonpos (by linarith)]
    ring
  have hmz : dist (γ (d / 2)) (z i) ≤ rad ℓ := by
    have := dist_triangle (γ (d / 2)) x₁ (z i)
    rw [dist_comm] at hm1
    linarith
  obtain ⟨b, hb, hdb⟩ := G.cover i ℓ _ hmz
  have k1 := dist_triangle x₁ (γ (d / 2)) (G.p i (ℓ, b))
  have k2 := dist_triangle (G.p i (ℓ, b)) (γ (d / 2)) x₂
  have k3 := dist_comm (γ (d / 2)) (G.p i (ℓ, b))
  rcases hj3 b (Finset.mem_range.2 hb) with h3 | h3 <;> linarith

/-- Approximate midpoints in the limit space. -/
theorem exists_approx_midpoint (hgeo : ∀ i, IsGeodesicSpace (Z i)) (y₁ y₂ : G.Space) {ε : ℝ}
    (hε : 0 < ε) : ∃ w, dist y₁ w ≤ dist y₁ y₂ / 2 + ε ∧ dist w y₂ ≤ dist y₁ y₂ / 2 + ε := by
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨s₁, hs₁⟩ := G.exists_dist_pt_lt y₁ hδ
  obtain ⟨s₂, hs₂⟩ := G.exists_dist_pt_lt y₂ hδ
  obtain ⟨ℓ, hr, hm⟩ := exists_level (G.D s₁ G.s₀ + G.D s₁ s₂ / 2) (show 0 < ε / 9 by positivity)
  obtain ⟨b, -, hb1, hb2⟩ := G.exists_D_midpoint hgeo s₁ s₂ ℓ hr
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

/-- **G6**: if all `Z i` are geodesic, the limit space is geodesic. -/
theorem isGeodesicSpace (hgeo : ∀ i, IsGeodesicSpace (Z i)) : IsGeodesicSpace G.Space :=
  isGeodesicSpace_of_midpoints
    (exists_midpoint_of_approx fun _ _ _ hε => G.exists_approx_midpoint hgeo _ _ hε)

end Setup

end Gromov

end IntermediateCurvature
