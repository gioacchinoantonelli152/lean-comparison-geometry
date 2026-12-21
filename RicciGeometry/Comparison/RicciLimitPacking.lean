module

public import RicciGeometry.Comparison.RicciLimitPackingAux
public import RicciGeometry.Comparison.RicciLimitPackingBound
public import RicciGeometry.Comparison.TangentConeDimension
public import RicciGeometry.Cone.TangentConeExists

/-!
# Covering counts, tangent cones along prescribed radii, packing

For `IsRicciLimit n C o` (Ricci limits without a volume clause), `n ≥ 1`:

* `IsRicciLimit.exists_cover_count` — scale-invariant covering counts: for `y ∈ C`, `R, θ > 0` there
  is `N` with `B̄_{R r}(y)` covered by `N` closed balls of radius `θ r` for every `0 < r ≤ 1`
  (Theorem 9.5(ii) iterated on the manifolds, transferred to the limit);
* `IsRicciLimit.exists_tangentCone_along` — tangent cones along any prescribed scales
  `r_j ∈ (0, 1]`: a subsequence of `(C, r_j⁻¹ d, y)` converges (Definition 9.6) to a pointed proper
  geodesic space (Gromov precompactness); `isTangentCone_of_along` repackages this as `IsTangentCone`
  when `r_j → 0`;
* `IsRicciLimit.succ_le_of_isometryEquiv_withLp` — packing: `C ≃ᵢ ℝᵏ × W` (`ℓ²` product) with `W`
  geodesic with two distinct points forces `k + 1 ≤ n`. The exponent comes from volume packing
  (`IsRicciLimit.card_mul_pow_le`), not from doubling.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Real Topology

universe u u' v w

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

namespace IsRicciLimit

variable {n : ℕ} {C : Type w} [MetricSpace C] [ProperSpace C] {o : C}

/-- **Covering counts at every scale.** For `n ≥ 1`, `y ∈ C` and `R, θ > 0` there is `N` such that
for every `0 < r ≤ 1` the closed ball `B̄_{R r}(y)` is covered by at most `N` closed balls of radius
`θ r`. -/
theorem exists_cover_count (hn : 1 ≤ n) (h : IsRicciLimit.{u, w} n C o) (y : C) {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) :
    ∃ N : ℕ, ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ S : Finset C, S.card ≤ N ∧
      closedBall y (R * r) ⊆ ⋃ s ∈ S, closedBall s (θ * r) := by
  obtain ⟨M, _, _, _, _, _, _, _, _, _, hRic, p, hconv⟩ := h.recenter y
  obtain ⟨Z, _, hc, hs, Ψi, Ψ, hΨi, hΨ, hclause⟩ := id hconv
  obtain ⟨N, hN⟩ := exists_cover_scale_pointedComponent.{u} n hn (R := R + θ / 4) (θ := θ / 4)
    (by positivity) (by positivity)
  refine ⟨N, fun r hr hr1 ↦ ?_⟩
  obtain ⟨S, hS, hcov⟩ := exists_finset_cover_limit (a := fun i ↦ PointedComponent.base n (p i))
    hΨi hΨ hclause (ρ := R * r) (θ := θ / 4 * r) (ε := θ * r / 4) (N := N) (by positivity)
    (by positivity) (fun i ↦ by
      obtain ⟨s, hs, hcov⟩ := hN (M i) (hRic i) (p i) r hr hr1
      refine ⟨s, hs, ?_⟩
      have e : R * r + θ * r / 4 = (R + θ / 4) * r := by ring
      rwa [e])
  refine ⟨S, hS, hcov.trans (iUnion₂_mono fun s _ ↦ closedBall_subset_closedBall (le_of_eq ?_))⟩
  ring

/-- **Tangent cones along prescribed radii.** For `r_j ∈ (0, 1]` there are a strictly increasing
`φ` and a pointed proper geodesic space `(C', o')` with `(C, r_{φ j}⁻¹ d, y) → (C', o')` in the
sense of Definition 9.6. -/
theorem exists_tangentCone_along (hn : 1 ≤ n) (h : IsRicciLimit.{u, w} n C o) (y : C)
    {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hr1 : ∀ j, r j ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (C' : Type w) (_ : MetricSpace C') (_ : ProperSpace C') (o' : C'),
      IsGeodesicSpace C' ∧ PointedGHConverges (fun j ↦ toRescaled (r (φ j)) y) o' := by
  classical
  have hX : IsGeodesicSpace C := h.isGeodesicSpace
  have hN : ∀ R θ : ℝ, ∃ N : ℕ, 0 < R → 0 < θ → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∃ S : Finset C, closedBall y (R * r) ⊆ ⋃ z ∈ S, closedBall z (θ * r) ∧ S.card ≤ N := by
    intro R θ
    by_cases hRθ : 0 < R ∧ 0 < θ
    · obtain ⟨N, hN⟩ := h.exists_cover_count hn y hRθ.1 hRθ.2
      refine ⟨N, fun _ _ r hr hr1 ↦ ?_⟩
      obtain ⟨S, hS, hcov⟩ := hN r hr hr1
      exact ⟨S, hcov, hS⟩
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hRθ⟩
  choose N hN using hN
  have hcov : ∀ i (R θ : ℝ), 0 < R → 0 < θ →
      ∃ t : Finset (Rescaled (r i) C), t.card ≤ N R θ ∧
        closedBall (toRescaled (r i) y) R ⊆ ⋃ w ∈ t, closedBall w θ := by
    intro i R θ hR hθ
    obtain ⟨S, hc, hcard⟩ := hN R θ hR hθ (r i) (hr i) (hr1 i)
    refine ⟨S.image (toRescaled (r i)), Finset.card_image_le.trans hcard, fun z hz ↦ ?_⟩
    have hz' : ofRescaled z ∈ closedBall y (R * r i) := by
      rw [mem_closedBall]
      rw [mem_closedBall, dist_rescaled (hr i), ofRescaled_toRescaled,
        inv_mul_le_iff₀ (hr i)] at hz
      linarith
    obtain ⟨c, hc', hzc⟩ := mem_iUnion₂.1 (hc hz')
    refine mem_iUnion₂.2 ⟨toRescaled (r i) c, Finset.mem_image_of_mem _ hc', ?_⟩
    rw [mem_closedBall, dist_rescaled (hr i), ofRescaled_toRescaled, inv_mul_le_iff₀ (hr i)]
    rw [mem_closedBall] at hzc
    linarith
  obtain ⟨φ, Y, _, y', hφ, hYp, hYg, hconv⟩ := gromovPrecompactness.{w}
    (fun i ↦ Rescaled (r i) C) (fun i ↦ toRescaled (r i) y) (fun R θ ↦ N R θ)
    (fun i ↦ inferInstance) (fun i ↦ isGeodesicSpace_rescaled hX) hcov
  exact ⟨φ, hφ, Y, inferInstance, hYp, y', hYg, pointedGHConverges_of_pointedConverges hconv⟩

end IsRicciLimit

/-- A convergent subsequence of rescalings along `r_j → 0` is a tangent cone. -/
theorem isTangentCone_of_along {C : Type w} [MetricSpace C] [ProperSpace C] {y : C} {C' : Type v}
    [MetricSpace C'] [ProperSpace C'] {o' : C'} {r : ℕ → ℝ} (hr : ∀ j, 0 < r j)
    (hr0 : Tendsto r atTop (𝓝 0)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hconv : PointedGHConverges (fun j ↦ toRescaled (r (φ j)) y) o') :
    IsTangentCone C y C' o' :=
  ⟨r, hr, hr0, φ, hφ, hconv⟩

namespace IsRicciLimit

variable {n : ℕ} {C : Type w} [MetricSpace C] [ProperSpace C] {o : C}

/-- **Packing (`ℓ²` splitting).** If `(C, o)` is a Ricci limit (`n ≥ 1`, no volume clause) and
`C ≃ᵢ ℝᵏ × W` (`ℓ²` product) with `W` a geodesic space with two distinct points, then `k + 1 ≤ n`. -/
theorem succ_le_of_isometryEquiv_withLp (hn : 1 ≤ n) (h : IsRicciLimit.{u, w} n C o)
    {k : ℕ} {W : Type u'} [MetricSpace W] (hW : IsGeodesicSpace W)
    (e : C ≃ᵢ WithLp 2 ((𝔼 k) × W)) {w w' : W} (hww : w ≠ w') : k + 1 ≤ n := by
  classical
  by_contra hlt
  have hnk : n ≤ k := by omega
  obtain ⟨w₁, hw₁⟩ : ∃ w₁ : W, w₁ ≠ (e o).snd := by
    by_cases h : w = (e o).snd
    · exact ⟨w', by rw [← h]; exact hww.symm⟩
    · exact ⟨w, h⟩
  set L : ℝ := dist (e o).snd w₁ with hL
  have hLpos : 0 < L := dist_pos.2 hw₁.symm
  obtain ⟨γ, hγ0, -, hγ⟩ := hW (e o).snd w₁
  obtain ⟨K, hK⟩ := h.card_mul_pow_le hn (x := o) (R := 2 + L) (by positivity)
  set A : ℝ := L / (5 * 4 ^ k) with hA
  have hApos : 0 < A := by positivity
  set ε : ℝ := min (1 / 2) (A / (|K| + 1)) with hεdef
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε2 : ε ≤ 1 / 2 := min_le_left _ _
  have hεA : ε ≤ A / (|K| + 1) := min_le_right _ _
  obtain ⟨S, hS, hsepS, -, hS1, -⟩ := exists_euclid_net k (e o).fst (δ := 4 * ε) (by positivity)
    (by linarith)
  set m : ℕ := ⌊L / (5 * ε)⌋₊ + 1 with hm
  let pt : (𝔼 k) × ℕ → C := fun p ↦ e.symm (WithLp.toLp 2 (p.1, γ (5 * ε * p.2)))
  have hγmem : ∀ i : ℕ, i < m → 5 * ε * (i : ℝ) ∈ Icc 0 L := by
    intro i hi
    refine ⟨by positivity, ?_⟩
    have h1 : (i : ℝ) ≤ L / (5 * ε) := (Nat.cast_le.2 (by omega : i ≤ ⌊L / (5 * ε)⌋₊)).trans
      (Nat.floor_le (by positivity))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hdist : ∀ p ∈ S ×ˢ Finset.range m, ∀ q ∈ S ×ˢ Finset.range m, p ≠ q →
      4 * ε < dist (pt p) (pt q) := by
    intro p hp q hq hpq
    rw [Finset.mem_product, Finset.mem_range] at hp hq
    have hd : dist (pt p) (pt q) = dist (WithLp.toLp 2 (p.1, γ (5 * ε * p.2)))
        (WithLp.toLp 2 (q.1, γ (5 * ε * q.2))) := by
      simp only [pt]; exact e.symm.dist_eq _ _
    rw [hd]
    by_cases hs : p.1 = q.1
    · have hne : p.2 ≠ q.2 := fun h ↦ hpq (Prod.ext hs h)
      have h1 := WithLp.dist_snd_le (p := 2) (WithLp.toLp 2 (p.1, γ (5 * ε * p.2)))
        (WithLp.toLp 2 (q.1, γ (5 * ε * q.2)))
      have h2 : dist (γ (5 * ε * p.2)) (γ (5 * ε * q.2)) = |5 * ε * p.2 - 5 * ε * q.2| :=
        hγ _ (hγmem _ hp.2) _ (hγmem _ hq.2)
      have h3 : (1 : ℝ) ≤ |(p.2 : ℝ) - q.2| := by
        rcases lt_or_gt_of_ne hne with h | h
        · have : (p.2 : ℝ) + 1 ≤ q.2 := by exact_mod_cast h
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        · have : (q.2 : ℝ) + 1 ≤ p.2 := by exact_mod_cast h
          rw [abs_of_nonneg (by linarith)]; linarith
      have h4 : |5 * ε * p.2 - 5 * ε * q.2| = 5 * ε * |(p.2 : ℝ) - q.2| := by
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 5 * ε)]
      have h1' : dist (γ (5 * ε * p.2)) (γ (5 * ε * q.2)) ≤ dist
          (WithLp.toLp 2 (p.1, γ (5 * ε * p.2))) (WithLp.toLp 2 (q.1, γ (5 * ε * q.2))) := h1
      nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 5 * ε)]
    · have h1 := WithLp.dist_fst_le (p := 2) (WithLp.toLp 2 (p.1, γ (5 * ε * p.2)))
        (WithLp.toLp 2 (q.1, γ (5 * ε * q.2)))
      have h1' : dist p.1 q.1 ≤ dist
          (WithLp.toLp 2 (p.1, γ (5 * ε * p.2))) (WithLp.toLp 2 (q.1, γ (5 * ε * q.2))) := h1
      have := hsepS p.1 hp.1 q.1 hq.1 hs
      linarith
  have hinj : Set.InjOn pt ↑(S ×ˢ Finset.range m) := fun p hp q hq hpq ↦ by
    by_contra hne
    have := hdist p hp q hq hne
    rw [hpq, dist_self] at this
    linarith
  have hmem : ↑((S ×ˢ Finset.range m).image pt) ⊆ closedBall o (2 + L) := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    rw [Finset.mem_product, Finset.mem_range] at hp
    rw [mem_closedBall]
    have hd : dist (pt p) o = dist (WithLp.toLp 2 (p.1, γ (5 * ε * p.2))) (e o) := by
      simp only [pt]
      rw [← e.dist_eq]; simp
    rw [hd]
    have h1 : dist p.1 (e o).fst ≤ 2 := mem_closedBall.1 (hS (Finset.mem_coe.2 hp.1))
    have h2 : dist (γ (5 * ε * p.2)) (e o).snd ≤ L := by
      have := hγ _ (hγmem _ hp.2) 0 ⟨le_rfl, hLpos.le⟩
      rw [hγ0] at this
      rw [this, sub_zero, abs_of_nonneg (hγmem _ hp.2).1]
      exact (hγmem _ hp.2).2
    exact (dist_withLp_le _ _).trans (add_le_add h1 h2)
  have hsepP : ∀ a ∈ (S ×ˢ Finset.range m).image pt, ∀ b ∈ (S ×ˢ Finset.range m).image pt,
      a ≠ b → 4 * ε < dist a b := by
    intro a ha b hb hab
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hb
    exact hdist p hp q hq (fun h ↦ hab (by rw [h]))
  have hcardP : ((S ×ˢ Finset.range m).image pt).card = S.card * m := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range]
  have hKF := hK (4 * ε) (by positivity) (by linarith) _ hmem hsepP
  have hεn : ε ^ n ≤ (4 * ε) ^ n := pow_le_pow_left₀ hε.le (by linarith) n
  have hFc : (S.card : ℝ) * m * ε ^ n ≤ K := by
    rw [hcardP] at hKF
    push_cast at hKF
    calc (S.card : ℝ) * m * ε ^ n ≤ (S.card : ℝ) * m * (4 * ε) ^ n := by gcongr
      _ ≤ K := hKF
  have hmL : L / (5 * ε) ≤ m := by
    rw [hm]; push_cast
    exact (Nat.lt_floor_add_one _).le
  have hεn' : ε ^ k ≤ ε ^ n := pow_le_pow_of_le_one hε.le (by linarith) hnk
  have hcard0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have h1 : (S.card : ℝ) * (L / (5 * ε)) * ε ^ k ≤ K := by
    calc _ ≤ (S.card : ℝ) * m * ε ^ n := by gcongr
      _ ≤ K := hFc
  have h2 : (S.card : ℝ) * (L / (5 * ε)) * ε ^ k =
      ((S.card : ℝ) * (4 * ε) ^ k) * (A / ε) := by
    rw [hA, mul_pow]; field_simp
  have h3 : A / ε ≤ ((S.card : ℝ) * (4 * ε) ^ k) * (A / ε) :=
    le_mul_of_one_le_left (by positivity) hS1
  have h4 : |K| + 1 ≤ A / ε := by
    rw [le_div_iff₀ hε]; rw [le_div_iff₀ (by positivity)] at hεA; linarith
  linarith [le_abs_self K]

end IsRicciLimit

end RicciGeometry
