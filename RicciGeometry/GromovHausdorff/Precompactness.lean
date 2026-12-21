module

public import RicciGeometry.GromovHausdorff.ConvergenceGluing
public import RicciGeometry.Comparison.ComponentReduction
public import IntermediateCurvature.Paper.Split

/-!
# Precompactness of manifolds with Ricci curvature bounded below (lecture notes, Corollary 9.8)

Readings:
* The pointed metric space of a pointed complete Riemannian manifold
  `(M, g, p)` is the connected component of `p` with the Riemannian distance,
  `PointedComponent n p = MetricOf (componentOpens (𝔼 n) p)` (a disconnected `M` is not a metric
  space; Definition 9.6 only inspects balls around `p`, which lie in that component). It is a
  proper (`instProperSpacePointedComponent`, Hopf–Rinow) geodesic metric space.
* "Precompact in the pointed Gromov–Hausdorff topology" is read sequentially:
  every sequence has a subsequence converging in the sense of Definition 9.6
  (`PointedGHConverges`) to a pointed proper metric space in the same universe.

Main results:
* `exists_finset_cover_ball_pow` — iteration of a halving cover: `C^m` balls of radius `r/2^m`.
* `exists_subseq_pointedGHConverges_of_ricciGE_geodesic` — supplement (not printed): the limit
  is moreover geodesic.
* `exists_subseq_pointedGHConverges_of_ricciGE` — **Corollary 9.8** (p. 53).

Route: `Ric ≥ (n−1)k` implies `Ric ≥ (n−1) min k 0` (monotonicity; Bishop–Gromov for
`k > 0` is not needed), Theorem 9.5(ii) (`exists_finset_cover`, no connectedness) iterated gives
uniform covering numbers of all balls at all scales, Gromov precompactness
(`IntermediateCurvature.gromovPrecompactness`) gives `PointedConverges`, and the gluing bridge
(`pointedGHConverges_of_pointedConverges`) gives Definition 9.6.
-/

@[expose] public section

noncomputable section

open Set Metric Manifold Bundle Filter
open scoped ENNReal Manifold ContDiff

universe u

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Euclidean space is locally connected (a shortcut for instance search on the model space). -/
local instance instLocallyConnectedSpaceEuclidean' (n : ℕ) : LocallyConnectedSpace (𝔼 n) :=
  inferInstance

/-- **The pointed metric space of a pointed manifold**: the
connected component of `p` with the Riemannian distance (`dist = edist.toReal`, finite on a
connected component). -/
abbrev PointedComponent (n : ℕ) {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] (p : M) :
    Type u :=
  MetricOf (componentOpens (𝔼 n) p)

/-- The base point `p` of `PointedComponent n p`. -/
def PointedComponent.base (n : ℕ) {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] (p : M) :
    PointedComponent n p :=
  toMetricOf ⟨p, mem_componentOpens _ p⟩

/-- The component of a point of a complete Riemannian manifold is a proper metric space
(Hopf–Rinow). -/
instance instProperSpacePointedComponent {n : ℕ} {M : Type u} [EMetricSpace M]
    [ChartedSpace (𝔼 n) M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] (p : M) :
    ProperSpace (PointedComponent n p) :=
  properSpace_metricOf 𝓘(ℝ, 𝔼 n) (componentOpens (𝔼 n) p)

/-- The component of a point of a Riemannian manifold is a geodesic space (proper length space,
Hopf–Rinow). -/
theorem isGeodesicSpace_pointedComponent {n : ℕ} {M : Type u} [EMetricSpace M]
    [ChartedSpace (𝔼 n) M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] (p : M) :
    IsGeodesicSpace (PointedComponent n p) :=
  (isLengthSpace_metricOf 𝓘(ℝ, 𝔼 n) (componentOpens (𝔼 n) p)).isGeodesicSpace

/-- **Iterated halving covers.** If every ball `B_r(w)`, `0 < r < R₀`, is covered by at most `C`
balls of radius `r/2`, then every ball `B_r(x)`, `0 < r < R₀`, is covered by at most `C^m` balls
of radius `r/2^m`. -/
theorem exists_finset_cover_ball_pow {Z : Type*} [PseudoMetricSpace Z] {R₀ C : ℝ}
    (hC : ∀ w : Z, ∀ r : ℝ, 0 < r → r < R₀ →
      ∃ s : Finset Z, (s.card : ℝ) ≤ C ∧ ball w r ⊆ ⋃ z ∈ s, ball z (r / 2))
    (m : ℕ) (x : Z) {r : ℝ} (hr : 0 < r) (hrR : r < R₀) :
    ∃ s : Finset Z, (s.card : ℝ) ≤ C ^ m ∧ ball x r ⊆ ⋃ z ∈ s, ball z (r / 2 ^ m) := by
  classical
  have hC0 : 0 ≤ C := by
    obtain ⟨s, hs, -⟩ := hC x r hr hrR
    exact (Nat.cast_nonneg _).trans hs
  induction m with
  | zero => exact ⟨{x}, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨s, hs, hcov⟩ := ih
    have hrm : 0 < r / 2 ^ m := by positivity
    have hrmR : r / 2 ^ m < R₀ :=
      lt_of_le_of_lt (div_le_self hr.le (one_le_pow₀ one_le_two)) hrR
    have ht : ∀ z : Z, ∃ t : Finset Z, (t.card : ℝ) ≤ C ∧
        ball z (r / 2 ^ m) ⊆ ⋃ w ∈ t, ball w (r / 2 ^ (m + 1)) := by
      intro z
      obtain ⟨t, ht, htc⟩ := hC z (r / 2 ^ m) hrm hrmR
      refine ⟨t, ht, ?_⟩
      rwa [pow_succ, ← div_div]
    choose t ht using ht
    refine ⟨s.biUnion t, ?_, ?_⟩
    · calc ((s.biUnion t).card : ℝ) ≤ ∑ z ∈ s, ((t z).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ s, C := Finset.sum_le_sum fun z _ ↦ (ht z).1
        _ = s.card * C := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ C ^ m * C := mul_le_mul_of_nonneg_right hs hC0
        _ = C ^ (m + 1) := (pow_succ C m).symm
    · intro y hy
      obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hcov hy)
      obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.1 ((ht z).2 hyz)
      exact mem_iUnion₂.2 ⟨w, Finset.mem_biUnion.2 ⟨z, hz, hw⟩, hyw⟩

section Corollary

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]

/-- **Uniform covering numbers** of the pointed components (Theorem 9.5(ii) iterated): for
`n ≥ 1` and `Ric ≥ (n − 1)k` there is `N(R, θ)` such that every closed ball `B̄_R(p_i)` of the
component of `p_i` is covered by at most `N(R, θ)` closed `θ`-balls. -/
theorem exists_uniform_cover_pointedComponent (hn : 1 ≤ n) {k : ℝ}
    (hRic : ∀ i, RicciGE n (M i) (((n : ℝ) - 1) * k)) (p : ∀ i, M i) :
    ∃ N : ℝ → ℝ → ℕ, ∀ i (R θ : ℝ), 0 < R → 0 < θ →
      ∃ s : Finset (PointedComponent n (p i)), s.card ≤ N R θ ∧
        closedBall (PointedComponent.base n (p i)) R ⊆ ⋃ w ∈ s, closedBall w θ := by
  -- monotonicity of the Ricci lower bound: `k ↦ min k 0`
  have hn' : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hRic' : ∀ i, RicciGE n (M i) (((n : ℝ) - 1) * min k 0) := fun i x e v ↦
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left k 0) hn')
      (sq_nonneg _)) (hRic i x e v)
  -- Theorem 9.5(ii) on the components, at radius bound `4R`
  have hC : ∀ R : ℝ, ∃ C : ℝ, 0 < R → ∀ i, ∀ w : PointedComponent n (p i), ∀ r : ℝ, 0 < r →
      r < 4 * R → ∃ s : Finset (PointedComponent n (p i)), (s.card : ℝ) ≤ C ∧
        ball w r ⊆ ⋃ z ∈ s, ball z (r / 2) := by
    intro R
    by_cases hR : 0 < R
    · obtain ⟨C, hC⟩ := exists_finset_cover.{u} n hn (min k 0) (min_le_right k 0) (4 * R)
        (by linarith)
      refine ⟨C, fun _ i w r hr hrR ↦ ?_⟩
      obtain ⟨s, hs, hcov⟩ := hC (componentOpens (𝔼 n) (p i))
        (ricciGE_restrict (componentOpens (𝔼 n) (p i)) (hRic' i)) (ofMetricOf w) r hr hrR
      refine ⟨s.map ⟨toMetricOf, fun _ _ h ↦ h⟩, by simpa using hs, fun y hy ↦ ?_⟩
      have hy' : ofMetricOf y ∈ eball (ofMetricOf w) (ENNReal.ofReal r) :=
        mem_eball_iff_toMetricOf.2 hy
      obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 (hcov hy')
      exact mem_iUnion₂.2 ⟨toMetricOf c, Finset.mem_map_of_mem _ hc,
        mem_eball_iff_toMetricOf.1 hyc⟩
    · exact ⟨0, fun h ↦ absurd h hR⟩
  choose C hC using hC
  have hm : ∀ R θ : ℝ, ∃ m : ℕ, 2 * R / θ < 2 ^ m := fun R θ ↦
    pow_unbounded_of_one_lt (2 * R / θ) one_lt_two
  choose m hm using hm
  refine ⟨fun R θ ↦ ⌈C R ^ m R θ⌉₊, fun i R θ hR hθ ↦ ?_⟩
  obtain ⟨s, hs, hcov⟩ := exists_finset_cover_ball_pow (hC R hR i) (m R θ)
    (PointedComponent.base n (p i)) (r := 2 * R) (by positivity) (by linarith)
  have hrad : 2 * R / 2 ^ m R θ ≤ θ := by
    have h := hm R θ
    rw [div_lt_iff₀ hθ] at h
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨s, ?_, fun y hy ↦ ?_⟩
  · exact_mod_cast hs.trans (Nat.le_ceil _)
  · have hy2 : y ∈ ball (PointedComponent.base n (p i)) (2 * R) := by
      rw [mem_closedBall] at hy
      rw [mem_ball]
      linarith
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hcov hy2)
    exact mem_iUnion₂.2 ⟨z, hz, ball_subset_closedBall.trans (closedBall_subset_closedBall hrad)
      hyz⟩

/-- **Corollary 9.8, with a geodesic limit** (supplement; the geodesy of the limit is not printed
in the notes). For `n ≥ 1`, `k ∈ ℝ`, every sequence of pointed complete Riemannian
`n`-manifolds `(M i, p i)` with `Ric ≥ (n − 1)k` has a subsequence whose pointed components
converge (Definition 9.6) to a pointed proper geodesic metric space `(Y, y)`. -/
theorem exists_subseq_pointedGHConverges_of_ricciGE_geodesic (hn : 1 ≤ n) (k : ℝ)
    (hRic : ∀ i, RicciGE n (M i) (((n : ℝ) - 1) * k)) (p : ∀ i, M i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Y : Type u) (_ : MetricSpace Y) (_ : ProperSpace Y) (y : Y),
      IsGeodesicSpace Y ∧ PointedGHConverges (fun j ↦ PointedComponent.base n (p (φ j))) y := by
  obtain ⟨N, hN⟩ := exists_uniform_cover_pointedComponent hn hRic p
  obtain ⟨φ, Y, _, y, hφ, hYp, hYg, hconv⟩ := gromovPrecompactness.{u}
    (fun i ↦ PointedComponent n (p i)) (fun i ↦ PointedComponent.base n (p i)) N
    (fun i ↦ inferInstance) (fun i ↦ isGeodesicSpace_pointedComponent (p i)) hN
  exact ⟨φ, hφ, Y, inferInstance, hYp, y, hYg, pointedGHConverges_of_pointedConverges hconv⟩

/-- **Corollary 9.8** (lecture notes, p. 53). For `n ≥ 1` and `k ∈ ℝ`, the class
`M_{n,k} = {(Mⁿ, g, p) complete : Ric ≥ (n − 1)k}` is precompact in the pointed
Gromov–Hausdorff topology, in the sequential reading: every sequence of pointed complete
Riemannian `n`-manifolds `(M i, p i)` with `Ric ≥ (n − 1)k` has a subsequence converging in the
sense of Definition 9.6 to a pointed proper (hence complete and separable) metric space `(Y, y)`.
The pointed metric space of `(M i, p i)` is the connected component of `p i`; no
connectedness is assumed. -/
theorem exists_subseq_pointedGHConverges_of_ricciGE (hn : 1 ≤ n) (k : ℝ)
    (hRic : ∀ i, RicciGE n (M i) (((n : ℝ) - 1) * k)) (p : ∀ i, M i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Y : Type u) (_ : MetricSpace Y) (_ : ProperSpace Y) (y : Y),
      PointedGHConverges (fun j ↦ PointedComponent.base n (p (φ j))) y := by
  obtain ⟨φ, hφ, Y, _, _, y, -, h⟩ := exists_subseq_pointedGHConverges_of_ricciGE_geodesic hn k hRic p
  exact ⟨φ, hφ, Y, inferInstance, inferInstance, y, h⟩

end Corollary

end RicciGeometry
