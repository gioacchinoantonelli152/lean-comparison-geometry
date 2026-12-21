module

public import RicciGeometry.Cone.VolumeConeScale
public import RicciGeometry.Cone.TangentCone

/-!
# Rescaled balls and precompactness of rescaled pointed components

Supporting infrastructure for the converse part of Theorem 16.18 (p. 100):

* `pghEDist_eball_rescaled` — `d_pGH((B_r(x), x), (B_r(0), 0)) = r · d_pGH` of the unit balls of
  `(X, r⁻¹ d)` and `ℝⁿ`;
* `pghEDist_eball_manifold_rescaled` — the same for a ball of a manifold, through its component;
* `exists_subseq_pointedGHConverges_rescaled` — Gromov precompactness for the rescaled pointed
  components `(M_i, s_i⁻¹ d, p_i)`, `0 < s_i ≤ 1`, `Ric ≥ −(n − 1)`, with a geodesic limit.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local instance instLocallyConnectedSpaceEuclideanVCB (n : ℕ) :
    LocallyConnectedSpace (𝔼 n) := inferInstance

/-- Scaling of balls: `d_pGH((B_r(x), x), (B_r(0), 0)) = r · d_pGH((B_1(x), x), (B_1(0), 0))` with
the left unit ball taken in `(X, r⁻¹ d)`. -/
theorem pghEDist_eball_rescaled {X : Type u} [MetricSpace X] (x : X) {r : ℝ} (hr : 0 < r)
    (n : ℕ) :
    pghEDist (EBall x r) (EBall (0 : 𝔼 n) r) (EBall.center x hr) (EBall.center 0 hr) =
      ENNReal.ofReal r * pghEDist (EBall (toRescaled r x) 1) (EBall (0 : 𝔼 n) 1)
        (EBall.center _ one_pos) (EBall.center _ one_pos) := by
  have hmem : ∀ a : EBall x r, toRescaled r a.1 ∈ eball (toRescaled r x) (ENNReal.ofReal 1) := by
    intro a
    have ha : dist x a.1 < r := mem_eball_ofReal_iff.1 a.2
    rw [mem_eball_ofReal_iff, dist_toRescaled hr, inv_mul_lt_iff₀ hr, mul_one]
    exact ha
  let φ : EBall x r → EBall (toRescaled r x) 1 := fun a ↦ ⟨toRescaled r a.1, hmem a⟩
  have hmem' : ∀ v : EBall (0 : 𝔼 n) r, r⁻¹ • v.1 ∈ eball (0 : 𝔼 n) (ENNReal.ofReal 1) := by
    intro v
    have hv : dist (0 : 𝔼 n) v.1 < r := mem_eball_ofReal_iff.1 v.2
    rw [mem_eball_ofReal_iff, dist_zero_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hr), inv_mul_lt_iff₀ hr, mul_one]
    rwa [dist_zero_left] at hv
  let ψ : EBall (0 : 𝔼 n) r → EBall (0 : 𝔼 n) 1 := fun v ↦ ⟨r⁻¹ • v.1, hmem' v⟩
  have h := pghEDist_eq_of_scale hr φ ?_ ?_ ψ ?_ ?_ (EBall.center x hr) (EBall.center 0 hr)
  · rw [h]
    congr 2
    exact Subtype.ext (by simp [ψ, EBall.center])
  · intro b
    have hb : dist (toRescaled r x) b.1 < 1 := mem_eball_ofReal_iff.1 b.2
    refine ⟨⟨ofRescaled b.1, ?_⟩, rfl⟩
    rw [mem_eball_ofReal_iff]
    have := dist_toRescaled hr x (ofRescaled b.1)
    rw [toRescaled_ofRescaled] at this
    rw [this, inv_mul_lt_iff₀ hr, mul_one] at hb
    exact hb
  · intro a b
    rw [EBall.dist_eq, EBall.dist_eq]
    show dist a.1 b.1 = r * dist (toRescaled r a.1) (toRescaled r b.1)
    rw [dist_toRescaled hr, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  · intro w
    have hw : dist (0 : 𝔼 n) w.1 < 1 := mem_eball_ofReal_iff.1 w.2
    refine ⟨⟨r • w.1, ?_⟩, Subtype.ext ?_⟩
    · rw [mem_eball_ofReal_iff, dist_zero_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      rw [dist_zero_left] at hw
      nlinarith
    · show r⁻¹ • r • w.1 = w.1
      rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  · intro a b
    rw [EBall.dist_eq, EBall.dist_eq]
    show dist a.1 b.1 = r * dist (r⁻¹ • a.1) (r⁻¹ • b.1)
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), ← mul_assoc,
      mul_inv_cancel₀ hr.ne', one_mul]

section Single

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

/-- Scaling of balls of a manifold, through the pointed component. -/
theorem pghEDist_eball_manifold_rescaled (p : M) {r : ℝ} (hr : 0 < r) :
    pghEDist (EBall p r) (EBall (0 : 𝔼 n) r) (EBall.center p hr) (EBall.center 0 hr) =
      ENNReal.ofReal r * pghEDist (EBall (toRescaled r (PointedComponent.base n p)) 1)
        (EBall (0 : 𝔼 n) 1) (EBall.center _ one_pos) (EBall.center _ one_pos) := by
  rw [← pghEDist_eball_rescaled (PointedComponent.base n p) hr n]
  exact (pghEDist_congr (eballIsometryEquiv (n := n) p r)
    (IsometryEquiv.refl (EBall (0 : 𝔼 n) r)) (EBall.center p hr) (EBall.center 0 hr)).symm

end Single

section Sequence

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]

/-- **Gromov precompactness for rescaled pointed components**: for `n ≥ 1`, `Ric ≥ −(n − 1)` and
scales `0 < s_i ≤ 1`, a subsequence of `(M_i, s_i⁻¹ d, p_i)` (components of `p_i`) converges in
the sense of Definition 9.6 to a pointed proper geodesic space. -/
theorem exists_subseq_pointedGHConverges_rescaled (hn : 1 ≤ n)
    (hRic : ∀ i, RicciGE n (M i) (((n : ℝ) - 1) * (-1))) (p : ∀ i, M i) {s : ℕ → ℝ}
    (hs : ∀ i, 0 < s i) (hs1 : ∀ i, s i ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Y : Type u) (_ : MetricSpace Y) (_ : ProperSpace Y) (y : Y),
      IsGeodesicSpace Y ∧
      PointedGHConverges (X := fun j ↦ Rescaled (s (φ j)) (PointedComponent n (p (φ j))))
        (fun j ↦ toRescaled (s (φ j)) (PointedComponent.base n (p (φ j)))) y := by
  -- halving covers on the components, radii `< 4R`
  have hC : ∀ R : ℝ, ∃ C : ℝ, 0 < R → ∀ i, ∀ w : PointedComponent n (p i), ∀ r : ℝ, 0 < r →
      r < 4 * R → ∃ t : Finset (PointedComponent n (p i)), (t.card : ℝ) ≤ C ∧
        ball w r ⊆ ⋃ z ∈ t, ball z (r / 2) := by
    intro R
    by_cases hR : 0 < R
    · obtain ⟨C, hC⟩ := exists_finset_cover.{u} n hn (-1) (by norm_num) (4 * R) (by linarith)
      refine ⟨C, fun _ i w r hr hrR ↦ ?_⟩
      obtain ⟨t, ht, hcov⟩ := hC (componentOpens (𝔼 n) (p i))
        (ricciGE_restrict (componentOpens (𝔼 n) (p i)) (hRic i)) (ofMetricOf w) r hr hrR
      refine ⟨t.map ⟨toMetricOf, fun _ _ h ↦ h⟩, by simpa using ht, fun y hy ↦ ?_⟩
      have hy' : ofMetricOf y ∈ eball (ofMetricOf w) (ENNReal.ofReal r) :=
        mem_eball_iff_toMetricOf.2 hy
      obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 (hcov hy')
      exact mem_iUnion₂.2 ⟨toMetricOf c, Finset.mem_map_of_mem _ hc,
        mem_eball_iff_toMetricOf.1 hyc⟩
    · exact ⟨0, fun h ↦ absurd h hR⟩
  choose C hC using hC
  -- the same halving covers on the rescaled components
  have hCs : ∀ R : ℝ, 0 < R → ∀ i, ∀ w : Rescaled (s i) (PointedComponent n (p i)), ∀ r : ℝ,
      0 < r → r < 4 * R → ∃ t : Finset (Rescaled (s i) (PointedComponent n (p i))),
        (t.card : ℝ) ≤ C R ∧ ball w r ⊆ ⋃ z ∈ t, ball z (r / 2) := by
    intro R hR i w r hr hrR
    have hsr : s i * r < 4 * R := by nlinarith [hs i, hs1 i]
    obtain ⟨t, ht, hcov⟩ := hC R hR i (ofRescaled w) (s i * r) (mul_pos (hs i) hr) hsr
    refine ⟨t.map ⟨toRescaled (s i), fun _ _ h ↦ h⟩, by simpa using ht, fun y hy ↦ ?_⟩
    have hy' : ofRescaled y ∈ ball (ofRescaled w) (s i * r) := by
      rw [mem_ball, dist_rescaled (hs i)] at hy
      rw [mem_ball]
      rwa [inv_mul_lt_iff₀ (hs i)] at hy
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 (hcov hy')
    refine mem_iUnion₂.2 ⟨toRescaled (s i) c, Finset.mem_map_of_mem _ hc, ?_⟩
    rw [mem_ball, dist_rescaled (hs i), ofRescaled_toRescaled, inv_mul_lt_iff₀ (hs i)]
    rw [mem_ball] at hyc
    linarith
  have hm : ∀ R θ : ℝ, ∃ m : ℕ, 2 * R / θ < 2 ^ m := fun R θ ↦
    pow_unbounded_of_one_lt (2 * R / θ) one_lt_two
  choose m hm using hm
  have hN : ∀ i (R θ : ℝ), 0 < R → 0 < θ →
      ∃ t : Finset (Rescaled (s i) (PointedComponent n (p i))),
        t.card ≤ ⌈C R ^ m R θ⌉₊ ∧
        closedBall (toRescaled (s i) (PointedComponent.base n (p i))) R ⊆
          ⋃ w ∈ t, closedBall w θ := by
    intro i R θ hR hθ
    obtain ⟨t, ht, hcov⟩ := exists_finset_cover_ball_pow (hCs R hR i) (m R θ)
      (toRescaled (s i) (PointedComponent.base n (p i))) (r := 2 * R) (by positivity)
      (by linarith)
    have hrad : 2 * R / 2 ^ m R θ ≤ θ := by
      have h := hm R θ
      rw [div_lt_iff₀ hθ] at h
      rw [div_le_iff₀ (by positivity)]
      linarith
    refine ⟨t, ?_, fun y hy ↦ ?_⟩
    · exact_mod_cast ht.trans (Nat.le_ceil _)
    · have hy2 : y ∈ ball (toRescaled (s i) (PointedComponent.base n (p i))) (2 * R) := by
        rw [mem_closedBall] at hy
        rw [mem_ball]
        linarith
      obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hcov hy2)
      exact mem_iUnion₂.2 ⟨z, hz, ball_subset_closedBall.trans
        (closedBall_subset_closedBall hrad) hyz⟩
  obtain ⟨φ, Y, _, y, hφ, hYp, hYg, hconv⟩ := gromovPrecompactness.{u}
    (fun i ↦ Rescaled (s i) (PointedComponent n (p i)))
    (fun i ↦ toRescaled (s i) (PointedComponent.base n (p i))) (fun R θ ↦ ⌈C R ^ m R θ⌉₊)
    (fun i ↦ inferInstance)
    (fun i ↦ isGeodesicSpace_rescaled (isGeodesicSpace_pointedComponent (p i))) hN
  exact ⟨φ, hφ, Y, inferInstance, hYp, y, hYg, pointedGHConverges_of_pointedConverges hconv⟩

end Sequence

end RicciGeometry
