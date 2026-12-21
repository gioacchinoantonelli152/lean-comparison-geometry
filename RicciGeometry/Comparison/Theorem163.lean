module

public import RicciGeometry.Comparison.Theorem163Aux
public import RicciGeometry.Comparison.StratificationLowDim
public import RicciGeometry.Splitting.FlatSplit
public import RicciGeometry.Splitting.RicciLimitLowDim

/-!
# Theorem 16.3: `dim_H S_k ≤ k`

Lecture notes, p. 96.

* `IsNCRicciLimit.splitsEuclidean_of_isometry` — a tangent cone of a noncollapsed Ricci limit
  receiving an isometric copy of `ℝ^{k+1}` through its base point splits `ℝ^{k+1}` (`k + 1 ≤ n`):
  for `2 ≤ n` by the flat-splitting step, for `n = 1` because the cone is a line;
* `singularStratum_subset_quantStratum` — `S_k ⊆ S^k` for `k + 1 ≤ n`;
* `dimH_singularStratum_le` — for `IsNCRicciLimit`;
* `theorem_16_3` — **Theorem 16.3**, in the form of `Theorem163Statement`;
* `theorem163Statement` — the `∀`-closed statement.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Topology

universe u w

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- A tangent cone of a noncollapsed Ricci limit that receives an isometric copy of `ℝ^{k+1}` through
its base point splits `ℝ^{k+1}` (`k + 1 ≤ n`). -/
theorem IsNCRicciLimit.splitsEuclidean_of_isometry {n : ℕ} (hn : 1 ≤ n) {X : Type w}
    [MetricSpace X] [ProperSpace X] {x : X} (h : IsNCRicciLimit.{u, w} n X x) {y : X}
    {C : Type w} [MetricSpace C] [ProperSpace C] {o : C} (hT : IsTangentCone X y C o) {k : ℕ}
    (hk : k + 1 ≤ n) {g : (𝔼 (k + 1)) → C} (hg : Isometry g) (hg0 : g 0 = o) :
    SplitsEuclidean (k + 1) C := by
  by_cases h2 : 2 ≤ n
  · obtain ⟨W, _, -, -, e, w₀, -⟩ := h.exists_isometryEquiv_withLp_of_isometry h2 hk hT hg hg0
    exact ⟨W, inferInstance, ⟨e⟩⟩
  · have hn1 : n = 1 := by omega
    have hk0 : k = 0 := by omega
    subst hk0
    subst hn1
    obtain ⟨M, _, _, _, _, _, _, _, _, _, hRic, p, hv, hconv⟩ := h.tangentCone hn hT
    have hline : IsLine (fun t : ℝ ↦ g (isometryEquivEuclideanOne.symm t)) := fun s t ↦ by
      rw [hg.dist_eq, IsometryEquiv.dist_eq, Real.dist_eq]
    obtain ⟨e⟩ := ricciLimit_isometryEquiv_real_of_eq_one rfl p hconv hline
    exact splitsEuclidean_of_isometryEquiv_euclidean le_rfl (e.trans isometryEquivEuclideanOne.symm)

/-- **J1.** `S_k ⊆ S^k` for a noncollapsed Ricci limit and `k + 1 ≤ n`. -/
theorem singularStratum_subset_quantStratum {n : ℕ} (hn : 1 ≤ n) {X : Type w} [MetricSpace X]
    [ProperSpace X] {x : X} (h : IsNCRicciLimit.{u, w} n X x) {k : ℕ} (hk : k + 1 ≤ n) :
    singularStratum n X k ⊆ quantStratum X k := by
  rintro y ⟨-, hns⟩
  by_contra hy
  rw [mem_quantStratum_iff] at hy
  push Not at hy
  have hall : ∀ m : ℕ, ∃ (s : ℝ) (hs : 0 < s), s ≤ 1 ∧ ∃ (Z : Type w) (_ : MetricSpace Z) (z : Z),
      pghEDist (EBall y s) (EBall (WithLp.toLp 2 ((0 : 𝔼 (k + 1)), z)) s)
        (EBall.center y hs) (EBall.center _ hs) < ENNReal.ofReal (1 / ((m : ℝ) + 1) * s) := by
    intro m
    obtain ⟨r, hr, hy'⟩ := hy (1 / ((m : ℝ) + 1)) (by positivity)
    simp only [quantStratumAt, mem_ofPred_eq, not_forall, not_le] at hy'
    obtain ⟨Z, _, z, s, hs, -, hs1, hlt⟩ := hy'
    exact ⟨s, hs, hs1, Z, inferInstance, z, hlt⟩
  obtain ⟨C, _, _, o, hT, g, hg, hg0⟩ := h.exists_tangentCone_isometry_of_almost_flat hn hall
  exact hns C o hT (h.splitsEuclidean_of_isometry hn hT hk hg hg0)

/-- **J2.** `dim_H S_k ≤ k` for noncollapsed Ricci limits. -/
theorem dimH_singularStratum_le {n : ℕ} {X : Type w} [MetricSpace X] [ProperSpace X] {x : X}
    (h : IsNCRicciLimit.{u, w} n X x) (k : ℕ) : dimH (singularStratum n X k) ≤ k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨M, _, _, _, _, _, _, _, _, _, hRic, p, hv, hconv⟩ := h
    have := subsingleton_of_pointedGHConverges_dim_zero rfl p hconv
    rw [(Set.subsingleton_of_subsingleton (s := singularStratum 0 X k)).dimH_zero]
    exact bot_le
  · by_cases hk : k + 1 ≤ n
    · refine (dimH_mono (singularStratum_subset_quantStratum hn h hk)).trans ?_
      by_cases h2 : 2 ≤ n
      · exact dimH_quantStratum_le_of_two_le h2 h k
      · exact dimH_quantStratum_le_of_le_one (by omega) h k
    · refine (dimH_mono (subset_univ _)).trans ((h.dimH_le hn).trans ?_)
      exact_mod_cast (by omega : n ≤ k)

/-- **Theorem 16.3** (Cheeger–Colding). For a noncollapsed Ricci-limit space `X`,
`dim_H S_k ≤ k`, where `S_k` is the set of non-regular points no tangent cone at which splits
isometrically `ℝ^{k+1}`. -/
theorem theorem_16_3 {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)]
    [∀ i, ChartedSpace (𝔼 n) (M i)] [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
    [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n)
      (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
    [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
    (hRic : ∀ i, RicciGE n (M i) (-1)) (p : ∀ i, M i)
    (hv : ∃ v > 0, ∀ i, v ≤ (notesVolume n (M i) (eball (p i) (ENNReal.ofReal 1))).toReal)
    {X : Type w} [MetricSpace X] [ProperSpace X] {x : X}
    (hconv : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x) (k : ℕ) :
    dimH (singularStratum n X k) ≤ k :=
  dimH_singularStratum_le.{u, w}
    ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, hRic, p, hv, hconv⟩ k

/-- `Theorem163Statement` holds. -/
theorem theorem163Statement : Theorem163Statement.{u, w} := by
  intro n M _ _ _ _ _ _ _ _ _ hRic p hv X _ _ x hconv k
  exact theorem_16_3 hRic p hv hconv k

end RicciGeometry
