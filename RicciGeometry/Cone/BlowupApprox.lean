module

public import RicciGeometry.Cone.VolumeConeBlowup
public import RicciGeometry.GromovHausdorff.NearBase
public import RicciGeometry.GromovHausdorff.ConvergenceGluing
public import RicciGeometry.GromovHausdorff.LimitGeodesic
public import RicciGeometry.Comparison.LimitVolumeBoundsUpper

/-!
# Approximating a recentred blow-up by manifold points

`exists_blowup_approx`: let `(M_i, p_i) → (X, x)` through a common realization `(Ψi, Ψ)`, and let
`(C, o)` be a limit of the rescalings `(X, r_{φ j}⁻¹ d, x')`. For `z ∈ C`, `R > 0` and a family of
eventual conditions `Q j y k b` (carried through `hQ`, valid for `b` within `ε j` of `Ψ y`), there
are indices `k j → ∞`, centres `z' j ∈ X` with `d(x', z' j) ≤ (d(o, z) + 1) r_{φ j}` eventually and
points `q j ∈ M_{ms (k j)}` with `d(Ψi q_j, Ψ z'_j) ≤ ε j` and `Q j (z' j) (k j) (q j)`, such that
`(M_{ms (k j)}, (R r_{φ j})⁻¹ d, q_j) → (C, R⁻¹ d, z)` weakly.

The proof recentres the strong convergence at `z`, rebases the manifold sequence at each `z'_j`
(`PointedGHCloseConverges.of_near_base`), and diagonalizes with the `choose` pattern of
`isConeLimitData_of_blowup`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped Manifold ContDiff Topology

universe u v w

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- From the clauses of Definition 9.6 one gets a sequence `b i ∈ A i` with `Ψi i (b i) → Ψ y`. -/
theorem exists_seq_near_of_clause {A : ℕ → Type u} [∀ i, MetricSpace (A i)]
    [∀ i, ProperSpace (A i)] {X : Type v} [MetricSpace X] {Z : Type w} [MetricSpace Z]
    {Ψi : ∀ i, A i → Z} {Ψ : X → Z} (hΨi : ∀ i, Isometry (Ψi i)) {a : ∀ i, A i} {x : X}
    (hclause : ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
      dist (Ψi i (a i)) (Ψ x) ≤ ε ∧
      Ψi i '' closedBall (a i) R ⊆ cthickening ε (Ψ '' closedBall x (R + ε)) ∧
      Ψ '' closedBall x R ⊆ cthickening ε (Ψi i '' closedBall (a i) (R + ε)))
    (y : X) :
    ∃ b : ∀ i, A i, Tendsto (fun i ↦ dist (Ψi i (b i)) (Ψ y)) atTop (𝓝 0) := by
  classical
  have hP : ∀ m : ℕ, ∀ᶠ i in atTop, ∃ b : A i, dist (Ψi i b) (Ψ y) ≤ 1 / ((m : ℝ) + 1) :=
    fun m ↦ exists_near_of_clause hΨi hclause y (by positivity)
  obtain ⟨m, hm, hmP⟩ := exists_tendsto_atTop_eventually hP
  have hb : ∀ i, ∃ b : A i, (∃ b' : A i, dist (Ψi i b') (Ψ y) ≤ 1 / ((m i : ℝ) + 1)) →
      dist (Ψi i b) (Ψ y) ≤ 1 / ((m i : ℝ) + 1) := by
    intro i
    by_cases h : ∃ b' : A i, dist (Ψi i b') (Ψ y) ≤ 1 / ((m i : ℝ) + 1)
    · obtain ⟨b, hb⟩ := h
      exact ⟨b, fun _ ↦ hb⟩
    · exact ⟨a i, fun h' ↦ absurd h' h⟩
  choose b hb using hb
  refine ⟨b, ?_⟩
  have h0 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h0.comp hm)
    (Eventually.of_forall fun i ↦ dist_nonneg) (hmP.mono fun i hi ↦ hb i hi)

section Main

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]

omit [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n)
  (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] [∀ i, BorelSpace (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)] [∀ i, MeasurableSpace (M i)] in
/-- **Approximation of a recentred blow-up by manifold points**. The hypotheses
`IsGeodesicSpace X`, `r → 0` and `StrictMono φ` are not needed and are
omitted. -/
theorem exists_blowup_approx {p : ∀ i, M i}
    {X : Type v} [MetricSpace X] [ProperSpace X]
    {Z : Type w} [MetricSpace Z] {Ψi : ∀ i, PointedComponent n (p i) → Z} {Ψ : X → Z}
    (hΨi : ∀ i, Isometry (Ψi i)) (hΨ : Isometry Ψ) {x : X}
    (hclause : ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
      dist (Ψi i (PointedComponent.base n (p i))) (Ψ x) ≤ ε ∧
      Ψi i '' closedBall (PointedComponent.base n (p i)) R ⊆
        cthickening ε (Ψ '' closedBall x (R + ε)) ∧
      Ψ '' closedBall x R ⊆
        cthickening ε (Ψi i '' closedBall (PointedComponent.base n (p i)) (R + ε)))
    {ms : ℕ → ℕ} (hms : StrictMono ms)
    {x' : X} {C : Type v} [MetricSpace C] [ProperSpace C] {o : C} (hC : IsGeodesicSpace C)
    {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) {φ : ℕ → ℕ}
    (hconv : PointedGHConverges (fun j ↦ toRescaled (r (φ j)) x') o) (z : C) {R : ℝ}
    (hR : 0 < R) {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j)
    (Q : ℕ → X → ∀ k : ℕ, PointedComponent n (p (ms k)) → Prop)
    (hQ : ∀ (j : ℕ) (y : X), ∀ᶠ k in atTop, ∀ b : PointedComponent n (p (ms k)),
      dist (Ψi (ms k) b) (Ψ y) ≤ ε j → Q j y k b) :
    ∃ (k : ℕ → ℕ) (z' : ℕ → X) (q : ∀ j, PointedComponent n (p (ms (k j)))),
      Tendsto k atTop atTop ∧
      (∀ᶠ j in atTop, dist x' (z' j) ≤ (dist o z + 1) * r (φ j)) ∧
      (∀ j, dist (Ψi (ms (k j)) (q j)) (Ψ (z' j)) ≤ ε j ∧ Q j (z' j) (k j) (q j)) ∧
      PointedGHCloseConverges
        (X := fun j ↦ Rescaled (R * r (φ j)) (PointedComponent n (p (ms (k j)))))
        (fun j ↦ toRescaled (R * r (φ j)) (q j)) (toRescaled R z) := by
  classical
  -- recentre the strong convergence at `z`
  have hP : PointedConverges (fun j ↦ toRescaled (r (φ j)) x') o :=
    (pointedGHConverges_iff_pointedConverges hC).1 hconv
  obtain ⟨q', hq'c, hq'd⟩ := RicciGeometry.PointedConverges.exists_recenter hC hP z
  have hq'w := pointedGHCloseConverges_of_pointedConverges hq'c
  set z' : ℕ → X := fun j ↦ ofRescaled (q' j) with hz'
  have hresc : PointedGHCloseConverges
      (X := fun j ↦ Rescaled (R * r (φ j)) X)
      (fun j ↦ toRescaled (R * r (φ j)) (z' j)) (toRescaled R z) :=
    PointedGHCloseConverges.rescale_seq (fun j ↦ hr (φ j)) (a := z') hq'w hR
  -- clauses along the subsequence
  have hclause' : ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
      dist (Ψi (ms i) (PointedComponent.base n (p (ms i)))) (Ψ x) ≤ ε ∧
      Ψi (ms i) '' closedBall (PointedComponent.base n (p (ms i))) R ⊆
        cthickening ε (Ψ '' closedBall x (R + ε)) ∧
      Ψ '' closedBall x R ⊆
        cthickening ε (Ψi (ms i) '' closedBall (PointedComponent.base n (p (ms i))) (R + ε)) :=
    fun ε hε R hR ↦ by
      obtain ⟨i₀, hi₀⟩ := hclause ε hε R hR
      exact ⟨i₀, fun i hi ↦ hi₀ (ms i) (hi.trans (hms.id_le i))⟩
  -- one rebased sequence per stage
  have hseq : ∀ j, ∃ b : ∀ k, PointedComponent n (p (ms k)),
      Tendsto (fun k ↦ dist (Ψi (ms k) (b k)) (Ψ (z' j))) atTop (𝓝 0) := fun j ↦
    exists_seq_near_of_clause (fun k ↦ hΨi (ms k)) hclause' (z' j)
  choose b hb using hseq
  have hbc : ∀ j, PointedGHCloseConverges
      (X := fun k ↦ PointedComponent n (p (ms k))) (b j) (z' j) := fun j ↦
    (PointedGHCloseConverges.of_near_base (fun k ↦ hΨi (ms k)) hΨ hclause' (hb j))
  have hs : ∀ j, 0 < R * r (φ j) := fun j ↦ mul_pos hR (hr (φ j))
  have hj0 : Tendsto (fun j : ℕ ↦ 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hG : ∀ j, ∃ k, (∃ f : Rescaled (R * r (φ j)) (PointedComponent n (p (ms k))) →
        Rescaled (R * r (φ j)) X,
      IsCloseApprox f (toRescaled (R * r (φ j)) (b j k)) (toRescaled (R * r (φ j)) (z' j))
        ((j : ℝ) + 1) (1 / ((j : ℝ) + 1))) ∧
      dist (Ψi (ms k) (b j k)) (Ψ (z' j)) ≤ ε j ∧ Q j (z' j) k (b j k) ∧ j ≤ k := fun j ↦ by
    have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    have hd : ∀ᶠ k in atTop, dist (Ψi (ms k) (b j k)) (Ψ (z' j)) ≤ ε j :=
      (hb j).eventually (ge_mem_nhds (hε j))
    exact ((((hbc j).rescale (hs j)).eventually_isCloseApprox ((j : ℝ) + 1) hj).and
      (hd.and (((hQ j (z' j)).and hd).and (eventually_ge_atTop j)))).exists.imp
      fun k hk ↦ ⟨hk.1, hk.2.1, hk.2.2.1.1 _ hk.2.1, hk.2.2.2⟩
  choose N hN using hG
  choose f hf using fun j ↦ (hN j).1
  refine ⟨N, z', fun j ↦ b j (N j), tendsto_atTop_mono (fun j ↦ (hN j).2.2.2) tendsto_id,
    ?_, fun j ↦ ⟨(hN j).2.1, (hN j).2.2.1⟩, ?_⟩
  · filter_upwards [hq'd] with j hj
    have h2 : dist (q' j) (toRescaled (r (φ j)) x') = (r (φ j))⁻¹ * dist (z' j) x' :=
      dist_toRescaled (hr (φ j)) (z' j) x'
    rw [h2] at hj
    rw [dist_comm, mul_comm]
    exact (inv_mul_le_iff₀ (hr (φ j))).1 hj
  · exact hresc.of_approx f (fun j ↦ (j : ℝ) + 1) (fun j ↦ 1 / ((j : ℝ) + 1))
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop) hj0
      (Eventually.of_forall hf)

end Main

end RicciGeometry

