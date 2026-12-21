module

public import RicciGeometry.GromovHausdorff.Convergence

/-!
# Moving the base point along a realization

If `(A i, a i) → (X, x)` in the sense of Definition 9.6 through a common realization
`(Ψi, Ψ)`, and `b i ∈ A i` has `Ψi i (b i) → Ψ y` for some `y ∈ X`, then `(A i, b i) → (X, y)`
(weakly, `PointedGHCloseConverges`).  Rebasing lemma used to feed the diagonal arguments
of the tangent-cone blow-up.
-/

@[expose] public section

open Set Metric Filter
open scoped Topology

noncomputable section

universe u v w

namespace RicciGeometry

open IntermediateCurvature

/-- The three clauses of Definition 9.6 for `(b, y)`, at one scale, eventually in `i`, from the
clauses for `(a, x)` and `Ψi i (b i) → Ψ y`. -/
theorem eventually_clause_of_near_base {A : ℕ → Type u} [∀ i, MetricSpace (A i)] {X : Type v}
    [MetricSpace X] {Z : Type w} [MetricSpace Z] {Ψi : ∀ i, A i → Z} {Ψ : X → Z}
    (hΨi : ∀ i, Isometry (Ψi i)) (hΨ : Isometry Ψ) {a : ∀ i, A i} {x : X}
    (hclause : ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
      dist (Ψi i (a i)) (Ψ x) ≤ ε ∧
      Ψi i '' closedBall (a i) R ⊆ cthickening ε (Ψ '' closedBall x (R + ε)) ∧
      Ψ '' closedBall x R ⊆ cthickening ε (Ψi i '' closedBall (a i) (R + ε)))
    {y : X} {b : ∀ i, A i}
    (hb : Tendsto (fun i ↦ dist (Ψi i (b i)) (Ψ y)) atTop (𝓝 0)) {ε R : ℝ} (hε : 0 < ε)
    (hR : 0 < R) :
    ∀ᶠ i in atTop, dist (Ψi i (b i)) (Ψ y) ≤ ε ∧
      Ψi i '' closedBall (b i) R ⊆ cthickening ε (Ψ '' closedBall y (R + ε)) ∧
      Ψ '' closedBall y R ⊆ cthickening ε (Ψi i '' closedBall (b i) (R + ε)) := by
  have hd0 : 0 ≤ dist y x := dist_nonneg
  obtain ⟨i₀, hi₀⟩ := hclause (ε / 4) (by positivity) (R + dist y x + 2 * ε) (by linarith)
  have hb' := hb.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))
  filter_upwards [eventually_ge_atTop i₀, hb'] with i hi hbi
  obtain ⟨h1, h2, h3⟩ := hi₀ i hi
  have hthick : ∀ {S : Set Z} {z : Z}, z ∈ cthickening (ε / 4) S → ∃ s ∈ S, dist z s < ε / 2 :=
    fun {S z} hz ↦ by
      obtain ⟨s, hs, h⟩ := mem_thickening_iff.1
        (cthickening_subset_thickening' (by positivity) (by linarith : ε / 4 < ε / 2) _ hz)
      exact ⟨s, hs, h⟩
  have hxy : dist (Ψ y) (Ψ x) = dist y x := hΨ.dist_eq y x
  have hba : dist (Ψi i (b i)) (Ψi i (a i)) ≤ ε / 4 + dist y x + ε / 4 := by
    have := dist_triangle4 (Ψi i (b i)) (Ψ y) (Ψ x) (Ψi i (a i))
    linarith [dist_comm (Ψ x) (Ψi i (a i))]
  refine ⟨by linarith, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    have hp1 : dist (Ψi i p) (Ψi i (b i)) ≤ R := by rw [(hΨi i).dist_eq]; exact hp
    have hpa : p ∈ closedBall (a i) (R + dist y x + 2 * ε) := by
      rw [mem_closedBall, ← (hΨi i).dist_eq]
      linarith [dist_triangle (Ψi i p) (Ψi i (b i)) (Ψi i (a i))]
    obtain ⟨s, ⟨w, hw, rfl⟩, hs⟩ := hthick (h2 ⟨p, hpa, rfl⟩)
    have hwy : dist w y ≤ R + ε := by
      rw [← hΨ.dist_eq]
      have := dist_triangle4 (Ψ w) (Ψi i p) (Ψi i (b i)) (Ψ y)
      linarith [dist_comm (Ψ w) (Ψi i p)]
    exact mem_cthickening_of_dist_le _ _ _ _ ⟨w, hwy, rfl⟩ (by
      linarith [dist_comm (Ψi i p) (Ψ w)])
  · rintro _ ⟨w, hw, rfl⟩
    have hw1 : dist (Ψ w) (Ψ y) ≤ R := by rw [hΨ.dist_eq]; exact hw
    have hwx : w ∈ closedBall x (R + dist y x + 2 * ε) := by
      rw [mem_closedBall, ← hΨ.dist_eq]
      linarith [dist_triangle (Ψ w) (Ψ y) (Ψ x)]
    obtain ⟨s, ⟨p, hp, rfl⟩, hs⟩ := hthick (h3 ⟨w, hwx, rfl⟩)
    have hpb : dist p (b i) ≤ R + ε := by
      rw [← (hΨi i).dist_eq]
      have := dist_triangle4 (Ψi i p) (Ψ w) (Ψ y) (Ψi i (b i))
      linarith [dist_comm (Ψ y) (Ψi i (b i)), dist_comm (Ψi i p) (Ψ w)]
    exact mem_cthickening_of_dist_le _ _ _ _ ⟨p, hpb, rfl⟩ (by linarith)

/-- **Rebase lemma.** Pointed Gromov–Hausdorff convergence `(A i, a i) → (X, x)` through a common
realization `(Ψi, Ψ)` implies `(A i, b i) → (X, y)` as soon as `Ψi i (b i) → Ψ y`. -/
theorem PointedGHCloseConverges.of_near_base {A : ℕ → Type u} [∀ i, MetricSpace (A i)]
    {X : Type v} [MetricSpace X] {Z : Type w} [MetricSpace Z] {Ψi : ∀ i, A i → Z} {Ψ : X → Z}
    (hΨi : ∀ i, Isometry (Ψi i)) (hΨ : Isometry Ψ) {a : ∀ i, A i} {x : X}
    (hclause : ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
      dist (Ψi i (a i)) (Ψ x) ≤ ε ∧
      Ψi i '' closedBall (a i) R ⊆ cthickening ε (Ψ '' closedBall x (R + ε)) ∧
      Ψ '' closedBall x R ⊆ cthickening ε (Ψi i '' closedBall (a i) (R + ε)))
    {y : X} {b : ∀ i, A i}
    (hb : Tendsto (fun i ↦ dist (Ψi i (b i)) (Ψ y)) atTop (𝓝 0)) :
    PointedGHCloseConverges b y := by
  classical
  set e : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1) with he_def
  have he : ∀ m, 0 < e m := fun m ↦ by positivity
  let P : ℕ → ℕ → Prop := fun m i ↦ ∃ f : A i → X, dist (f (b i)) y ≤ 4 * e m ∧
    DistortionLE f (closedBall (b i) ((m : ℝ) + 1)) (4 * e m) ∧
    ∀ w ∈ closedBall y (((m : ℝ) + 1) - 4 * e m),
      ∃ p ∈ closedBall (b i) ((m : ℝ) + 1), dist (f p) w ≤ 4 * e m
  have hP : ∀ m, ∀ᶠ i in atTop, P m i := fun m ↦
    (eventually_clause_of_near_base hΨi hΨ hclause hb (he m)
      (show (0 : ℝ) < (m : ℝ) + 1 by positivity)).mono
      fun i ⟨h1, h2, h3⟩ ↦ exists_map_of_isometry (hΨi i) hΨ (he m)
        (show (0 : ℝ) < (m : ℝ) + 1 by positivity) h1 h2 h3
  obtain ⟨m, hm, hmP⟩ := exists_tendsto_atTop_eventually hP
  have hf : ∀ i, ∃ f : A i → X, P (m i) i → dist (f (b i)) y ≤ 4 * e (m i) ∧
      DistortionLE f (closedBall (b i) ((m i : ℝ) + 1)) (4 * e (m i)) ∧
      ∀ w ∈ closedBall y (((m i : ℝ) + 1) - 4 * e (m i)),
        ∃ p ∈ closedBall (b i) ((m i : ℝ) + 1), dist (f p) w ≤ 4 * e (m i) := by
    intro i
    by_cases hi : P (m i) i
    · obtain ⟨f, hf⟩ := hi
      exact ⟨f, fun _ ↦ hf⟩
    · exact ⟨fun _ ↦ y, fun h ↦ absurd h hi⟩
  choose f hf using hf
  refine ⟨fun i ↦ (m i : ℝ) + 1, fun i ↦ 4 * e (m i), f, ?_, ?_, ?_⟩
  · exact tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hm)
  · have h0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (h0.comp hm).const_mul 4
  · exact hmP.mono fun i hi ↦ hf i hi

end RicciGeometry
