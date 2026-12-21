module

public import IntermediateCurvature.Metric.GromovApprox
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Pointed Gromov–Hausdorff convergence (lecture notes, Definition 9.6)

* `PointedGHConverges x y` — **Definition 9.6** (p. 52), read with the standing assumption of §9:
  the spaces `X i` and `Y` are proper metric spaces (hence complete and separable),
  and `(X i, x i) → (Y, y)` if there are **one** complete separable metric space `Z` and isometric
  embeddings `Ψ i : X i → Z`, `Ψ : Y → Z` such that for every `ε > 0`, `R > 0`, for all large `i`:
  `d_Z(Ψ i (x i), Ψ y) ≤ ε`, `Ψ i (B̄_R(x i)) ⊆ {z | d_Z(z, Ψ(B̄_{R+ε}(y))) ≤ ε}` and
  `Ψ(B̄_R(y)) ⊆ {z | d_Z(z, Ψ i (B̄_{R+ε}(x i))) ≤ ε}`.
* `PointedGHCloseConverges x y` — the weak diagonal map form: radii
  `T i → ∞`, errors `ε i → 0`, and eventually maps `f i` with `d(f i (x i), y) ≤ ε i`, distortion
  `≤ ε i` on `B̄_{T i}(x i)`, and every point of `B̄_{T i - ε i}(y)` within `ε i` of
  `f i (B̄_{T i}(x i))`.

Bridges proved here (explicit constants, no identification at equal `ε`):
* `PointedGHConverges.pointedGHCloseConverges`: a realization at scale `(ε, R)` gives a
  map with error `4ε` at radius `R` (`exists_map_of_isometry`); the diagonal choice uses
  `ε = 1/(m+1)`, `R = m+1`.
* `PointedGHCloseConverges.pointedConverges`: for a **geodesic** limit, Lemma C.4.1
  (`IntermediateCurvature.isPointedApprox_of_margin`) turns errors `ε i` at radius `T i` into
  pointed (strong) `7 ε i`-approximations at radius `T i - ε i`.
* `pointedGHCloseConverges_of_pointedConverges`: strong ⇒ weak, same
  `T i`, `ε i`, `f i`.
The converse direction (gluing) is in `RicciGeometry.GromovHausdorff.ConvergenceGluing`.
-/

@[expose] public section

open Set Metric Filter
open scoped Topology

noncomputable section

universe u v

namespace RicciGeometry

open IntermediateCurvature

/-- **Definition 9.6** (pointed Gromov–Hausdorff convergence, lecture notes p. 52), with the
standing assumption of §9 (every metric space is complete, separable and proper;
proper spaces are complete and separable, so the assumption is `[ProperSpace]`). The sequence
`(X i, d_i, x i)` converges to `(Y, d, y)` if there exist a complete separable metric space `Z`
and isometric embeddings `Ψi i : X i → Z`, `Ψ : Y → Z` such that for every `ε > 0` and `R > 0`
there is `i₀` with, for every `i ≥ i₀`: `d_Z(Ψi i (x i), Ψ y) ≤ ε`,
`Ψi i (B̄_R(x i)) ⊆ {z : d_Z(z, Ψ(B̄_{R+ε}(y))) ≤ ε}` and
`Ψ(B̄_R(y)) ⊆ {z : d_Z(z, Ψi i (B̄_{R+ε}(x i))) ≤ ε}` (closed balls, closed thickenings
`Metric.cthickening`). The realization `Z` is taken in `Type (max u v)`. -/
def PointedGHConverges {X : ℕ → Type u} [∀ i, MetricSpace (X i)] [∀ i, ProperSpace (X i)]
    (x : ∀ i, X i) {Y : Type v} [MetricSpace Y] [ProperSpace Y] (y : Y) : Prop :=
  ∃ (Z : Type (max u v)) (_ : MetricSpace Z), CompleteSpace Z ∧ TopologicalSpace.SeparableSpace Z ∧
    ∃ (Ψi : ∀ i, X i → Z) (Ψ : Y → Z), (∀ i, Isometry (Ψi i)) ∧ Isometry Ψ ∧
      ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
        dist (Ψi i (x i)) (Ψ y) ≤ ε ∧
        Ψi i '' closedBall (x i) R ⊆ cthickening ε (Ψ '' closedBall y (R + ε)) ∧
        Ψ '' closedBall y R ⊆ cthickening ε (Ψi i '' closedBall (x i) (R + ε))

/-- **Weak diagonal map form of pointed convergence**: there are radii
`T i → ∞`, errors `ε i → 0` and maps `f i : X i → Y` such that, for all large `i`,
`d(f i (x i), y) ≤ ε i`, the distortion of `f i` on `B̄_{T i}(x i)` is `≤ ε i`, and every point of
`B̄_{T i - ε i}(y)` is within `ε i` of `f i (B̄_{T i}(x i))`. -/
def PointedGHCloseConverges {X : ℕ → Type u} [∀ i, PseudoMetricSpace (X i)] (x : ∀ i, X i)
    {Y : Type v} [PseudoMetricSpace Y] (y : Y) : Prop :=
  ∃ (T ε : ℕ → ℝ) (f : ∀ i, X i → Y), Tendsto T atTop atTop ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, dist (f i (x i)) y ≤ ε i ∧ DistortionLE (f i) (closedBall (x i) (T i)) (ε i) ∧
      ∀ w ∈ closedBall y (T i - ε i), ∃ a ∈ closedBall (x i) (T i), dist (f i a) w ≤ ε i

/-- **Diagonal selection.** If, for every stage `m`, a property `P m i` holds for all large `i`,
then there are stages `m i → ∞` with `P (m i) i` for all large `i`. -/
theorem exists_tendsto_atTop_eventually {P : ℕ → ℕ → Prop} (hP : ∀ m, ∀ᶠ i in atTop, P m i) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ ∀ᶠ i in atTop, P (m i) i := by
  classical
  have hQ : ∀ m, ∃ N, ∀ i ≥ N, ∀ k ≤ m, P k i := fun m ↦
    eventually_atTop.1 ((eventually_all_finite (Set.finite_Iic m)).2 fun k _ ↦ hP k)
  choose N hN using hQ
  refine ⟨fun i ↦ Nat.findGreatest (fun m ↦ ∀ k ≤ m, P k i) i, ?_, ?_⟩
  · refine tendsto_atTop_atTop.2 fun M ↦ ⟨max M (N M), fun i hi ↦ ?_⟩
    exact Nat.le_findGreatest (le_of_max_le_left hi) (hN M i (le_of_max_le_right hi))
  · refine eventually_atTop.2 ⟨N 0, fun i hi ↦ ?_⟩
    exact Nat.findGreatest_spec (P := fun m ↦ ∀ k ≤ m, P k i) (Nat.zero_le i) (hN 0 i hi) _ le_rfl

/-- **From a common realization to a map** (one scale). If isometric embeddings `Φ : X → Z`,
`Ψ : Y → Z` satisfy the three clauses of Definition 9.6 at scale `(ε, R)`, then there is a map
`f : X → Y` with `d(f a, b) ≤ 4ε`, distortion `≤ 4ε` on `B̄_R(a)`, and every point of
`B̄_{R-4ε}(b)` within `4ε` of `f(B̄_R(a))`. -/
theorem exists_map_of_isometry {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] {Φ : X → Z} {Ψ : Y → Z} (hΦ : Isometry Φ) (hΨ : Isometry Ψ)
    {a : X} {b : Y} {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) (h1 : dist (Φ a) (Ψ b) ≤ ε)
    (h2 : Φ '' closedBall a R ⊆ cthickening ε (Ψ '' closedBall b (R + ε)))
    (h3 : Ψ '' closedBall b R ⊆ cthickening ε (Φ '' closedBall a (R + ε))) :
    ∃ f : X → Y, dist (f a) b ≤ 4 * ε ∧ DistortionLE f (closedBall a R) (4 * ε) ∧
      ∀ w ∈ closedBall b (R - 4 * ε), ∃ p ∈ closedBall a R, dist (f p) w ≤ 4 * ε := by
  have hthick : ∀ {S : Set Z} {z : Z}, z ∈ cthickening ε S → ∃ s ∈ S, dist z s < 2 * ε :=
    fun hz ↦ mem_thickening_iff.1 (cthickening_subset_thickening' (by linarith) (by linarith) _ hz)
  have hf : ∀ p : X, ∃ q : Y, p ∈ closedBall a R → dist (Φ p) (Ψ q) < 2 * ε := by
    intro p
    by_cases hp : p ∈ closedBall a R
    · obtain ⟨s, ⟨q, -, rfl⟩, hs⟩ := hthick (h2 ⟨p, hp, rfl⟩)
      exact ⟨q, fun _ ↦ hs⟩
    · exact ⟨b, fun h ↦ absurd h hp⟩
  choose f hf using hf
  have ha : a ∈ closedBall a R := mem_closedBall_self hR.le
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [← hΨ.dist_eq]
    have := hf a ha
    linarith [dist_triangle (Ψ (f a)) (Φ a) (Ψ b), dist_comm (Ψ (f a)) (Φ a)]
  · intro p hp p' hp'
    rw [← hΨ.dist_eq, ← hΦ.dist_eq]
    have e := dist_dist_dist_le (Ψ (f p)) (Ψ (f p')) (Φ p) (Φ p')
    rw [Real.dist_eq] at e
    have e1 := hf p hp
    have e2 := hf p' hp'
    linarith [dist_comm (Ψ (f p)) (Φ p), dist_comm (Ψ (f p')) (Φ p')]
  · intro w hw
    have hwR : w ∈ closedBall b R := closedBall_subset_closedBall (by linarith) hw
    obtain ⟨s, ⟨p, -, rfl⟩, hs⟩ := hthick (h3 ⟨w, hwR, rfl⟩)
    have hwb : dist (Ψ w) (Ψ b) ≤ R - 4 * ε := by rw [hΨ.dist_eq]; exact hw
    have hp : p ∈ closedBall a R := by
      rw [mem_closedBall, ← hΦ.dist_eq]
      linarith [dist_triangle4 (Φ p) (Ψ w) (Ψ b) (Φ a), dist_comm (Ψ w) (Φ p),
        dist_comm (Ψ b) (Φ a)]
    refine ⟨p, hp, ?_⟩
    rw [← hΨ.dist_eq]
    have := hf p hp
    linarith [dist_triangle (Ψ (f p)) (Φ p) (Ψ w), dist_comm (Ψ (f p)) (Φ p),
      dist_comm (Ψ w) (Φ p)]

section Bridges

variable {X : ℕ → Type u} {Y : Type v}

/-- **Definition 9.6 ⇒ weak maps**: no length hypothesis. At stage `m` the
realization is used at `ε = 1/(m+1)`, `R = m+1`; the resulting maps have error
`4/(m+1)` at radius `m+1`. -/
theorem PointedGHConverges.pointedGHCloseConverges [∀ i, MetricSpace (X i)]
    [∀ i, ProperSpace (X i)] {x : ∀ i, X i} [MetricSpace Y] [ProperSpace Y] {y : Y}
    (h : PointedGHConverges x y) : PointedGHCloseConverges x y := by
  classical
  obtain ⟨Z, _, -, -, Ψi, Ψ, hΨi, hΨ, hconv⟩ := h
  set e : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1) with he_def
  have he : ∀ m, 0 < e m := fun m ↦ by positivity
  let P : ℕ → ℕ → Prop := fun m i ↦ ∃ f : X i → Y, dist (f (x i)) y ≤ 4 * e m ∧
    DistortionLE f (closedBall (x i) ((m : ℝ) + 1)) (4 * e m) ∧
    ∀ w ∈ closedBall y (((m : ℝ) + 1) - 4 * e m),
      ∃ p ∈ closedBall (x i) ((m : ℝ) + 1), dist (f p) w ≤ 4 * e m
  have hP : ∀ m, ∀ᶠ i in atTop, P m i := by
    intro m
    obtain ⟨i₀, hi₀⟩ := hconv (e m) (he m) ((m : ℝ) + 1) (by positivity)
    refine eventually_atTop.2 ⟨i₀, fun i hi ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := hi₀ i hi
    exact exists_map_of_isometry (hΨi i) hΨ (he m) (by positivity) h1 h2 h3
  obtain ⟨m, hm, hmP⟩ := exists_tendsto_atTop_eventually hP
  have hf : ∀ i, ∃ f : X i → Y, P (m i) i → dist (f (x i)) y ≤ 4 * e (m i) ∧
      DistortionLE f (closedBall (x i) ((m i : ℝ) + 1)) (4 * e (m i)) ∧
      ∀ w ∈ closedBall y (((m i : ℝ) + 1) - 4 * e (m i)),
        ∃ p ∈ closedBall (x i) ((m i : ℝ) + 1), dist (f p) w ≤ 4 * e (m i) := by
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

/-- **Weak maps ⇒ strong pointed convergence for a geodesic limit** (Lemma C.4.1):
errors `ε i` at radius `T i` give pointed `7 ε i`-approximations at radius `T i - ε i`. -/
theorem PointedGHCloseConverges.pointedConverges [∀ i, PseudoMetricSpace (X i)] {x : ∀ i, X i}
    [PseudoMetricSpace Y] {y : Y} (hY : IsGeodesicSpace Y) (h : PointedGHCloseConverges x y) :
    PointedConverges x y := by
  obtain ⟨T, ε, f, hT, hε, hf⟩ := h
  have hTε : Tendsto (fun i ↦ T i - ε i) atTop atTop := by
    simpa [sub_eq_add_neg] using hT.atTop_add hε.neg
  have hg : ∀ i, ∃ g : X i → Y, (0 ≤ T i - ε i ∧ dist (f i (x i)) y ≤ ε i ∧
      DistortionLE (f i) (closedBall (x i) (T i)) (ε i) ∧
      ∀ w ∈ closedBall y (T i - ε i), ∃ a ∈ closedBall (x i) (T i), dist (f i a) w ≤ ε i) →
      IsPointedApprox g (x i) y (T i - ε i) (7 * ε i) := by
    intro i
    by_cases hi : 0 ≤ T i - ε i ∧ dist (f i (x i)) y ≤ ε i ∧
      DistortionLE (f i) (closedBall (x i) (T i)) (ε i) ∧
      ∀ w ∈ closedBall y (T i - ε i), ∃ a ∈ closedBall (x i) (T i), dist (f i a) w ≤ ε i
    · obtain ⟨h0, h1, h2, h3⟩ := hi
      obtain ⟨g, hg, -⟩ := isPointedApprox_of_margin hY h1 h2 h3 (dist_nonneg.trans h1) h0 le_rfl
      exact ⟨g, fun _ ↦ hg⟩
    · exact ⟨fun _ ↦ y, fun h ↦ absurd h hi⟩
  choose g hg using hg
  refine ⟨fun i ↦ T i - ε i, fun i ↦ 7 * ε i, g, hTε, by simpa using hε.const_mul 7, ?_⟩
  filter_upwards [hTε.eventually_ge_atTop 0, hf] with i h0 hi
  exact hg i ⟨h0, hi⟩

/-- **Strong ⇒ weak** (same `T i`, `ε i`, `f i`). -/
theorem pointedGHCloseConverges_of_pointedConverges
    [∀ i, PseudoMetricSpace (X i)] {x : ∀ i, X i} [PseudoMetricSpace Y] {y : Y}
    (h : PointedConverges x y) : PointedGHCloseConverges x y := by
  obtain ⟨T, ε, f, hT, hε, hf⟩ := h
  refine ⟨T, ε, f, hT, hε, ?_⟩
  filter_upwards [hT.eventually_ge_atTop 0, hf] with i h0 hi
  have hε0 : 0 ≤ ε i := hi.nonneg h0
  refine ⟨by rw [hi.map_base, dist_self]; exact hε0, hi.distortion, fun w hw ↦ ?_⟩
  exact hi.dense w (closedBall_subset_closedBall (by linarith) hw)

end Bridges

end RicciGeometry
