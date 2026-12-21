module

public import IntermediateCurvature.Metric.RescaleGH
public import RicciGeometry.GromovHausdorff.Convergence

/-!
# The rescaled space `(X, r⁻¹ d)` (lecture notes, Theorem 18.6, p. 121)

Theorem 18.6 (p. 121) speaks of "any limit point of `(X, r_i⁻¹ d, x)` with `r_i ↓ 0`". This file
provides the rescaled pointed space and the elementary facts about rescaling used in the proof.

* `Rescaled r X` — **the space `(X, r⁻¹ d)`** for `r > 0`: the type synonym `ScaledMetric` of the
  pinned source (`IntermediateCurvature.ScaledMetric`, distance `c · d`, the topology of `X`) with
  factor `c = invScale r`, where `invScale r = r⁻¹` for `r > 0` (`invScale_of_pos`) and the junk
  value `1` for `r ≤ 0` (never used: every rescaling in the notes has `r > 0`). With this factor
  the instance `Fact (0 < c)` required by the source is global, so `Rescaled r X` is a proper
  metric space whenever `X` is, for every `r`.
* `dist_toRescaled` — `d_{(X, r⁻¹ d)}(a, b) = r⁻¹ d(a, b)` for `r > 0` (the defining identity).
* `PointedGHCloseConverges.of_scale` — rescaling sources and target of a weakly convergent
  sequence by the same factor; instances `PointedGHCloseConverges.rescale` and
  `PointedGHCloseConverges.rescale_rescaled` (`(X, (R r_j)⁻¹ d) → (Y, R⁻¹ d)`).
* `PointedGHCloseConverges.of_approx` — composition of a weakly convergent sequence with a
  sequence of approximations whose radii tend to `∞` and errors to `0` (diagonal argument).
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped Topology

universe u v w

namespace RicciGeometry

open IntermediateCurvature

/-- The scale factor of `(X, r⁻¹ d)`: `r⁻¹` for `r > 0`, and the junk value `1` for `r ≤ 0`. -/
def invScale (r : ℝ) : ℝ := if 0 < r then r⁻¹ else 1

theorem invScale_pos (r : ℝ) : 0 < invScale r := by
  unfold invScale
  split_ifs with h
  · exact inv_pos.2 h
  · exact one_pos

theorem invScale_of_pos {r : ℝ} (hr : 0 < r) : invScale r = r⁻¹ := by
  simp [invScale, hr]

instance instFactInvScalePos (r : ℝ) : Fact (0 < invScale r) := ⟨invScale_pos r⟩

/-- **The rescaled space `(X, r⁻¹ d)`** (Theorem 18.6, p. 121), for `r > 0`: the type synonym of
`X` with distance `r⁻¹ d` (`dist_toRescaled`) and the topology of `X`. -/
abbrev Rescaled (r : ℝ) (X : Type u) : Type u := ScaledMetric (invScale r) X

/-- The identity `X → (X, r⁻¹ d)`. -/
def toRescaled (r : ℝ) {X : Type u} (x : X) : Rescaled r X := ScaledMetric.toScaled _ x

/-- The identity `(X, r⁻¹ d) → X`. -/
def ofRescaled {r : ℝ} {X : Type u} (x : Rescaled r X) : X := ScaledMetric.ofScaled x

@[simp] theorem toRescaled_ofRescaled {r : ℝ} {X : Type u} (x : Rescaled r X) :
    toRescaled r (ofRescaled x) = x := rfl

@[simp] theorem ofRescaled_toRescaled {r : ℝ} {X : Type u} (x : X) :
    ofRescaled (toRescaled r x) = x := rfl

section Basic

variable {X : Type u} [MetricSpace X] {r : ℝ}

/-- **The distance of `(X, r⁻¹ d)`**: `r⁻¹ d(a, b)` for `r > 0`. -/
theorem dist_toRescaled (hr : 0 < r) (a b : X) :
    dist (toRescaled r a) (toRescaled r b) = r⁻¹ * dist a b := by
  rw [toRescaled, toRescaled, ScaledMetric.dist_toScaled, invScale_of_pos hr]

theorem dist_rescaled (hr : 0 < r) (a b : Rescaled r X) :
    dist a b = r⁻¹ * dist (ofRescaled a) (ofRescaled b) :=
  dist_toRescaled hr (ofRescaled a) (ofRescaled b)

omit [MetricSpace X] in
theorem toRescaled_surjective : Function.Surjective (toRescaled (X := X) r) :=
  fun x ↦ ⟨ofRescaled x, rfl⟩

omit [MetricSpace X] in
theorem ofRescaled_surjective : Function.Surjective (ofRescaled (X := X) (r := r)) :=
  fun x ↦ ⟨toRescaled r x, rfl⟩

example [ProperSpace X] : ProperSpace (Rescaled r X) := inferInstance

theorem isGeodesicSpace_rescaled (h : IsGeodesicSpace X) : IsGeodesicSpace (Rescaled r X) :=
  ScaledMetric.isGeodesicSpace_scaled h

end Basic

/-! ### Rescaling weakly convergent sequences -/

section Scale

variable {A A' : ℕ → Type u} [∀ i, PseudoMetricSpace (A i)] [∀ i, PseudoMetricSpace (A' i)]
  {B B' : Type v} [PseudoMetricSpace B] [PseudoMetricSpace B']

/-- **Rescaling a weakly convergent sequence.** If the distances of the sources (along
surjections `u i : A' i → A i`) and of the target (along a surjection `v : B → B'`) are multiplied
by the same `c > 0`, weak convergence is preserved (radii and errors multiplied by `c`). -/
theorem PointedGHCloseConverges.of_scale {a : ∀ i, A i} {b : B}
    (h : PointedGHCloseConverges a b) {c : ℝ} (hc : 0 < c) (u : ∀ i, A' i → A i)
    (hus : ∀ i, Function.Surjective (u i)) (hu : ∀ i x y, dist x y = c * dist (u i x) (u i y))
    (v : B → B') (hvs : Function.Surjective v) (hv : ∀ x y, dist (v x) (v y) = c * dist x y)
    (a' : ∀ i, A' i) (ha' : ∀ i, u i (a' i) = a i) :
    PointedGHCloseConverges a' (v b) := by
  obtain ⟨T, ε, f, hT, hε, hev⟩ := h
  refine ⟨fun i ↦ c * T i, fun i ↦ c * ε i, fun i x ↦ v (f i (u i x)),
    hT.const_mul_atTop hc, by simpa using hε.const_mul c, ?_⟩
  filter_upwards [hev] with i hi
  obtain ⟨h1, h2, h3⟩ := hi
  have hmem : ∀ x : A' i, x ∈ closedBall (a' i) (c * T i) → u i x ∈ closedBall (a i) (T i) := by
    intro x hx
    rw [mem_closedBall, hu, ha'] at hx
    exact mem_closedBall.2 (le_of_mul_le_mul_left hx hc)
  refine ⟨?_, ?_, ?_⟩
  · rw [hv, ha']
    exact mul_le_mul_of_nonneg_left h1 hc.le
  · intro x hx y hy
    rw [hv, hu i x y, ← mul_sub, abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (h2 _ (hmem x hx) _ (hmem y hy)) hc.le
  · intro w hw
    obtain ⟨w₀, rfl⟩ := hvs w
    rw [mem_closedBall, hv, ← mul_sub] at hw
    obtain ⟨x, hx, hxw⟩ := h3 w₀ (mem_closedBall.2 (le_of_mul_le_mul_left hw hc))
    obtain ⟨x', rfl⟩ := hus i x
    refine ⟨x', ?_, ?_⟩
    · rw [mem_closedBall, hu, ha']
      exact mul_le_mul_of_nonneg_left (mem_closedBall.1 hx) hc.le
    · rw [hv]
      exact mul_le_mul_of_nonneg_left hxw hc.le

end Scale

section ScaleInstances

variable {A : ℕ → Type u} [∀ i, MetricSpace (A i)] {B : Type v} [MetricSpace B]

/-- Weak convergence `(A i, a i) → (B, b)` gives `(A i, s⁻¹ d, a i) → (B, s⁻¹ d, b)`. -/
theorem PointedGHCloseConverges.rescale {a : ∀ i, A i} {b : B} (h : PointedGHCloseConverges a b)
    {s : ℝ} (hs : 0 < s) :
    PointedGHCloseConverges (X := fun i ↦ Rescaled s (A i)) (fun i ↦ toRescaled s (a i))
      (toRescaled s b) :=
  h.of_scale (inv_pos.2 hs) (fun _ ↦ ofRescaled) (fun _ ↦ ofRescaled_surjective)
    (fun _ x y ↦ dist_rescaled hs x y) (toRescaled s) toRescaled_surjective
    (fun x y ↦ dist_toRescaled hs x y) _ (fun _ ↦ rfl)

/-- Weak convergence `(X, r_j⁻¹ d, x) → (Y, y)` gives `(X, (R r_j)⁻¹ d, x) → (Y, R⁻¹ d, y)`. -/
theorem PointedGHCloseConverges.rescale_rescaled {X : Type u} [MetricSpace X] {Y : Type v}
    [MetricSpace Y] {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) {x : X} {y : Y}
    (h : PointedGHCloseConverges (X := fun j ↦ Rescaled (r j) X) (fun j ↦ toRescaled (r j) x) y)
    {R : ℝ} (hR : 0 < R) :
    PointedGHCloseConverges (X := fun j ↦ Rescaled (R * r j) X)
      (fun j ↦ toRescaled (R * r j) x) (toRescaled R y) := by
  refine h.of_scale (inv_pos.2 hR) (fun j z ↦ toRescaled (r j) (ofRescaled z))
    (fun _ ↦ fun z ↦ ⟨toRescaled _ (ofRescaled z), rfl⟩) (fun j z z' ↦ ?_) (toRescaled R)
    toRescaled_surjective (fun z z' ↦ dist_toRescaled hR z z') _ (fun _ ↦ rfl)
  rw [dist_rescaled (mul_pos hR (hr j)), dist_toRescaled (hr j), mul_inv, mul_assoc]

end ScaleInstances

/-! ### Composition with approximations -/

section Compose

variable {A : ℕ → Type u} [∀ i, PseudoMetricSpace (A i)] {B : ℕ → Type v}
  [∀ i, PseudoMetricSpace (B i)] {C : Type w} [PseudoMetricSpace C]

/-- The clause of weak convergence at one index: `d(f a, b) ≤ η`, distortion `≤ η` on
`B̄_T(a)`, and every point of `B̄_{T−η}(b)` within `η` of `f(B̄_T(a))`. -/
def IsCloseApprox {P : Type u} {Q : Type v} [PseudoMetricSpace P] [PseudoMetricSpace Q]
    (f : P → Q) (a : P) (b : Q) (T η : ℝ) : Prop :=
  dist (f a) b ≤ η ∧ DistortionLE f (closedBall a T) η ∧
    ∀ w ∈ closedBall b (T - η), ∃ a' ∈ closedBall a T, dist (f a') w ≤ η

/-- **Composition (diagonal argument).** If `(B j, b j) → (C, c)` weakly and, for every `j`,
`f j : A j → B j` is an approximation at radius `T' j → ∞` with error `η j → 0`, then
`(A j, a j) → (C, c)` weakly. -/
theorem PointedGHCloseConverges.of_approx {a : ∀ j, A j} {b : ∀ j, B j} {c : C}
    (h : PointedGHCloseConverges b c) (f : ∀ j, A j → B j) (T' η : ℕ → ℝ)
    (hT' : Tendsto T' atTop atTop) (hη : Tendsto η atTop (𝓝 0))
    (hf : ∀ᶠ j in atTop, IsCloseApprox (f j) (a j) (b j) (T' j) (η j)) :
    PointedGHCloseConverges a c := by
  obtain ⟨T, ε, g, hT, hε, hev⟩ := h
  set S : ℕ → ℝ := fun j ↦ min (T j) (T' j) - 3 * ε j - 3 * η j with hS
  have hmin : Tendsto (fun j ↦ min (T j) (T' j)) atTop atTop :=
    tendsto_atTop.2 fun x ↦ ((hT.eventually_ge_atTop x).and (hT'.eventually_ge_atTop x)).mono
      fun _ h ↦ le_min h.1 h.2
  have hSt : Tendsto S atTop atTop := by
    have h3 : Tendsto (fun j ↦ -(3 * ε j) - 3 * η j) atTop (𝓝 (-(3 * 0) - 3 * 0)) :=
      ((hε.const_mul 3).neg).sub (hη.const_mul 3)
    refine (hmin.atTop_add h3).congr fun j ↦ ?_
    simp only [hS]
    ring
  refine ⟨S, fun j ↦ 3 * ε j + 3 * η j, fun j z ↦ g j (f j z), hSt,
    by simpa using (hε.const_mul 3).add (hη.const_mul 3), ?_⟩
  filter_upwards [hev, hf, hSt.eventually_ge_atTop 0] with j hj hfj hS0
  obtain ⟨g1, g2, g3⟩ := hj
  obtain ⟨f1, f2, f3⟩ := hfj
  have hη0 : 0 ≤ η j := dist_nonneg.trans f1
  have hε0 : 0 ≤ ε j := dist_nonneg.trans g1
  have hSj : S j = min (T j) (T' j) - 3 * ε j - 3 * η j := rfl
  have hST : S j ≤ T j - 3 * ε j - 3 * η j := by
    rw [hSj]; linarith [min_le_left (T j) (T' j)]
  have hST' : S j ≤ T' j - 3 * ε j - 3 * η j := by
    rw [hSj]; linarith [min_le_right (T j) (T' j)]
  have hbT : b j ∈ closedBall (b j) (T j) := mem_closedBall_self (by linarith)
  have hfa : f j (a j) ∈ closedBall (b j) (T j) := mem_closedBall.2 (by linarith)
  have haT' : a j ∈ closedBall (a j) (T' j) := mem_closedBall_self (by linarith)
  -- points of `B̄_S(a)` are sent into `B̄_T(b)`
  have hmap : ∀ z ∈ closedBall (a j) (S j), f j z ∈ closedBall (b j) (T j) := by
    intro z hz
    have hz' : z ∈ closedBall (a j) (T' j) := closedBall_subset_closedBall (by linarith) hz
    have k := f2 z hz' (a j) haT'
    rw [abs_le] at k
    rw [mem_closedBall] at hz ⊢
    linarith [dist_triangle (f j z) (f j (a j)) (b j)]
  refine ⟨?_, ?_, ?_⟩
  · have k := g2 _ hfa _ hbT
    rw [abs_le] at k
    linarith [dist_triangle (g j (f j (a j))) (g j (b j)) c]
  · intro z hz z' hz'
    have k1 := f2 z (closedBall_subset_closedBall (by linarith) hz) z'
      (closedBall_subset_closedBall (by linarith) hz')
    have k2 := g2 _ (hmap z hz) _ (hmap z' hz')
    rw [abs_le] at k1 k2 ⊢
    constructor <;> linarith
  · intro w hw
    rw [mem_closedBall] at hw
    obtain ⟨b', hb', hgb'⟩ := g3 w (mem_closedBall.2 (by linarith))
    have kb := g2 _ hb' _ hbT
    rw [abs_le] at kb
    have hbb : dist b' (b j) ≤ S j - 3 * η j := by
      linarith [dist_triangle4 (g j b') w c (g j (b j)), dist_comm c (g j (b j))]
    obtain ⟨a', ha', hfa'⟩ := f3 b' (mem_closedBall.2 (by linarith))
    have ka := f2 a' ha' (a j) haT'
    rw [abs_le] at ka
    have haa : dist a' (a j) ≤ S j := by
      linarith [dist_triangle4 (f j a') b' (b j) (f j (a j)), dist_comm (b j) (f j (a j))]
    have hfa'T : f j a' ∈ closedBall (b j) (T j) :=
      mem_closedBall.2 (by linarith [dist_triangle (f j a') b' (b j)])
    refine ⟨a', mem_closedBall.2 haa, ?_⟩
    have kg := g2 _ hfa'T _ hb'
    rw [abs_le] at kg
    linarith [dist_triangle (g j (f j a')) (g j b') w]

end Compose

end RicciGeometry
