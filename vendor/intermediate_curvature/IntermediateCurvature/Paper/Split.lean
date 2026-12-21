module

public import IntermediateCurvature.Metric.GHApprox
public import IntermediateCurvature.Metric.LengthSpaceRiemannian
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Definition 2.1 (`(k,ε)`-split balls) and Lemma 4.3 (continuity of the distortion)

Paper: G. Antonelli, *Universal Volume Growth Bounds from Positive Intermediate Curvature*,
§2.2 (Definition 2.1) and §4 (Lemma 4.3). GH conventions: `Metric/GHApprox.lean`;
all balls closed, all comparisons pointed.

* `IsSplit k ε r x` (metric spaces): there are a pointed proper length space `(Z, z)` and a
  pointed `εr`-approximation `B̄_{ε⁻¹r}(x) → B̄_{ε⁻¹r}((0,z)) ⊂ ℝᵏ × Z` (`ℓ²` product,
  `WithLp 2`), in the strong sense `IsPointedApprox`.
  The residual space `Z` is taken in the universe of the ball's space (for a manifold `M` the
  paper's remark "every ball is `(0,ε)`-split" uses `Z = M`).
* `MetricOf M`: the metric space underlying a **connected** emetric space `M` (all extended
  distances are finite, `edist_ne_top_of_connectedSpace`), `dist = (edist · ·).toReal`. The
  statement carries `[EMetricSpace M]`; all metric notions on a (connected) manifold `M` are taken
  on `MetricOf M`, which has the same `edist`, the same topology, and the same balls
  (`preimage_closedBall_toMetricOf`, `preimage_ball_toMetricOf`).
* `IsSplitBall k ε r x` for `x : M`: `IsSplit` in `MetricOf M`.
* `isSplit_zero` / `isSplitBall_zero`: every ball is `(0,ε)`-split (Def 2.1, last sentence).
* `distortionFn b q s` = `D_{q,b}(s) = sup_{x,y ∈ B̄_s(q)} |d(x,y) - |b(x) - b(y)||` (eq. (13)).
* `lipschitzOnWith_distortionFn` (**Lemma 4.3**, in the stronger form "Lipschitz on `(0,1)` with
  constant `2(1 + Lip b)`") for `b` Lipschitz on `B_2(q)`, in any metric space with approximate
  segments (in particular in length spaces, and on complete connected Riemannian manifolds:
  `lipschitzOnWith_distortionFn_manifold`). The paper's proof uses
  `d_H(B̄_s(q), B̄_{s'}(q)) ≤ |s - s'|`, which is where the length structure enters.
-/

@[expose] public section

open Set Metric Manifold Bundle
open scoped ENNReal NNReal Manifold ContDiff

noncomputable section

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Generic

variable {X : Type u} [PseudoMetricSpace X]

/-- **Definition 2.1** (`(k,ε)`-split ball `B_r(x)`), metric form: there are a pointed proper
length space `(Z, z)` and a pointed `εr`-approximation
`B̄_{ε⁻¹r}(x) → B̄_{ε⁻¹r}((0,z)) ⊂ ℝᵏ × Z` (`ℓ²` product). The paper's standing ranges
`0 < ε < 1`, `0 ≤ k ≤ n` are carried by the statements that use this notion. -/
def IsSplit (k : ℕ) (ε r : ℝ) (x : X) : Prop :=
  ∃ (Z : Type u) (_ : MetricSpace Z), ProperSpace Z ∧ IsLengthSpace Z ∧
    ∃ (z : Z) (f : X → WithLp 2 ((𝔼 k) × Z)),
      IsPointedApprox f x (WithLp.toLp 2 (0, z)) (ε⁻¹ * r) (ε * r)

/-- **Every ball is `(0,ε)`-split** (Definition 2.1, last sentence), in a proper length metric
space: take `Z = X` and `w ↦ (0, w)`. -/
theorem isSplit_zero {X : Type u} [MetricSpace X] [ProperSpace X] (hX : IsLengthSpace X)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (x : X) : IsSplit 0 ε r x :=
  ⟨X, inferInstance, inferInstance, hX, x, fun w => WithLp.toLp 2 (0, w),
    isPointedApprox_toLp_subsingleton 0 x _ _ (by positivity)⟩

end Generic

section MetricOf

/-- The metric space underlying a connected emetric space: same `edist`, `dist = edist.toReal`. -/
def MetricOf (M : Type u) : Type u := M

variable {M : Type u}

/-- The identity `M → MetricOf M`. -/
def toMetricOf (x : M) : MetricOf M := x

/-- The identity `MetricOf M → M`. -/
def ofMetricOf (x : MetricOf M) : M := x

@[simp] theorem toMetricOf_ofMetricOf (x : MetricOf M) : toMetricOf (ofMetricOf x) = x := rfl

@[simp] theorem ofMetricOf_toMetricOf (x : M) : ofMetricOf (toMetricOf x) = x := rfl

@[simp] theorem toMetricOf_apply (x : M) : (toMetricOf x : M) = x := rfl

variable [EMetricSpace M] [ConnectedSpace M]

instance : MetricSpace (MetricOf M) :=
  EMetricSpace.toMetricSpace (α := M) edist_ne_top_of_connectedSpace

theorem edist_toMetricOf (x y : M) : edist (toMetricOf x) (toMetricOf y) = edist x y := rfl

theorem dist_toMetricOf (x y : M) : dist (toMetricOf x) (toMetricOf y) = (edist x y).toReal := rfl

theorem preimage_closedBall_toMetricOf (x : M) {r : ℝ} (hr : 0 ≤ r) :
    toMetricOf ⁻¹' closedBall (toMetricOf x) r = Metric.closedEBall x (ENNReal.ofReal r) := by
  ext y
  simp only [mem_preimage, mem_closedBall, dist_toMetricOf, Metric.mem_closedEBall]
  exact (ENNReal.le_ofReal_iff_toReal_le (edist_ne_top_of_connectedSpace y x) hr).symm

theorem preimage_ball_toMetricOf (x : M) (r : ℝ) :
    toMetricOf ⁻¹' ball (toMetricOf x) r = Metric.eball x (ENNReal.ofReal r) := by
  ext y
  simp only [mem_preimage, mem_ball, dist_toMetricOf, Metric.mem_eball]
  exact (ENNReal.lt_ofReal_iff_toReal_lt (edist_ne_top_of_connectedSpace y x)).symm

theorem mem_closedEBall_iff_toMetricOf {x y : M} {r : ℝ} (hr : 0 ≤ r) :
    y ∈ Metric.closedEBall x (ENNReal.ofReal r) ↔ toMetricOf y ∈ closedBall (toMetricOf x) r := by
  rw [← preimage_closedBall_toMetricOf x hr]; rfl

theorem mem_eball_iff_toMetricOf {x y : M} {r : ℝ} :
    y ∈ Metric.eball x (ENNReal.ofReal r) ↔ toMetricOf y ∈ ball (toMetricOf x) r := by
  rw [← preimage_ball_toMetricOf x r]; rfl

/-- **Definition 2.1** for a ball `B_r(x)` of a connected (Riemannian) manifold `M`. -/
def IsSplitBall (k : ℕ) (ε r : ℝ) (x : M) : Prop :=
  IsSplit k ε r (toMetricOf x)

end MetricOf

section Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [EMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- A connected Riemannian manifold, as a metric space, is a length space. -/
theorem isLengthSpace_metricOf [IsRiemannianManifold I M] [ConnectedSpace M] :
    IsLengthSpace (MetricOf M) := by
  have h : IsLengthSpace M := isLengthSpace_of_isRiemannianManifold I M
  exact h

variable (I M) in
/-- Hopf–Rinow: a connected complete Riemannian manifold (modelled on a locally compact space) is
a proper metric space. -/
theorem properSpace_metricOf [LocallyCompactSpace H] [IsRiemannianManifold I M]
    [ConnectedSpace M] [CompleteSpace M] : ProperSpace (MetricOf M) := by
  refine ⟨fun x r => ?_⟩
  rcases lt_or_ge r 0 with hr | hr
  · rw [closedBall_eq_empty.2 hr]; exact isCompact_empty
  · have h := isCompact_closedEBall_of_isRiemannianManifold I (M := M) (ofMetricOf x)
      (r := ENNReal.ofReal r) ENNReal.ofReal_ne_top
    rw [← preimage_closedBall_toMetricOf (ofMetricOf x) hr] at h
    exact h

/-- **Every ball of a connected complete Riemannian manifold is `(0,ε)`-split** (Definition 2.1,
last sentence; `Z = M`). -/
theorem isSplitBall_zero [LocallyCompactSpace H] [IsRiemannianManifold I M]
    [ConnectedSpace M] [CompleteSpace M] {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (x : M) :
    IsSplitBall 0 ε r x :=
  haveI := properSpace_metricOf I M
  isSplit_zero (isLengthSpace_metricOf I M) hε hr _

end Riemannian

section Distortion

variable {X : Type*} [PseudoMetricSpace X] {V : Type*} [PseudoMetricSpace V]

/-- The distortion `D_{q,b}(s) = sup_{x,y ∈ B̄_s(q)} |d(x,y) - |b(x) - b(y)||` (paper eq. (13)). -/
def distortionFn (b : X → V) (q : X) (s : ℝ) : ℝ :=
  sSup ((fun p : X × X => |dist p.1 p.2 - dist (b p.1) (b p.2)|) ''
    (closedBall q s ×ˢ closedBall q s))

theorem abs_dist_sub_dist_le_add (x y x' y' : X) :
    |dist x y - dist x' y'| ≤ dist x x' + dist y y' := by
  rw [abs_le]
  constructor
  · linarith [dist_triangle4 x' x y y', dist_comm x x']
  · linarith [dist_triangle4 x x' y' y, dist_comm y y']

/-- The pointwise distortion is `(1 + Λ)`-Lipschitz in each variable. -/
theorem abs_distortion_sub_le {b : X → V} {S : Set X} {Λ : ℝ≥0} (hb : LipschitzOnWith Λ b S)
    {x y x' y' : X} (hx : x ∈ S) (hy : y ∈ S) (hx' : x' ∈ S) (hy' : y' ∈ S) :
    |dist x y - dist (b x) (b y)| ≤
      |dist x' y' - dist (b x') (b y')| + (1 + Λ) * (dist x x' + dist y y') := by
  have h1 : |dist x y - dist x' y'| ≤ dist x x' + dist y y' := abs_dist_sub_dist_le_add ..
  have h2 : |dist (b x) (b y) - dist (b x') (b y')| ≤ dist (b x) (b x') + dist (b y) (b y') :=
    abs_dist_sub_dist_le_add ..
  have h3 := hb.dist_le_mul x hx x' hx'
  have h4 := hb.dist_le_mul y hy y' hy'
  have := abs_sub_abs_le_abs_sub (dist x y - dist (b x) (b y)) (dist x' y' - dist (b x') (b y'))
  have h5 : |dist x y - dist (b x) (b y) - (dist x' y' - dist (b x') (b y'))| ≤
      |dist x y - dist x' y'| + |dist (b x) (b y) - dist (b x') (b y')| := by
    have := abs_sub (dist x y - dist x' y') (dist (b x) (b y) - dist (b x') (b y'))
    calc _ = |dist x y - dist x' y' - (dist (b x) (b y) - dist (b x') (b y'))| := by ring_nf
      _ ≤ _ := this
  nlinarith

theorem bddAbove_distortion {b : X → V} {q : X} {Λ : ℝ≥0} {s : ℝ}
    (hb : LipschitzOnWith Λ b (closedBall q s)) :
    BddAbove ((fun p : X × X => |dist p.1 p.2 - dist (b p.1) (b p.2)|) ''
      (closedBall q s ×ˢ closedBall q s)) := by
  refine ⟨(1 + Λ) * (2 * s), ?_⟩
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  have hxy : dist x y ≤ 2 * s := by
    linarith [dist_triangle_right x y q, mem_closedBall.1 hx, mem_closedBall.1 hy]
  have hbxy := hb.dist_le_mul x hx y hy
  simp only
  rw [abs_le]
  have hΛ : (0 : ℝ) ≤ Λ := Λ.2
  constructor <;> nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := b x) (y := b y)]

theorem le_distortionFn {b : X → V} {q : X} {Λ : ℝ≥0} {s : ℝ}
    (hb : LipschitzOnWith Λ b (closedBall q s)) {x y : X} (hx : x ∈ closedBall q s)
    (hy : y ∈ closedBall q s) : |dist x y - dist (b x) (b y)| ≤ distortionFn b q s :=
  le_csSup (bddAbove_distortion hb) ⟨(x, y), ⟨hx, hy⟩, rfl⟩

/-- Monotonicity and the one-sided Lipschitz bound behind Lemma 4.3. -/
theorem distortionFn_le_add (hX : HasApproxSegments X) {b : X → V} {q : X} {Λ : ℝ≥0}
    {s s' : ℝ} (hs : 0 ≤ s) (hss' : s ≤ s') (hb : LipschitzOnWith Λ b (closedBall q s')) :
    distortionFn b q s ≤ distortionFn b q s' ∧
      distortionFn b q s' ≤ distortionFn b q s + 2 * (1 + Λ) * (s' - s) := by
  have hsub : closedBall q s ⊆ closedBall q s' := closedBall_subset_closedBall hss'
  have hbs : LipschitzOnWith Λ b (closedBall q s) := hb.mono hsub
  have hne : ((fun p : X × X => |dist p.1 p.2 - dist (b p.1) (b p.2)|) ''
      (closedBall q s ×ˢ closedBall q s)).Nonempty :=
    ⟨_, ⟨(q, q), ⟨mem_closedBall_self hs, mem_closedBall_self hs⟩, rfl⟩⟩
  constructor
  · refine csSup_le hne ?_
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact le_distortionFn hb (hsub hx) (hsub hy)
  · have hΛ : (0 : ℝ) ≤ Λ := Λ.2
    -- pulling a point of `B̄_{s'}` into `B̄_s`
    have pull : ∀ η > 0, ∀ x ∈ closedBall q s', ∃ x' ∈ closedBall q s,
        dist x x' ≤ s' - s + η := by
      intro η hη x hx
      rw [mem_closedBall] at hx
      by_cases hxs : dist x q ≤ s
      · exact ⟨x, hxs, by rw [dist_self]; linarith⟩
      · push Not at hxs
        obtain ⟨x', h1, h2⟩ := hX q x s hs (by rw [dist_comm]; exact hxs.le) η hη
        refine ⟨x', by rw [mem_closedBall, dist_comm]; exact h1, ?_⟩
        have e1 : dist x x' = dist x' x := dist_comm _ _
        have e2 : dist q x = dist x q := dist_comm _ _
        linarith
    refine le_of_forall_pos_lt_add fun η hη => ?_
    have hη' : 0 < η / (4 * (1 + Λ)) := by positivity
    have key : distortionFn b q s' ≤
        distortionFn b q s + 2 * (1 + Λ) * (s' - s) + η / 2 := by
      refine csSup_le ⟨_, ⟨(q, q), ⟨mem_closedBall_self (hs.trans hss'),
        mem_closedBall_self (hs.trans hss')⟩, rfl⟩⟩ ?_
      rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      obtain ⟨x', hx', hxx'⟩ := pull _ hη' x hx
      obtain ⟨y', hy', hyy'⟩ := pull _ hη' y hy
      have h1 := abs_distortion_sub_le hb hx hy (hsub hx') (hsub hy')
      have h2 := le_distortionFn hbs hx' hy'
      simp only
      have h3 : (1 + Λ) * (dist x x' + dist y y') ≤
          (1 + Λ) * (2 * (s' - s) + 2 * (η / (4 * (1 + Λ)))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h4 : (1 + (Λ : ℝ)) * (2 * (η / (4 * (1 + Λ)))) = η / 2 := by
        field_simp; ring
      nlinarith
    linarith

/-- **Lemma 4.3** (distortion continuity): if `b` is `Λ`-Lipschitz on `B_2(q)`, then
`s ↦ D_{q,b}(s)` is `2(1+Λ)`-Lipschitz on `(0,1)`, in any metric space with approximate segments
(e.g. a length space). -/
theorem lipschitzOnWith_distortionFn (hX : HasApproxSegments X) {b : X → V} {q : X} {Λ : ℝ≥0}
    (hb : LipschitzOnWith Λ b (ball q 2)) :
    LipschitzOnWith (2 * (1 + Λ)) (distortionFn b q) (Ioo 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun s hs s' hs' => ?_
  have hsub : ∀ t ∈ Ioo (0 : ℝ) 1, closedBall q t ⊆ ball q 2 := fun t ht =>
    closedBall_subset_ball (by linarith [ht.2])
  rw [Real.dist_eq, Real.dist_eq]
  push_cast
  rcases le_total s s' with h | h
  · obtain ⟨h1, h2⟩ := distortionFn_le_add hX hs.1.le h (hb.mono (hsub s' hs'))
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · obtain ⟨h1, h2⟩ := distortionFn_le_add hX hs'.1.le h (hb.mono (hsub s hs))
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

/-- **Lemma 4.3** as stated in the paper: `D_{q,b}` is locally Lipschitz on `(0,1)`. -/
theorem locallyLipschitzOn_distortionFn (hX : HasApproxSegments X) {b : X → V} {q : X}
    {Λ : ℝ≥0} (hb : LipschitzOnWith Λ b (ball q 2)) :
    LocallyLipschitzOn (Ioo 0 1) (distortionFn b q) := fun _ _ =>
  ⟨_, _, self_mem_nhdsWithin, lipschitzOnWith_distortionFn hX hb⟩

end Distortion

section DistortionManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [EMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- **Lemma 4.3** on a connected Riemannian manifold (`d` the Riemannian distance): for
`b : M → ℝᵏ` that is `Λ`-Lipschitz on `B_2(q)`, `s ↦ D_{q,b}(s)` is `2(1+Λ)`-Lipschitz, hence
locally Lipschitz, on `(0,1)`. -/
theorem lipschitzOnWith_distortionFn_manifold [IsRiemannianManifold I M] [ConnectedSpace M]
    {k : ℕ} {b : MetricOf M → 𝔼 k} {q : MetricOf M} {Λ : ℝ≥0}
    (hb : LipschitzOnWith Λ b (ball q 2)) :
    LipschitzOnWith (2 * (1 + Λ)) (distortionFn b q) (Ioo 0 1) ∧
      LocallyLipschitzOn (Ioo 0 1) (distortionFn b q) :=
  ⟨lipschitzOnWith_distortionFn (isLengthSpace_metricOf I M).hasApproxSegments hb,
    locallyLipschitzOn_distortionFn (isLengthSpace_metricOf I M).hasApproxSegments hb⟩

end DistortionManifold

end IntermediateCurvature
