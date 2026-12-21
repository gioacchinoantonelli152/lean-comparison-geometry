module

public import RicciGeometry.GromovHausdorff.PointedBridge
public import RicciGeometry.GromovHausdorff.Convergence

/-!
# Pointed Gromov–Hausdorff bookkeeping for open balls

Supporting lemmas for the conclusions `d_GH((B_1(p), p), (B_1(z*), z*)) ≤ ε` of Theorems 18.1 and
18.7 (reading: `RicciGeometry.pghEDist` of the open balls `EBall p 1`, `EBall z* 1` with their
centers). No notes statement; these are supporting infrastructure.

* `pghEDist_triangle` — the triangle inequality for `pghEDist` (gluing two couplings along the
  middle space, `glueCoupling`).
* `pghEDist_comm` — symmetry.
* `ghClose_of_weak` — a weak map (distortion `≤ ε` on `B̄_T(a)`, base point within `ε`, every point
  of `B̄_{T−ε}(b)` within `ε` of the image of `B̄_T(a)`) is `GHClose` at every radius `R ≤ T − ε`
  with error `7ε + η`, when the source has approximate segments.
* `tendsto_pghEDist_eball_of_pointedGHConverges` — **Definition 9.6 convergence implies
  convergence of the pointed GH distance of open balls of every radius**, for spaces with
  approximate segments (e.g. length spaces, Riemannian manifolds read on a component).
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped ENNReal Topology

universe u v w

namespace RicciGeometry

open ReifenbergCheegerColding IntermediateCurvature

/-! ### Gluing two couplings along the middle space -/

namespace GHCouplingGlue

variable {X : Type u} {Y : Type v} {Z : Type w} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
  (c₁ : GHCoupling X Y) (c₂ : GHCoupling Y Z)

/-- Cross distance of `x` and `y` in the coupling `c₁`. -/
def d₁ (x : X) (y : Y) : ℝ := letI := c₁.metric; dist (Sum.inl x : X ⊕ Y) (Sum.inr y)

/-- Cross distance of `y` and `z` in the coupling `c₂`. -/
def d₂ (y : Y) (z : Z) : ℝ := letI := c₂.metric; dist (Sum.inl y : Y ⊕ Z) (Sum.inr z)

theorem d₁_nonneg (x : X) (y : Y) : 0 ≤ d₁ c₁ x y := by
  let _ := c₁.metric; exact dist_nonneg

theorem d₂_nonneg (y : Y) (z : Z) : 0 ≤ d₂ c₂ y z := by
  let _ := c₂.metric; exact dist_nonneg

theorem d₁_le_left (x x' : X) (y : Y) : d₁ c₁ x y ≤ dist x x' + d₁ c₁ x' y := by
  let _ := c₁.metric
  have h := c₁.isometry_inl.dist_eq x x'
  simp only [d₁]
  rw [← h]; exact dist_triangle _ _ _

theorem d₁_le_right (x : X) (y y' : Y) : d₁ c₁ x y ≤ d₁ c₁ x y' + dist y' y := by
  let _ := c₁.metric
  have h := c₁.isometry_inr.dist_eq y' y
  simp only [d₁]
  rw [← h]; exact dist_triangle _ _ _

theorem dist_le_d₁_left (x x' : X) (y : Y) : dist x x' ≤ d₁ c₁ x y + d₁ c₁ x' y := by
  let _ := c₁.metric
  have h := c₁.isometry_inl.dist_eq x x'
  simp only [d₁]
  rw [← h, dist_comm (Sum.inl x' : X ⊕ Y)]; exact dist_triangle _ _ _

theorem dist_le_d₁_right (x : X) (y y' : Y) : dist y y' ≤ d₁ c₁ x y + d₁ c₁ x y' := by
  let _ := c₁.metric
  have h := c₁.isometry_inr.dist_eq y y'
  simp only [d₁]
  rw [← h, dist_comm (Sum.inl x : X ⊕ Y) (Sum.inr y)]; exact dist_triangle _ _ _

theorem d₂_le_left (y y' : Y) (z : Z) : d₂ c₂ y z ≤ dist y y' + d₂ c₂ y' z := by
  let _ := c₂.metric
  have h := c₂.isometry_inl.dist_eq y y'
  simp only [d₂]
  rw [← h]; exact dist_triangle _ _ _

theorem d₂_le_right (y : Y) (z z' : Z) : d₂ c₂ y z ≤ d₂ c₂ y z' + dist z' z := by
  let _ := c₂.metric
  have h := c₂.isometry_inr.dist_eq z' z
  simp only [d₂]
  rw [← h]; exact dist_triangle _ _ _

theorem dist_le_d₂_left (y y' : Y) (z : Z) : dist y y' ≤ d₂ c₂ y z + d₂ c₂ y' z := by
  let _ := c₂.metric
  have h := c₂.isometry_inl.dist_eq y y'
  simp only [d₂]
  rw [← h, dist_comm (Sum.inl y' : Y ⊕ Z)]; exact dist_triangle _ _ _

theorem dist_le_d₂_right (y : Y) (z z' : Z) : dist z z' ≤ d₂ c₂ y z + d₂ c₂ y z' := by
  let _ := c₂.metric
  have h := c₂.isometry_inr.dist_eq z z'
  simp only [d₂]
  rw [← h, dist_comm (Sum.inl y : Y ⊕ Z) (Sum.inr z)]; exact dist_triangle _ _ _

/-- The glued cross distance `D(x, z) = inf_y (d₁(x, y) + d₂(y, z))`. -/
def D (x : X) (z : Z) : ℝ := ⨅ y : Y, d₁ c₁ x y + d₂ c₂ y z

theorem bddBelow_D (x : X) (z : Z) : BddBelow (range fun y : Y ↦ d₁ c₁ x y + d₂ c₂ y z) :=
  ⟨0, forall_mem_range.2 fun y ↦ add_nonneg (d₁_nonneg c₁ x y) (d₂_nonneg c₂ y z)⟩

theorem D_le (x : X) (y : Y) (z : Z) : D c₁ c₂ x z ≤ d₁ c₁ x y + d₂ c₂ y z :=
  ciInf_le (bddBelow_D c₁ c₂ x z) y

variable [Nonempty Y]

theorem le_D {x : X} {z : Z} {a : ℝ} (h : ∀ y, a ≤ d₁ c₁ x y + d₂ c₂ y z) : a ≤ D c₁ c₂ x z :=
  le_ciInf h

theorem D_nonneg (x : X) (z : Z) : 0 ≤ D c₁ c₂ x z :=
  le_D c₁ c₂ fun y ↦ add_nonneg (d₁_nonneg c₁ x y) (d₂_nonneg c₂ y z)

theorem D_le_left (x x' : X) (z : Z) : D c₁ c₂ x z ≤ dist x x' + D c₁ c₂ x' z := by
  have : D c₁ c₂ x z - dist x x' ≤ D c₁ c₂ x' z := le_D c₁ c₂ fun y ↦ by
    linarith [D_le c₁ c₂ x y z, d₁_le_left c₁ x x' y]
  linarith

theorem D_le_right (x : X) (z z' : Z) : D c₁ c₂ x z ≤ D c₁ c₂ x z' + dist z' z := by
  have : D c₁ c₂ x z - dist z' z ≤ D c₁ c₂ x z' := le_D c₁ c₂ fun y ↦ by
    linarith [D_le c₁ c₂ x y z, d₂_le_right c₂ y z z']
  linarith

theorem dist_le_D_left (x x' : X) (z : Z) : dist x x' ≤ D c₁ c₂ x z + D c₁ c₂ x' z := by
  have : dist x x' - D c₁ c₂ x z ≤ D c₁ c₂ x' z := le_D c₁ c₂ fun y' ↦ by
    have : dist x x' - (d₁ c₁ x' y' + d₂ c₂ y' z) ≤ D c₁ c₂ x z := le_D c₁ c₂ fun y ↦ by
      linarith [dist_le_d₁_left c₁ x x' y, d₁_le_right c₁ x' y y', dist_le_d₂_left c₂ y y' z,
        dist_comm y y']
    linarith
  linarith

theorem dist_le_D_right (x : X) (z z' : Z) : dist z z' ≤ D c₁ c₂ x z + D c₁ c₂ x z' := by
  have : dist z z' - D c₁ c₂ x z ≤ D c₁ c₂ x z' := le_D c₁ c₂ fun y' ↦ by
    have : dist z z' - (d₁ c₁ x y' + d₂ c₂ y' z') ≤ D c₁ c₂ x z := le_D c₁ c₂ fun y ↦ by
      linarith [dist_le_d₂_right c₂ y z z', d₂_le_left c₂ y y' z', dist_le_d₁_right c₁ x y y']
    linarith
  linarith

/-- The glued distance on `X ⊕ Z`. -/
def gd : X ⊕ Z → X ⊕ Z → ℝ
  | Sum.inl x, Sum.inl x' => dist x x'
  | Sum.inr z, Sum.inr z' => dist z z'
  | Sum.inl x, Sum.inr z => D c₁ c₂ x z
  | Sum.inr z, Sum.inl x => D c₁ c₂ x z

/-- The glued pseudometric on `X ⊕ Z`. -/
@[instance_reducible] def metric : PseudoMetricSpace (X ⊕ Z) where
  dist := gd c₁ c₂
  dist_self := by rintro (x | z) <;> simp [gd]
  dist_comm := by rintro (x | z) (x' | z') <;> simp [gd, dist_comm]
  dist_triangle := by
    rintro (x | z) (x' | z') (x'' | z'') <;> simp only [gd]
    · exact dist_triangle _ _ _
    · exact D_le_left c₁ c₂ x x' z''
    · exact dist_le_D_left c₁ c₂ x x'' z'
    · exact D_le_right c₁ c₂ x z'' z'
    · linarith [D_le_left c₁ c₂ x'' x' z, dist_comm x' x'']
    · exact dist_le_D_right c₁ c₂ x' z z''
    · linarith [D_le_right c₁ c₂ x'' z z', dist_comm z z']
    · exact dist_triangle _ _ _

end GHCouplingGlue

/-- Gluing a coupling of `X, Y` and a coupling of `Y, Z` along `Y`. -/
def glueCoupling {X : Type u} {Y : Type v} {Z : Type w} [MetricSpace X] [MetricSpace Y]
    [MetricSpace Z] [Nonempty Y] (c₁ : GHCoupling X Y) (c₂ : GHCoupling Y Z) : GHCoupling X Z where
  metric := GHCouplingGlue.metric c₁ c₂
  isometry_inl := by
    let _ := GHCouplingGlue.metric c₁ c₂
    exact Isometry.of_dist_eq fun _ _ ↦ rfl
  isometry_inr := by
    let _ := GHCouplingGlue.metric c₁ c₂
    exact Isometry.of_dist_eq fun _ _ ↦ rfl

section Triangle

variable {X : Type u} {Y : Type v} {Z : Type w} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

theorem coupling_edist_inl_inr {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (c : GHCoupling X Y) (x : X) (y : Y) :
    (letI := c.metric; edist (Sum.inl x : X ⊕ Y) (Sum.inr y)) =
      ENNReal.ofReal (letI := c.metric; dist (Sum.inl x : X ⊕ Y) (Sum.inr y)) := by
  let _ := c.metric; exact edist_dist _ _

theorem coupling_edist_inr_inl {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (c : GHCoupling X Y) (x : X) (y : Y) :
    (letI := c.metric; edist (Sum.inr y : X ⊕ Y) (Sum.inl x)) =
      ENNReal.ofReal (letI := c.metric; dist (Sum.inl x : X ⊕ Y) (Sum.inr y)) := by
  let _ := c.metric; rw [edist_comm]; exact edist_dist _ _

/-- Hausdorff bound for the glued coupling. -/
theorem hausdorffEDist_glueCoupling_le [Nonempty Y] (c₁ : GHCoupling X Y)
    (c₂ : GHCoupling Y Z) :
    (glueCoupling c₁ c₂).hausdorffEDist ≤ c₁.hausdorffEDist + c₂.hausdorffEDist := by
  refine ENNReal.le_of_forall_pos_le_add fun η hη hfin ↦ ?_
  have hη2 : (0 : ℝ≥0∞) < (η / 2 : ℝ≥0∞) := ENNReal.half_pos (ENNReal.coe_pos.2 hη).ne'
  obtain ⟨h1, h2⟩ := ENNReal.add_lt_top.1 hfin
  have l1 : c₁.hausdorffEDist < c₁.hausdorffEDist + (η / 2 : ℝ≥0∞) :=
    ENNReal.lt_add_right h1.ne hη2.ne'
  have l2 : c₂.hausdorffEDist < c₂.hausdorffEDist + (η / 2 : ℝ≥0∞) :=
    ENNReal.lt_add_right h2.ne hη2.ne'
  have hsum : c₁.hausdorffEDist + (η / 2 : ℝ≥0∞) + (c₂.hausdorffEDist + (η / 2 : ℝ≥0∞)) =
      c₁.hausdorffEDist + c₂.hausdorffEDist + (η : ℝ≥0∞) := by
    rw [add_add_add_comm, ENNReal.add_halves]
  -- edist in the glued coupling of `inl x`, `inr z` is bounded by the two cross edists
  have cross : ∀ (x : X) (y : Y) (z : Z),
      (letI := (glueCoupling c₁ c₂).metric; edist (Sum.inl x : X ⊕ Z) (Sum.inr z)) ≤
        (letI := c₁.metric; edist (Sum.inl x : X ⊕ Y) (Sum.inr y)) +
        (letI := c₂.metric; edist (Sum.inl y : Y ⊕ Z) (Sum.inr z)) := by
    intro x y z
    rw [coupling_edist_inl_inr, coupling_edist_inl_inr, coupling_edist_inl_inr]
    exact (ENNReal.ofReal_le_ofReal (GHCouplingGlue.D_le c₁ c₂ x y z)).trans
      (ENNReal.ofReal_add (GHCouplingGlue.d₁_nonneg c₁ x y) (GHCouplingGlue.d₂_nonneg c₂ y z)).le
  rw [← hsum]
  let _ := (glueCoupling c₁ c₂).metric
  apply Metric.hausdorffEDist_le_of_mem_edist
  · rintro _ ⟨x, rfl⟩
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := (letI := c₁.metric;
      Metric.exists_edist_lt_of_hausdorffEDist_lt (mem_range_self (f := (Sum.inl : X → X ⊕ Y)) x)
        l1)
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := (letI := c₂.metric;
      Metric.exists_edist_lt_of_hausdorffEDist_lt (mem_range_self (f := (Sum.inl : Y → Y ⊕ Z)) y)
        l2)
    exact ⟨Sum.inr z, mem_range_self _, (cross x y z).trans (add_le_add hy.le hz.le)⟩
  · rintro _ ⟨z, rfl⟩
    have l2' : (letI := c₂.metric; Metric.hausdorffEDist (range (Sum.inr : Z → Y ⊕ Z))
        (range Sum.inl)) < c₂.hausdorffEDist + (η / 2 : ℝ≥0∞) := by
      let _ := c₂.metric; rw [Metric.hausdorffEDist_comm]; exact l2
    have l1' : (letI := c₁.metric; Metric.hausdorffEDist (range (Sum.inr : Y → X ⊕ Y))
        (range Sum.inl)) < c₁.hausdorffEDist + (η / 2 : ℝ≥0∞) := by
      let _ := c₁.metric; rw [Metric.hausdorffEDist_comm]; exact l1
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := (letI := c₂.metric;
      Metric.exists_edist_lt_of_hausdorffEDist_lt (mem_range_self (f := (Sum.inr : Z → Y ⊕ Z)) z)
        l2')
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := (letI := c₁.metric;
      Metric.exists_edist_lt_of_hausdorffEDist_lt (mem_range_self (f := (Sum.inr : Y → X ⊕ Y)) y)
        l1')
    refine ⟨Sum.inl x, mem_range_self _, ?_⟩
    rw [edist_comm]
    refine (cross x y z).trans (add_le_add ?_ ?_)
    · let _ := c₁.metric; rw [edist_comm]; exact hx.le
    · let _ := c₂.metric; rw [edist_comm]; exact hy.le

/-- **Triangle inequality** for the pointed GH distance. -/
theorem pghEDist_triangle (x : X) (y : Y) (z : Z) :
    pghEDist X Z x z ≤ pghEDist X Y x y + pghEDist Y Z y z := by
  have : Nonempty Y := ⟨y⟩
  simp only [pghEDist]
  rw [ENNReal.iInf_add]
  refine le_iInf fun c₁ ↦ ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun c₂ ↦ ?_
  refine (iInf_le _ (glueCoupling c₁ c₂)).trans ?_
  refine max_le ?_ ?_
  · exact (hausdorffEDist_glueCoupling_le c₁ c₂).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _))
  · refine le_trans ?_ (add_le_add (le_max_right _ _) (le_max_right _ _))
    show (letI := (glueCoupling c₁ c₂).metric; edist (Sum.inl x : X ⊕ Z) (Sum.inr z)) ≤ _
    rw [coupling_edist_inl_inr, coupling_edist_inl_inr, coupling_edist_inl_inr]
    exact (ENNReal.ofReal_le_ofReal (GHCouplingGlue.D_le c₁ c₂ x y z)).trans
      (ENNReal.ofReal_add (GHCouplingGlue.d₁_nonneg c₁ x y) (GHCouplingGlue.d₂_nonneg c₂ y z)).le

end Triangle

/-- The swapped coupling. -/
def swapCoupling {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (c : GHCoupling X Y) : GHCoupling Y X where
  metric := letI := c.metric; PseudoMetricSpace.induced Sum.swap inferInstance
  isometry_inl := by
    let _ := c.metric
    let _ : PseudoMetricSpace (Y ⊕ X) := PseudoMetricSpace.induced Sum.swap inferInstance
    exact Isometry.of_dist_eq fun a b ↦ c.isometry_inr.dist_eq a b
  isometry_inr := by
    let _ := c.metric
    let _ : PseudoMetricSpace (Y ⊕ X) := PseudoMetricSpace.induced Sum.swap inferInstance
    exact Isometry.of_dist_eq fun a b ↦ c.isometry_inl.dist_eq a b

theorem pghEDist_comm_le {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] (x : X)
    (y : Y) : pghEDist Y X y x ≤ pghEDist X Y x y := by
  refine le_iInf fun c ↦ (iInf_le _ (swapCoupling c)).trans (max_le ?_ ?_)
  · refine le_trans (le_of_eq ?_) (le_max_left _ _)
    let _ := c.metric
    let _ : PseudoMetricSpace (Y ⊕ X) := PseudoMetricSpace.induced Sum.swap inferInstance
    have h : Isometry (Sum.swap : Y ⊕ X → X ⊕ Y) := PseudoMetricSpace.isometry_induced _
    show (letI : PseudoMetricSpace (Y ⊕ X) := PseudoMetricSpace.induced Sum.swap inferInstance;
      Metric.hausdorffEDist (range (Sum.inl : Y → Y ⊕ X))
      (range (Sum.inr : X → Y ⊕ X))) = Metric.hausdorffEDist (range (Sum.inl : X → X ⊕ Y))
      (range (Sum.inr : Y → X ⊕ Y))
    let _ : PseudoMetricSpace (Y ⊕ X) := PseudoMetricSpace.induced Sum.swap inferInstance
    rw [← Metric.hausdorffEDist_image h, ← range_comp, ← range_comp, Metric.hausdorffEDist_comm]
    rfl
  · refine le_trans (le_of_eq ?_) (le_max_right _ _)
    let _ := c.metric
    show (letI : PseudoMetricSpace (Y ⊕ X) := PseudoMetricSpace.induced Sum.swap inferInstance;
      edist (Sum.inl y : Y ⊕ X) (Sum.inr x)) = edist (Sum.inl x : X ⊕ Y) (Sum.inr y)
    rw [edist_comm]
    rfl

/-- **Symmetry** of the pointed GH distance. -/
theorem pghEDist_comm {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] (x : X) (y : Y) :
    pghEDist Y X y x = pghEDist X Y x y :=
  le_antisymm (pghEDist_comm_le x y) (pghEDist_comm_le y x)

/-! ### Definition 9.6 convergence and open balls -/

/-- A weak map is `GHClose` at every radius `R ≤ T − ε`, with error `7ε + η`, if the source has
approximate segments. -/
theorem ghClose_of_weak {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (hX : HasApproxSegments X) {f : X → Y} {a : X} {b : Y} {T ε R η : ℝ} (hε : 0 ≤ ε)
    (hη : 0 < η) (hR : 0 ≤ R) (hRT : R ≤ T - ε) (hb : dist (f a) b ≤ ε)
    (hdist : DistortionLE f (closedBall a T) ε)
    (hdense : ∀ w ∈ closedBall b (T - ε), ∃ p ∈ closedBall a T, dist (f p) w ≤ ε) :
    GHClose f a b R (7 * ε + η) := by
  have haT : a ∈ closedBall a T := mem_closedBall_self (by linarith)
  refine ⟨by linarith, fun p hp q hq ↦ ?_, fun w hw ↦ ?_⟩
  · have := hdist p (closedBall_subset_closedBall (by linarith) hp) q
      (closedBall_subset_closedBall (by linarith) hq)
    linarith
  · have hw' : w ∈ closedBall b (T - ε) := closedBall_subset_closedBall hRT hw
    obtain ⟨p, hp, hpw⟩ := hdense w hw'
    have h1 := hdist.dist_le haT hp
    -- `d(a, p) ≤ R + 3ε`
    have hap : dist a p ≤ R + 3 * ε := by
      have := dist_triangle4 (f a) b w (f p)
      rw [mem_closedBall, dist_comm] at hw
      rw [dist_comm w (f p)] at this
      linarith
    obtain ⟨q, hq1, hq2⟩ := exists_inward hX (b := a) (y := p) (s := R) (R := R + 3 * ε) hR hη
      hap (by linarith)
    have hqT : q ∈ closedBall a T := by rw [mem_closedBall, dist_comm]; linarith
    refine ⟨q, by rw [mem_closedBall, dist_comm]; exact hq1, ?_⟩
    have h2 := hdist.dist_map_le hqT hp
    linarith [dist_triangle (f q) (f p) w]

/-- **Definition 9.6 ⇒ pointed GH convergence of open balls.** If `(X i, x i) → (Y, y)` in the
sense of Definition 9.6 and all spaces have approximate segments, then for every `R > 0` the pointed
GH distance of the open balls `B_R(x i)` and `B_R(y)` with their centers tends to `0`. -/
theorem tendsto_pghEDist_eball_of_pointedGHConverges {X : ℕ → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, ProperSpace (X i)] {x : ∀ i, X i} {Y : Type v} [MetricSpace Y] [ProperSpace Y] {y : Y}
    (h : PointedGHConverges x y) (hX : ∀ i, HasApproxSegments (X i)) (hY : HasApproxSegments Y)
    {R : ℝ} (hR : 0 < R) :
    Tendsto (fun i ↦ pghEDist (EBall (x i) R) (EBall y R) (EBall.center (x i) hR)
      (EBall.center y hR)) atTop (𝓝 0) := by
  obtain ⟨T, ε, f, hT, hε, hf⟩ := h.pointedGHCloseConverges
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  -- target error `τ > 0` with `ofReal τ ≤ e`
  obtain ⟨τ, hτ, hτe⟩ : ∃ τ : ℝ, 0 < τ ∧ ENNReal.ofReal τ ≤ e := by
    rcases eq_or_ne e ⊤ with rfl | hne
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨e.toReal, ENNReal.toReal_pos he.ne' hne, by rw [ENNReal.ofReal_toReal hne]⟩
  -- choose `η` and require `ε i` small and `T i` large
  set η : ℝ := min (τ / 20) (R / 2) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hητ : η ≤ τ / 20 := min_le_left _ _
  have hηR : η ≤ R / 2 := min_le_right _ _
  have hε' : ∀ᶠ i in atTop, ε i < η / 7 := hε.eventually (gt_mem_nhds (by linarith))
  have hT' : ∀ᶠ i in atTop, R + η ≤ T i := hT.eventually (eventually_ge_atTop _)
  filter_upwards [hf, hε', hT'] with i hi hεi hTi
  obtain ⟨hb, hdist, hdense⟩ := hi
  have hε0 : 0 ≤ ε i := le_trans dist_nonneg hb
  have hgh := ghClose_of_weak (hX i) hε0 hη0 hR.le (by linarith) hb hdist hdense
  refine (pghEDist_eball_le_of_ghClose (hX i) hY hR (by linarith) (by linarith) hgh).trans ?_
  exact le_trans (ENNReal.ofReal_le_ofReal (by linarith)) hτe

end RicciGeometry
