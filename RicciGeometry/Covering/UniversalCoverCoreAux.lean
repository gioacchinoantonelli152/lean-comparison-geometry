module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Universal cover: auxiliary lemmas

* Algebra of homotopy classes of paths (`Path.Homotopic.Quotient`): cancellation in right-nested form
  and `symm` of a composite.
* A path homotopy by straight lines inside a chart-convex set: two paths with the same endpoints
  lying in a set `S ⊆ e.source` with `e '' S` convex are homotopic (`path_homotopic_of_chartConvex`).
* Chart balls: for `c` in a manifold, an open set `ucBall c ∋ c` which is a convex ball in the chart
  `chartAt c`, is path connected, and in which any two paths with the same endpoints are homotopic.
-/

@[expose] public section

noncomputable section

open Set Function Topology Filter
open scoped unitInterval

namespace RicciGeometry

section QuotientAlgebra

variable {X : Type*} [TopologicalSpace X] {x y z w : X}

/-- Cancellation `γ⁻¹ · (γ · z) = z` on classes of paths. -/
theorem pathQuotient_symm_trans_cancel (γ : Path.Homotopic.Quotient x y)
    (z : Path.Homotopic.Quotient y w) : (γ.symm).trans (γ.trans z) = z := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- Cancellation `γ · (γ⁻¹ · z) = z` on classes of paths. -/
theorem pathQuotient_trans_symm_cancel (γ : Path.Homotopic.Quotient x y)
    (z : Path.Homotopic.Quotient x w) : γ.trans ((γ.symm).trans z) = z := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

/-- The inverse of a composite of classes. -/
theorem pathQuotient_symm_trans (γ : Path.Homotopic.Quotient x y) (δ : Path.Homotopic.Quotient y z) :
    (γ.trans δ).symm = δ.symm.trans γ.symm := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  induction δ using Path.Homotopic.Quotient.ind with | mk δ =>
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.mk_trans, Path.trans_symm]

/-- Product in the fundamental group of two classes of loops (Mathlib's convention: the right factor
is traversed first). -/
theorem fundamentalGroup_fromPath_mul {x : X} (a b : Path.Homotopic.Quotient x x) :
    FundamentalGroup.fromPath a * FundamentalGroup.fromPath b = FundamentalGroup.fromPath (b.trans a) :=
  rfl

theorem fundamentalGroup_fromPath_refl {x : X} :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.refl x) = 1 := rfl

end QuotientAlgebra

section Chart

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]

/-- Straight-line homotopy in a chart: two paths with the same endpoints inside a set `S` contained in
the source of a chart `e` and with `e '' S` convex are homotopic (in `M`). -/
theorem path_homotopic_of_chartConvex (e : OpenPartialHomeomorph M E) {S : Set M}
    (hS : S ⊆ e.source) (hconv : Convex ℝ (e '' S)) {a b : M} (γ γ' : Path a b)
    (hγ : ∀ t, γ t ∈ S) (hγ' : ∀ t, γ' t ∈ S) : γ.Homotopic γ' := by
  have hmem : ∀ (s : I) (t : I), (1 - (s : ℝ)) • e (γ t) + (s : ℝ) • e (γ' t) ∈ e.target := by
    intro s t
    have h := hconv (Set.mem_image_of_mem e (hγ t)) (Set.mem_image_of_mem e (hγ' t))
      (sub_nonneg.2 s.2.2) s.2.1 (by ring)
    obtain ⟨x, hx, hxe⟩ := h
    rw [← hxe]; exact e.map_source (hS hx)
  have hcont : Continuous fun p : I × I =>
      (1 - (p.1 : ℝ)) • e (γ p.2) + (p.1 : ℝ) • e (γ' p.2) := by
    have hc1 : Continuous fun p : I × I => e (γ p.2) :=
      e.continuousOn.comp_continuous (γ.continuous.comp continuous_snd) fun p => hS (hγ _)
    have hc2 : Continuous fun p : I × I => e (γ' p.2) :=
      e.continuousOn.comp_continuous (γ'.continuous.comp continuous_snd) fun p => hS (hγ' _)
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul hc1).add
      ((continuous_subtype_val.comp continuous_fst).smul hc2)
  refine ⟨{
    toFun := fun p => e.symm ((1 - (p.1 : ℝ)) • e (γ p.2) + (p.1 : ℝ) • e (γ' p.2))
    continuous_toFun := e.continuousOn_symm.comp_continuous hcont fun p => hmem p.1 p.2
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro t
    simpa using e.left_inv (hS (hγ t))
  · intro t
    simpa using e.left_inv (hS (hγ' t))
  · intro s x hx
    have hx' : γ x = γ' x := by
      rcases hx with rfl | rfl <;> simp
    have h1 : e.symm ((1 - (s : ℝ)) • e (γ x) + (s : ℝ) • e (γ' x)) = γ x := by
      rw [← hx', ← add_smul, sub_add_cancel, one_smul]
      exact e.left_inv (hS (hγ x))
    simpa [hx'] using h1

end Chart

section ChartBall

variable {E M : Type*} [NormedAddCommGroup E] [TopologicalSpace M] [ChartedSpace E M]

variable (E) in
/-- A radius `r > 0` such that the ball of radius `r` around the chart image of `c` lies in the target
of `chartAt E c`. -/
def ucBallRadius (c : M) : ℝ :=
  Classical.choose (Metric.isOpen_iff.1 (chartAt E c).open_target (chartAt E c c)
    ((chartAt E c).map_source (mem_chart_source E c)))

variable (E) in
theorem ucBallRadius_pos (c : M) : 0 < ucBallRadius E c :=
  (Classical.choose_spec (Metric.isOpen_iff.1 (chartAt E c).open_target (chartAt E c c)
    ((chartAt E c).map_source (mem_chart_source E c)))).1

variable (E) in
theorem ball_ucBallRadius_subset (c : M) :
    Metric.ball (chartAt E c c) (ucBallRadius E c) ⊆ (chartAt E c).target :=
  (Classical.choose_spec (Metric.isOpen_iff.1 (chartAt E c).open_target (chartAt E c c)
    ((chartAt E c).map_source (mem_chart_source E c)))).2

variable (E) in
/-- The chart ball of `c`: the preimage under `chartAt E c` of a small ball around the image of `c`. -/
def ucBall (c : M) : Set M :=
  (chartAt E c).source ∩ (chartAt E c) ⁻¹' Metric.ball (chartAt E c c) (ucBallRadius E c)

theorem isOpen_ucBall (c : M) : IsOpen (ucBall E c) :=
  (chartAt E c).isOpen_inter_preimage Metric.isOpen_ball

theorem mem_ucBall_self (c : M) : c ∈ ucBall E c :=
  ⟨mem_chart_source E c, Metric.mem_ball_self (ucBallRadius_pos E c)⟩

theorem ucBall_subset_source (c : M) : ucBall E c ⊆ (chartAt E c).source := fun _ h => h.1

theorem image_ucBall (c : M) :
    chartAt E c '' ucBall E c = Metric.ball (chartAt E c c) (ucBallRadius E c) := by
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx.2
  · intro hv
    have ht := ball_ucBallRadius_subset E c hv
    refine ⟨(chartAt E c).symm v, ⟨(chartAt E c).map_target ht, ?_⟩, (chartAt E c).right_inv ht⟩
    simpa [(chartAt E c).right_inv ht] using hv

variable [NormedSpace ℝ E] in
theorem convex_image_ucBall (c : M) : Convex ℝ (chartAt E c '' ucBall E c) := by
  rw [image_ucBall]; exact convex_ball _ _

variable [NormedSpace ℝ E] in
/-- Any two paths with the same endpoints inside a chart ball are homotopic. -/
theorem ucBall_homotopic (c : M) {a b : M} (γ γ' : Path a b) (hγ : ∀ t, γ t ∈ ucBall E c)
    (hγ' : ∀ t, γ' t ∈ ucBall E c) : γ.Homotopic γ' :=
  path_homotopic_of_chartConvex (chartAt E c) (ucBall_subset_source c)
    (convex_image_ucBall c) γ γ' hγ hγ'

variable [NormedSpace ℝ E] in
/-- A chart ball is path connected to its centre. -/
theorem ucBall_joinedIn (c y : M) (hy : y ∈ ucBall E c) :
    JoinedIn (ucBall E c) c y := by
  set e := chartAt E c
  have hmem : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → AffineMap.lineMap (e c) (e y) t ∈ e.target := by
    intro t ht
    have h : AffineMap.lineMap (e c) (e y) t ∈ Metric.ball (e c) (ucBallRadius E c) :=
      (convex_ball (e c) (ucBallRadius E c)).lineMap_mem
        (Metric.mem_ball_self (ucBallRadius_pos E c)) hy.2 ht
    exact ball_ucBallRadius_subset E c h
  refine JoinedIn.ofLine (f := fun t : ℝ => e.symm (AffineMap.lineMap (e c) (e y) t)) ?_ ?_ ?_ ?_
  · exact e.continuousOn_symm.comp (by simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; fun_prop :
      Continuous fun t : ℝ => AffineMap.lineMap (e c) (e y) t).continuousOn hmem
  · simpa using e.left_inv (mem_chart_source E c)
  · simpa using e.left_inv hy.1
  · rintro _ ⟨t, ht, rfl⟩
    have hT := hmem t ht
    have h' := (convex_ball (e c) (ucBallRadius E c)).lineMap_mem
        (Metric.mem_ball_self (ucBallRadius_pos E c)) hy.2 ht
    refine ⟨e.map_target hT, ?_⟩
    change e (e.symm (AffineMap.lineMap (e c) (e y) t)) ∈ Metric.ball (e c) (ucBallRadius E c)
    rw [e.right_inv hT]
    exact h'

end ChartBall

end RicciGeometry
