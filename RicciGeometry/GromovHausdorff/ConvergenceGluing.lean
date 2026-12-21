module

public import RicciGeometry.GromovHausdorff.Convergence
public import Mathlib.Topology.MetricSpace.Gluing
public import Mathlib.Topology.MetricSpace.Completion

/-!
# Gluing: map-based pointed convergence implies Definition 9.6

A *coupling* of metric spaces `X`, `Y` is recorded by its cross distances `ρ : X → Y → ℝ`
(`IsCoupling ρ`: the function `X ⊕ Y → X ⊕ Y → ℝ` extending both metrics by `ρ` is a
pseudometric). Approximations give couplings (`exists_isCoupling`, through Mathlib's
`Metric.glueMetricApprox`).

Given couplings `ρ i` of `X i` with `Y` for every `i` (`StarData`), the **star gluing**
`StarSpace D = Y ⊕ Σ i, X i` carries the pseudometric that restricts to the given metrics on `Y`
and each `X i`, equals `ρ i` between `X i` and `Y`, and equals `inf_{w ∈ Y} (ρ i a w + ρ j b w)`
between `X i` and `X j` (`i ≠ j`). Its completion is a complete separable metric space in which all
`X i` and `Y` embed isometrically (`isometry_inl`, `isometry_mk`, `dist_mk_inl`).

* `pointedGHConverges_of_coupling` — the realization criterion: couplings with `ρ i (x i) y ≤ ε`
  and two-sided `ε`-density of the balls (with radius margin `ε`) give Definition 9.6.
* `PointedGHCloseConverges.pointedGHConverges` (no length hypothesis); together with
  `PointedGHConverges.pointedGHCloseConverges`: `pointedGHConverges_iff_pointedGHCloseConverges`.
* `pointedGHConverges_of_pointedConverges`, and for a geodesic limit
  `pointedGHConverges_iff_pointedConverges`.
-/

@[expose] public section

open Set Metric Filter
open scoped Topology

noncomputable section

universe u v

namespace RicciGeometry

open IntermediateCurvature

/-- Cross distances `ρ : X → Y → ℝ` of a coupling: extending the metrics of `X` and `Y` by `ρ`
gives a pseudometric on `X ⊕ Y`. -/
structure IsCoupling {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (ρ : X → Y → ℝ) : Prop where
  nonneg : ∀ a w, 0 ≤ ρ a w
  le_right : ∀ a w w', ρ a w ≤ ρ a w' + dist w' w
  le_left : ∀ a a' w, ρ a w ≤ dist a a' + ρ a' w
  dist_left : ∀ a a' w, dist a a' ≤ ρ a w + ρ a' w
  dist_right : ∀ a w w', dist w w' ≤ ρ a w + ρ a w'

/-- **Couplings from approximations.** If `g : X → Y` has distortion `≤ 2c` (`c > 0`) on a nonempty
set `S`, there is a coupling with `ρ a b ≤ d(a, p) + d(b, g p) + c` for every `p ∈ S`. -/
theorem exists_isCoupling {X Y : Type*} [MetricSpace X] [MetricSpace Y] {S : Set X}
    (hS : S.Nonempty) (g : X → Y) {c : ℝ} (hc : 0 < c) (hg : DistortionLE g S (2 * c)) :
    ∃ ρ : X → Y → ℝ, IsCoupling ρ ∧ ∀ a b, ∀ p ∈ S, ρ a b ≤ dist a p + dist b (g p) + c := by
  have : Nonempty S := hS.to_subtype
  let m : MetricSpace (X ⊕ Y) := Metric.glueMetricApprox (fun p : S ↦ (p : X))
    (fun p : S ↦ g p) c hc fun p q ↦ by
      rw [abs_sub_comm]; exact hg p p.2 q q.2
  have hl : ∀ a a' : X, dist (Sum.inl a : X ⊕ Y) (Sum.inl a') = dist a a' := fun _ _ ↦ rfl
  have hr : ∀ b b' : Y, dist (Sum.inr b : X ⊕ Y) (Sum.inr b') = dist b b' := fun _ _ ↦ rfl
  refine ⟨fun a b ↦ dist (Sum.inl a : X ⊕ Y) (Sum.inr b), ⟨fun a w ↦ dist_nonneg,
    fun a w w' ↦ ?_, fun a a' w ↦ ?_, fun a a' w ↦ ?_, fun a w w' ↦ ?_⟩, fun a b p hp ↦ ?_⟩
  · rw [← hr]; exact dist_triangle _ _ _
  · rw [← hl]; exact dist_triangle _ _ _
  · rw [← hl, dist_comm (Sum.inl a' : X ⊕ Y)]; exact dist_triangle _ _ _
  · rw [← hr, dist_comm (Sum.inl a : X ⊕ Y)]; exact dist_triangle _ _ _
  · change (⨅ q : S, dist a q + dist b (g q)) + c ≤ _
    have hb : BddBelow (range fun q : S ↦ dist a q + dist b (g q)) :=
      ⟨0, forall_mem_range.2 fun _ ↦ by positivity⟩
    linarith [ciInf_le hb ⟨p, hp⟩]

/-- A family of couplings of `X i` with `Y`. -/
structure StarData (X : ℕ → Type u) [∀ i, PseudoMetricSpace (X i)] (Y : Type v)
    [PseudoMetricSpace Y] where
  /-- the cross distances -/
  ρ : ∀ i, X i → Y → ℝ
  isCoupling : ∀ i, IsCoupling (ρ i)

variable {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {Y : Type v} [MetricSpace Y]

/-- The star gluing of the `X i` along `Y`, as a type: `Y ⊕ Σ i, X i`. -/
def StarSpace (_ : StarData X Y) : Type (max v u) := Y ⊕ (Σ i, X i)

namespace StarSpace

attribute [local instance] Metric.Sigma.instDist

variable (D : StarData X Y)

/-- The point `b ∈ Y` of the star gluing. -/
def ofY (b : Y) : StarSpace D := Sum.inl b

/-- The point `a ∈ X i` of the star gluing. -/
def ofX (i : ℕ) (a : X i) : StarSpace D := Sum.inr ⟨i, a⟩

/-- The piece containing a point (`none` for `Y`). -/
def piece : StarSpace D → Option ℕ
  | .inl _ => none
  | .inr p => some p.1

/-- Distance of a point to a point of `Y`. -/
def toY : StarSpace D → Y → ℝ
  | .inl b, w => dist b w
  | .inr p, w => D.ρ p.1 p.2 w

/-- Distance inside a piece. -/
def intr : StarSpace D → StarSpace D → ℝ
  | .inl b, .inl b' => dist b b'
  | .inr p, .inr q => dist p q
  | _, _ => 0

/-- Distance through `Y`. -/
def thruY (p q : StarSpace D) : ℝ := ⨅ w : Y, toY D p w + toY D q w

open scoped Classical in
/-- The star distance. -/
def starDist (p q : StarSpace D) : ℝ := if piece D p = piece D q then intr D p q else thruY D p q

variable {D}

theorem toY_nonneg (p : StarSpace D) (w : Y) : 0 ≤ toY D p w := by
  rcases p with b | ⟨i, a⟩
  · exact dist_nonneg
  · exact (D.isCoupling i).nonneg a w

theorem toY_le (p : StarSpace D) (w w' : Y) : toY D p w ≤ toY D p w' + dist w' w := by
  rcases p with b | ⟨i, a⟩
  · exact dist_triangle _ _ _
  · exact (D.isCoupling i).le_right a w w'

theorem dist_le_toY (p : StarSpace D) (w w' : Y) : dist w w' ≤ toY D p w + toY D p w' := by
  rcases p with b | ⟨i, a⟩
  · exact dist_triangle_left _ _ _
  · exact (D.isCoupling i).dist_right a w w'

theorem toY_le_intr {p q : StarSpace D} (h : piece D p = piece D q) (w : Y) :
    toY D p w ≤ intr D p q + toY D q w := by
  rcases p with b | ⟨i, a⟩ <;> rcases q with b' | ⟨j, a'⟩
  · exact dist_triangle _ _ _
  · exact absurd h (by simp [piece])
  · exact absurd h (by simp [piece])
  · obtain rfl : i = j := Option.some_injective _ h
    change D.ρ i a w ≤ dist (⟨i, a⟩ : Σ k, X k) ⟨i, a'⟩ + D.ρ i a' w
    rw [Metric.Sigma.dist_same]
    exact (D.isCoupling i).le_left a a' w

theorem intr_le {p q : StarSpace D} (h : piece D p = piece D q) (w : Y) :
    intr D p q ≤ toY D p w + toY D q w := by
  rcases p with b | ⟨i, a⟩ <;> rcases q with b' | ⟨j, a'⟩
  · exact dist_triangle_right _ _ _
  · exact absurd h (by simp [piece])
  · exact absurd h (by simp [piece])
  · obtain rfl : i = j := Option.some_injective _ h
    change dist (⟨i, a⟩ : Σ k, X k) ⟨i, a'⟩ ≤ D.ρ i a w + D.ρ i a' w
    rw [Metric.Sigma.dist_same]
    exact (D.isCoupling i).dist_left a a' w

theorem intr_triangle {p q r : StarSpace D} (h₁ : piece D p = piece D q)
    (h₂ : piece D q = piece D r) : intr D p r ≤ intr D p q + intr D q r := by
  rcases p with b | ⟨i, a⟩ <;> rcases q with b' | ⟨j, a'⟩ <;> rcases r with b'' | ⟨k, a''⟩ <;>
    simp only [piece, reduceCtorEq] at h₁ h₂
  · exact dist_triangle _ _ _
  · exact Metric.Sigma.dist_triangle _ _ _

theorem intr_comm {p q : StarSpace D} (h : piece D p = piece D q) : intr D p q = intr D q p := by
  rcases p with b | ⟨i, a⟩ <;> rcases q with b' | ⟨j, a'⟩
  · exact dist_comm _ _
  · exact absurd h (by simp [piece])
  · exact absurd h (by simp [piece])
  · obtain rfl : i = j := Option.some_injective _ h
    change dist (⟨i, a⟩ : Σ k, X k) ⟨i, a'⟩ = dist (⟨i, a'⟩ : Σ k, X k) ⟨i, a⟩
    rw [Metric.Sigma.dist_same, Metric.Sigma.dist_same, dist_comm]

theorem intr_self (p : StarSpace D) : intr D p p = 0 := by
  rcases p with b | ⟨i, a⟩
  · exact dist_self b
  · change dist (⟨i, a⟩ : Σ k, X k) ⟨i, a⟩ = 0
    rw [Metric.Sigma.dist_same, dist_self]

theorem bddBelow_thruY (p q : StarSpace D) :
    BddBelow (range fun w ↦ toY D p w + toY D q w) :=
  ⟨0, forall_mem_range.2 fun w ↦ add_nonneg (toY_nonneg p w) (toY_nonneg q w)⟩

theorem thruY_le (p q : StarSpace D) (w : Y) : thruY D p q ≤ toY D p w + toY D q w :=
  ciInf_le (bddBelow_thruY p q) w

theorem le_thruY [Nonempty Y] {p q : StarSpace D} {c : ℝ} (h : ∀ w, c ≤ toY D p w + toY D q w) :
    c ≤ thruY D p q :=
  le_ciInf h

theorem thruY_comm (p q : StarSpace D) : thruY D p q = thruY D q p := by
  simp only [thruY, add_comm]

variable [Nonempty Y]

theorem thruY_triangle (p q r : StarSpace D) : thruY D p r ≤ thruY D p q + thruY D q r := by
  have key : ∀ w w', thruY D p r ≤ (toY D p w + toY D q w) + (toY D q w' + toY D r w') := by
    intro w w'
    linarith [thruY_le p r w, toY_le r w w', dist_le_toY q w' w]
  have h1 : ∀ w', thruY D p r - (toY D q w' + toY D r w') ≤ thruY D p q := fun w' ↦
    le_thruY fun w ↦ by linarith [key w w']
  have h2 : thruY D p r - thruY D p q ≤ thruY D q r := le_thruY fun w' ↦ by linarith [h1 w']
  linarith

theorem thruY_le_intr_add {p q : StarSpace D} (h : piece D p = piece D q) (r : StarSpace D) :
    thruY D p r ≤ intr D p q + thruY D q r := by
  have h1 : thruY D p r - intr D p q ≤ thruY D q r := le_thruY fun w ↦ by
    linarith [thruY_le p r w, toY_le_intr h w]
  linarith

theorem intr_le_thruY {p q : StarSpace D} (h : piece D p = piece D q) : intr D p q ≤ thruY D p q :=
  le_thruY (intr_le h)

open scoped Classical in
theorem starDist_triangle (p q r : StarSpace D) :
    starDist D p r ≤ starDist D p q + starDist D q r := by
  unfold starDist
  by_cases hpr : piece D p = piece D r
  · rw [ite_eq_left hpr]
    by_cases hpq : piece D p = piece D q
    · have hqr : piece D q = piece D r := hpq.symm.trans hpr
      rw [ite_eq_left hpq, ite_eq_left hqr]
      exact intr_triangle hpq hqr
    · have hqr : ¬ piece D q = piece D r := fun h ↦ hpq (hpr.trans h.symm)
      rw [ite_eq_right hpq, ite_eq_right hqr]
      exact (intr_le_thruY hpr).trans (thruY_triangle p q r)
  · rw [ite_eq_right hpr]
    by_cases hpq : piece D p = piece D q
    · have hqr : ¬ piece D q = piece D r := fun h ↦ hpr (hpq.trans h)
      rw [ite_eq_left hpq, ite_eq_right hqr]
      exact thruY_le_intr_add hpq r
    · rw [ite_eq_right hpq]
      by_cases hqr : piece D q = piece D r
      · rw [ite_eq_left hqr, thruY_comm p r, thruY_comm p q, intr_comm hqr, add_comm]
        exact thruY_le_intr_add hqr.symm p
      · rw [ite_eq_right hqr]
        exact thruY_triangle p q r

/-- The star pseudometric. -/
instance instPseudoMetricSpace : PseudoMetricSpace (StarSpace D) where
  dist := starDist D
  dist_self p := by simp [starDist, intr_self]
  dist_comm p q := by
    unfold starDist
    by_cases h : piece D p = piece D q
    · rw [ite_eq_left h, ite_eq_left h.symm, intr_comm h]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), thruY_comm]
  dist_triangle := starDist_triangle

theorem dist_def (p q : StarSpace D) : dist p q = starDist D p q := rfl

/-- `Y` embeds isometrically. -/
theorem isometry_inl : Isometry (ofY D) :=
  Isometry.of_dist_eq fun b b' ↦ by
    rw [dist_def, starDist, ite_eq_left (show piece D (ofY D b) = piece D (ofY D b') from rfl)]
    rfl

/-- Each `X i` embeds isometrically. -/
theorem isometry_mk (i : ℕ) : Isometry (ofX D i) :=
  Isometry.of_dist_eq fun a a' ↦ by
    rw [dist_def, starDist,
      ite_eq_left (show piece D (ofX D i a) = piece D (ofX D i a') from rfl)]
    exact Metric.Sigma.dist_same i a a'

/-- The distance between `a ∈ X i` and `b ∈ Y` is `ρ i a b`. -/
theorem dist_mk_inl (i : ℕ) (a : X i) (b : Y) :
    dist (ofX D i a) (ofY D b) = D.ρ i a b := by
  rw [dist_def, starDist, ite_eq_right (by simp [piece, ofX, ofY])]
  refine le_antisymm ?_ (le_thruY fun w ↦ ?_)
  · have := thruY_le (ofX D i a) (ofY D b) b
    simpa [toY, ofX, ofY] using this
  · have := (D.isCoupling i).le_right a b w
    change D.ρ i a b ≤ D.ρ i a w + dist b w
    linarith [dist_comm b w]

/-- The star gluing of separable spaces is separable. -/
theorem separableSpace [∀ i, TopologicalSpace.SeparableSpace (X i)]
    [TopologicalSpace.SeparableSpace Y] : TopologicalSpace.SeparableSpace (StarSpace D) := by
  rw [← TopologicalSpace.isSeparable_univ_iff]
  have hU : (univ : Set (StarSpace D)) =
      range (ofY D) ∪ ⋃ i, range (ofX D i) := by
    ext p
    simp only [mem_univ, mem_union, mem_range, mem_iUnion, true_iff]
    rcases p with b | ⟨i, a⟩
    · exact Or.inl ⟨b, rfl⟩
    · exact Or.inr ⟨i, a, rfl⟩
  rw [hU]
  exact (TopologicalSpace.isSeparable_range isometry_inl.continuous).union
    (TopologicalSpace.IsSeparable.iUnion fun i ↦
      TopologicalSpace.isSeparable_range (isometry_mk i).continuous)

end StarSpace

/-- **Realization criterion.** Couplings `ρ i` of `X i` with `Y` such that, for every `ε > 0`,
`R > 0` and all large `i`, `ρ i (x i) y ≤ ε`, every point of `B̄_R(x i)` is `ρ i`-within `ε` of
`B̄_{R+ε}(y)`, and every point of `B̄_R(y)` is `ρ i`-within `ε` of `B̄_{R+ε}(x i)`, give
Definition 9.6 (realization: the completion of the star gluing). -/
theorem pointedGHConverges_of_coupling [∀ i, ProperSpace (X i)] [ProperSpace Y]
    (D : StarData X Y) (x : ∀ i, X i) (y : Y)
    (h : ∀ ε > 0, ∀ R > 0, ∀ᶠ i in atTop, D.ρ i (x i) y ≤ ε ∧
      (∀ a ∈ closedBall (x i) R, ∃ b ∈ closedBall y (R + ε), D.ρ i a b ≤ ε) ∧
      (∀ b ∈ closedBall y R, ∃ a ∈ closedBall (x i) (R + ε), D.ρ i a b ≤ ε)) :
    PointedGHConverges x y := by
  have : Nonempty Y := ⟨y⟩
  have := StarSpace.separableSpace (D := D)
  let ι : StarSpace D → UniformSpace.Completion (StarSpace D) := (↑)
  have hι : Isometry ι := UniformSpace.Completion.coe_isometry
  have hdist : ∀ i (a : X i) (b : Y), dist (ι (StarSpace.ofX D i a)) (ι (StarSpace.ofY D b)) = D.ρ i a b :=
    fun i a b ↦ by rw [hι.dist_eq, StarSpace.dist_mk_inl]
  refine ⟨UniformSpace.Completion (StarSpace D), inferInstance, inferInstance, inferInstance,
    fun i a ↦ ι (StarSpace.ofX D i a), fun b ↦ ι (StarSpace.ofY D b),
    fun i ↦ hι.comp (StarSpace.isometry_mk i), hι.comp StarSpace.isometry_inl,
    fun ε hε R hR ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 (h ε hε R hR)
  refine ⟨i₀, fun i hi ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hi₀ i hi
  refine ⟨by rw [hdist]; exact h1, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hab⟩ := h2 a ha
    exact mem_cthickening_of_dist_le _ _ ε _ ⟨b, hb, rfl⟩ (by rw [hdist]; exact hab)
  · rintro _ ⟨b, hb, rfl⟩
    obtain ⟨a, ha, hab⟩ := h3 b hb
    exact mem_cthickening_of_dist_le _ _ ε _ ⟨a, ha, rfl⟩
      (by rw [dist_comm, hdist]; exact hab)

/-- **Weak maps ⇒ Definition 9.6** (no length hypothesis). The coupling of `X i`
with `Y` glues `p ∈ B̄_{T i}(x i)` to `f i p` at distance `ε i + 1/(i+1)`; at scale `(ε, R)` the
clauses hold once `3 ε i + 1/(i+1) ≤ ε` and `R ≤ T i - ε i`. -/
theorem PointedGHCloseConverges.pointedGHConverges [∀ i, ProperSpace (X i)] [ProperSpace Y]
    {x : ∀ i, X i} {y : Y} (h : PointedGHCloseConverges x y) : PointedGHConverges x y := by
  classical
  obtain ⟨T, ε, f, hT, hε, hf⟩ := h
  let good : ℕ → Prop := fun i ↦ 0 ≤ T i ∧ dist (f i (x i)) y ≤ ε i ∧
    DistortionLE (f i) (closedBall (x i) (T i)) (ε i) ∧
    ∀ w ∈ closedBall y (T i - ε i), ∃ a ∈ closedBall (x i) (T i), dist (f i a) w ≤ ε i
  have hcpl : ∀ i, ∃ ρ : X i → Y → ℝ, IsCoupling ρ ∧ (good i → ∀ a b, ∀ p ∈ closedBall (x i) (T i),
      ρ a b ≤ dist a p + dist b (f i p) + (ε i + 1 / ((i : ℝ) + 1))) := by
    intro i
    by_cases hi : good i
    · obtain ⟨h0, h1, h2, -⟩ := hi
      have hε0 : 0 ≤ ε i := dist_nonneg.trans h1
      obtain ⟨ρ, hρ, hb⟩ := exists_isCoupling (S := closedBall (x i) (T i))
        ⟨x i, mem_closedBall_self h0⟩ (f i) (c := ε i + 1 / ((i : ℝ) + 1)) (by positivity)
        (h2.mono subset_rfl (by have : 0 < 1 / ((i : ℝ) + 1) := by positivity
                                linarith))
      exact ⟨ρ, hρ, fun _ ↦ hb⟩
    · obtain ⟨ρ, hρ, -⟩ := exists_isCoupling (S := {x i}) (singleton_nonempty _)
        (fun _ ↦ y) one_pos (fun a ha a' ha' ↦ by
          rw [mem_singleton_iff] at ha ha'; subst ha ha'; simp)
      exact ⟨ρ, hρ, fun h ↦ absurd h hi⟩
  choose ρ hρ hρb using hcpl
  refine pointedGHConverges_of_coupling ⟨ρ, hρ⟩ x y fun ε₀ hε₀ R hR ↦ ?_
  have hsmall : Tendsto (fun i : ℕ ↦ 3 * ε i + 1 / ((i : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using (hε.const_mul 3).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hTε : Tendsto (fun i ↦ T i - ε i) atTop atTop := by
    simpa [sub_eq_add_neg] using hT.atTop_add hε.neg
  filter_upwards [hsmall.eventually (Iic_mem_nhds hε₀), hTε.eventually_ge_atTop R,
    hT.eventually_ge_atTop 0, hf] with i hs hRT h0 hi
  have hg : good i := ⟨h0, hi⟩
  obtain ⟨h1, h2, h3⟩ := hi
  have hε0 : 0 ≤ ε i := dist_nonneg.trans h1
  have hpos : 0 < 1 / ((i : ℝ) + 1) := by positivity
  have hs : 3 * ε i + 1 / ((i : ℝ) + 1) ≤ ε₀ := hs
  have hxi : x i ∈ closedBall (x i) (T i) := mem_closedBall_self h0
  have hRT' : R ≤ T i := by linarith
  refine ⟨?_, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have := hρb i hg (x i) y (x i) hxi
    rw [dist_self] at this
    change ρ i (x i) y ≤ ε₀
    linarith [dist_comm y (f i (x i))]
  · have haT : a ∈ closedBall (x i) (T i) := closedBall_subset_closedBall hRT' ha
    refine ⟨f i a, ?_, ?_⟩
    · rw [mem_closedBall] at ha ⊢
      linarith [h2.dist_map_le haT hxi, dist_triangle (f i a) (f i (x i)) y]
    · have := hρb i hg a (f i a) a haT
      rw [dist_self, dist_self] at this
      change ρ i a (f i a) ≤ ε₀
      linarith
  · obtain ⟨a, haT, hab⟩ := h3 b (closedBall_subset_closedBall hRT hb)
    refine ⟨a, ?_, ?_⟩
    · rw [mem_closedBall] at hb ⊢
      linarith [h2.dist_le haT hxi, dist_triangle4 (f i a) b y (f i (x i)),
        dist_comm y (f i (x i))]
    · have := hρb i hg a b a haT
      rw [dist_self] at this
      change ρ i a b ≤ ε₀
      linarith [dist_comm b (f i a)]

/-- **Definition 9.6 ⇔ weak maps** (proper spaces, no length hypothesis). -/
theorem pointedGHConverges_iff_pointedGHCloseConverges [∀ i, ProperSpace (X i)] [ProperSpace Y]
    {x : ∀ i, X i} {y : Y} : PointedGHConverges x y ↔ PointedGHCloseConverges x y :=
  ⟨PointedGHConverges.pointedGHCloseConverges, PointedGHCloseConverges.pointedGHConverges⟩

/-- **`PointedConverges` ⇒ Definition 9.6** (proper spaces, no length hypothesis). -/
theorem pointedGHConverges_of_pointedConverges [∀ i, ProperSpace (X i)]
    [ProperSpace Y] {x : ∀ i, X i} {y : Y} (h : PointedConverges x y) : PointedGHConverges x y :=
  (pointedGHCloseConverges_of_pointedConverges h).pointedGHConverges

/-- **Definition 9.6 ⇔ `PointedConverges` for a geodesic limit**. -/
theorem pointedGHConverges_iff_pointedConverges [∀ i, ProperSpace (X i)] [ProperSpace Y]
    {x : ∀ i, X i} {y : Y} (hY : IsGeodesicSpace Y) :
    PointedGHConverges x y ↔ PointedConverges x y :=
  ⟨fun h ↦ h.pointedGHCloseConverges.pointedConverges hY, fun h ↦ pointedGHConverges_of_pointedConverges h⟩

end RicciGeometry
