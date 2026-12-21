module

public import RicciGeometry.GromovHausdorff.Pointed
public import IntermediateCurvature.Metric.GHApprox

/-!
# From closed-ball approximations to the pointed GH distance of open balls

Internal bridge lemmas for `RicciGeometry.pghEDist` (`RicciGeometry/GromovHausdorff/Pointed.lean`).

* `pghEDist_le_of_isometry` — any pair of isometric embeddings into a common pseudometric space
  bounds `pghEDist` by the maximum of the Hausdorff distance of the images and the distance of the
  images of the base points.
* `pghEDist_congr` — `pghEDist` is invariant under isometries of either factor.
* `pghEDist_le_of_glue` — bound via Mathlib's approximate gluing `Metric.glueMetricApprox`.
* `pghEDist_eball_le_of_ghClose` — if `f` is `GHClose` at radius `T` with error `ε`
  (closed balls, intermediate-curvature convention) and both spaces have approximate segments,
  then the pointed GH distance of the open balls `B_T(a)`, `B_T(b)` is at most `10 ε`.
-/

public section

open Set Metric
open scoped ENNReal

universe u v w u' v'

namespace RicciGeometry

/-- Isometric embeddings of `X` and `Y` into a common pseudometric space bound the pointed GH
distance by the Hausdorff distance of the images and the distance of the base points. -/
theorem pghEDist_le_of_isometry {X : Type u} {Y : Type v} {Z : Type w} [MetricSpace X]
    [MetricSpace Y] [PseudoMetricSpace Z] {f : X → Z} {g : Y → Z} (hf : Isometry f)
    (hg : Isometry g) (x : X) (y : Y) :
    pghEDist X Y x y ≤ max (Metric.hausdorffEDist (range f) (range g)) (edist (f x) (g y)) := by
  let m : PseudoMetricSpace (X ⊕ Y) := PseudoMetricSpace.induced (Sum.elim f g) inferInstance
  have h : Isometry (Sum.elim f g) := PseudoMetricSpace.isometry_induced _
  let c : ReifenbergCheegerColding.GHCoupling X Y :=
    ⟨m, Isometry.of_dist_eq fun a b => hf.dist_eq a b,
      Isometry.of_dist_eq fun a b => hg.dist_eq a b⟩
  have e1 : c.hausdorffEDist = Metric.hausdorffEDist (range f) (range g) := by
    simpa only [ReifenbergCheegerColding.GHCoupling.hausdorffEDist, ← range_comp,
      Function.comp_def, Sum.elim_inl, Sum.elim_inr] using
      (Metric.hausdorffEDist_image h
        (s := range (Sum.inl : X → X ⊕ Y))
        (t := range (Sum.inr : Y → X ⊕ Y))).symm
  have e2 : edist (Sum.inl x : X ⊕ Y) (Sum.inr y) = edist (f x) (g y) := h.edist_eq _ _
  calc pghEDist X Y x y ≤ max c.hausdorffEDist (edist (Sum.inl x : X ⊕ Y) (Sum.inr y)) :=
        iInf_le (fun c : ReifenbergCheegerColding.GHCoupling X Y =>
          max c.hausdorffEDist (letI := c.metric; edist (Sum.inl x : X ⊕ Y) (Sum.inr y))) c
    _ = _ := by rw [e1, e2]

/-- One inequality of the isometry invariance. -/
theorem pghEDist_le_congr {X : Type u} {X' : Type u'} {Y : Type v} {Y' : Type v'}
    [MetricSpace X] [MetricSpace X'] [MetricSpace Y] [MetricSpace Y']
    (e : X ≃ᵢ X') (e' : Y ≃ᵢ Y') (x : X) (y : Y) :
    pghEDist X Y x y ≤ pghEDist X' Y' (e x) (e' y) := by
  refine le_iInf fun c => ?_
  let := c.metric
  have hl : Isometry (Sum.inl : X' → X' ⊕ Y') := c.isometry_inl
  have hr : Isometry (Sum.inr : Y' → X' ⊕ Y') := c.isometry_inr
  refine (pghEDist_le_of_isometry (hl.comp e.isometry) (hr.comp e'.isometry) x y).trans
    (le_of_eq ?_)
  simp only [range_comp, e.range_eq_univ, e'.range_eq_univ, image_univ, Function.comp_apply]
  rfl

/-- **Isometry invariance** of the pointed GH distance. -/
theorem pghEDist_congr {X : Type u} {X' : Type u'} {Y : Type v} {Y' : Type v'}
    [MetricSpace X] [MetricSpace X'] [MetricSpace Y] [MetricSpace Y']
    (e : X ≃ᵢ X') (e' : Y ≃ᵢ Y') (x : X) (y : Y) :
    pghEDist X' Y' (e x) (e' y) = pghEDist X Y x y := by
  refine le_antisymm ?_ (pghEDist_le_congr e e' x y)
  simpa using pghEDist_le_congr e.symm e'.symm (e x) (e' y)

/-- Bound on `pghEDist` from an approximate gluing (`Metric.glueMetricApprox`): `Φ p` and `Ψ p`
are put at distance `δ`; `η` controls the density of `Φ`, `Ψ` and the base points. -/
theorem pghEDist_le_of_glue {X : Type u} {Y : Type v} {Z : Type w} [MetricSpace X]
    [MetricSpace Y] [Nonempty Z] (Φ : Z → X) (Ψ : Z → Y) {δ η : ℝ} (hδ : 0 < δ)
    (H : ∀ p q, |dist (Φ p) (Φ q) - dist (Ψ p) (Ψ q)| ≤ 2 * δ)
    (hΦ : ∀ x, ∃ p, dist x (Φ p) ≤ η) (hΨ : ∀ y, ∃ p, dist y (Ψ p) ≤ η)
    {x₀ : X} {y₀ : Y} (p₀ : Z) (h₀ : dist x₀ (Φ p₀) + dist y₀ (Ψ p₀) ≤ η) :
    pghEDist X Y x₀ y₀ ≤ ENNReal.ofReal (η + δ) := by
  let m : MetricSpace (X ⊕ Y) := Metric.glueMetricApprox Φ Ψ δ hδ H
  have hinl : Isometry (Sum.inl : X → X ⊕ Y) := Isometry.of_dist_eq fun _ _ => rfl
  have hinr : Isometry (Sum.inr : Y → X ⊕ Y) := Isometry.of_dist_eq fun _ _ => rfl
  have key : ∀ (x : X) (y : Y) (p : Z),
      dist (Sum.inl x : X ⊕ Y) (Sum.inr y) ≤ dist x (Φ p) + dist y (Ψ p) + δ := by
    intro x y p
    change (⨅ q, dist x (Φ q) + dist y (Ψ q)) + δ ≤ _
    have : (⨅ q, dist x (Φ q) + dist y (Ψ q)) ≤ dist x (Φ p) + dist y (Ψ p) :=
      ciInf_le ⟨0, forall_mem_range.2 fun _ => by positivity⟩ p
    linarith
  refine (pghEDist_le_of_isometry hinl hinr x₀ y₀).trans (max_le ?_ ?_)
  · apply Metric.hausdorffEDist_le_of_mem_edist
    · rintro _ ⟨x, rfl⟩
      obtain ⟨p, hp⟩ := hΦ x
      refine ⟨Sum.inr (Ψ p), mem_range_self _, ?_⟩
      rw [edist_dist]
      apply ENNReal.ofReal_le_ofReal
      have := key x (Ψ p) p
      rw [dist_self] at this
      linarith
    · rintro _ ⟨y, rfl⟩
      obtain ⟨p, hp⟩ := hΨ y
      refine ⟨Sum.inl (Φ p), mem_range_self _, ?_⟩
      rw [edist_comm, edist_dist]
      apply ENNReal.ofReal_le_ofReal
      have := key (Φ p) y p
      rw [dist_self] at this
      linarith
  · rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have := key x₀ y₀ p₀
    linarith

/-- Membership in the open ball `B_r(p)` of a metric space. -/
theorem mem_eball_ofReal_iff {M : Type u} [MetricSpace M] {p x : M} {r : ℝ} :
    x ∈ eball p (ENNReal.ofReal r) ↔ dist p x < r := by
  rw [mem_eball', edist_lt_ofReal]

/-- The distance of two points of `B_r(p)` is their distance in `M`. -/
theorem EBall.dist_eq {M : Type u} [MetricSpace M] {p : M} {r : ℝ} (x y : EBall p r) :
    dist x y = dist (x.1 : M) y.1 := by
  rw [dist_edist, dist_edist, EBall.edist_eq]

/-- Moving a point of `B̄_R(b)` inward along an approximate segment from `b`. -/
theorem exists_inward {Y : Type v} [MetricSpace Y] (hY : IntermediateCurvature.HasApproxSegments Y)
    {b y : Y} {s R η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) (hy : dist b y ≤ R) (hsR : s ≤ R) :
    ∃ z, dist b z ≤ s ∧ dist z y ≤ R - s + η := by
  by_cases h : dist b y ≤ s
  · exact ⟨y, h, by rw [dist_self]; linarith⟩
  · obtain ⟨z, hz1, hz2⟩ := hY b y s hs (le_of_lt (not_le.1 h)) η hη
    exact ⟨z, hz1, by linarith⟩

/-- **Closed-ball GH closeness gives a pointed GH bound for the open balls.** If `f` is
`GHClose` at radius `T` with error `ε` (base point within `ε`, distortion `≤ ε` on `B̄_T(a)`,
`ε`-dense in `B̄_T(b)`) and both spaces have approximate segments, then the pointed GH distance
of `(B_T(a), a)` and `(B_T(b), b)` is at most `10 ε`. -/
theorem pghEDist_eball_le_of_ghClose {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (hX : IntermediateCurvature.HasApproxSegments X)
    (hY : IntermediateCurvature.HasApproxSegments Y)
    {f : X → Y} {a : X} {b : Y} {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) (_hεT : ε ≤ T)
    (h : IntermediateCurvature.GHClose f a b T ε) :
    pghEDist (EBall a T) (EBall b T) (EBall.center a hT) (EBall.center b hT) ≤
      ENNReal.ofReal (10 * ε) := by
  have ha : a ∈ closedBall a T := mem_closedBall_self hT.le
  by_cases hsmall : T < 6 * ε
  · -- Trivial gluing of the two centers.
    have := pghEDist_le_of_glue (Z := Unit) (fun _ => EBall.center a hT)
      (fun _ => EBall.center b hT) (δ := ε) (η := 6 * ε) hε
      (fun _ _ => by simp only [dist_self, sub_self, abs_zero]; linarith)
      (fun x => ⟨(), by
        rw [EBall.dist_eq, dist_comm]
        exact (mem_eball_ofReal_iff.1 x.2).le.trans hsmall.le⟩)
      (fun y => ⟨(), by
        rw [EBall.dist_eq, dist_comm]
        exact (mem_eball_ofReal_iff.1 y.2).le.trans hsmall.le⟩)
      (x₀ := EBall.center a hT) (y₀ := EBall.center b hT) ()
      (by simp only [dist_self, add_zero]; linarith)
    exact this.trans (ENNReal.ofReal_le_ofReal (by linarith))
  · push Not at hsmall
    -- index set: the ball `B_{T - 2ε}(a)`
    let Z := {x : X // dist a x < T - 2 * ε}
    have hZa : dist a a < T - 2 * ε := by rw [dist_self]; linarith
    have : Nonempty Z := ⟨⟨a, hZa⟩⟩
    have hZmem : ∀ z : Z, z.1 ∈ closedBall a T := fun z => by
      rw [mem_closedBall, dist_comm]; linarith [z.2]
    have hfz : ∀ z : Z, dist b (f z.1) < T := fun z => by
      have h1 := h.distortion.dist_map_le ha (hZmem z)
      have h2 := dist_triangle b (f a) (f z.1)
      have h3 := h.dist_base
      rw [dist_comm] at h3
      linarith [z.2]
    let Φ : Z → EBall a T := fun z => ⟨z.1, mem_eball_ofReal_iff.2 (by linarith [z.2])⟩
    let Ψ : Z → EBall b T := fun z => ⟨f z.1, mem_eball_ofReal_iff.2 (hfz z)⟩
    have := pghEDist_le_of_glue Φ Ψ (δ := ε) (η := 8 * ε) hε
      (fun p q => by
        rw [EBall.dist_eq, EBall.dist_eq, abs_sub_comm]
        exact (h.distortion _ (hZmem p) _ (hZmem q)).trans (by linarith))
      (fun x => by
        obtain ⟨z, hz1, hz2⟩ := exists_inward hX (b := a) (y := x.1) (s := T - 3 * ε) (R := T)
          (by linarith) hε (mem_eball_ofReal_iff.1 x.2).le (by linarith)
        refine ⟨⟨z, by linarith⟩, ?_⟩
        rw [EBall.dist_eq, dist_comm]
        show dist z x.1 ≤ 8 * ε
        linarith)
      (fun y => by
        obtain ⟨y', hy1, hy2⟩ := exists_inward hY (b := b) (y := y.1) (s := T - 6 * ε) (R := T)
          (by linarith) hε (mem_eball_ofReal_iff.1 y.2).le (by linarith)
        have hy' : y' ∈ closedBall b T := by
          rw [mem_closedBall, dist_comm]; linarith
        obtain ⟨x, hx, hxy⟩ := h.dense y' hy'
        have h1 := h.distortion.dist_le ha hx
        have h2 := dist_triangle4 (f a) b y' (f x)
        have h3 := h.dist_base
        rw [dist_comm y' (f x)] at h2
        refine ⟨⟨x, by linarith⟩, ?_⟩
        rw [EBall.dist_eq]
        show dist y.1 (f x) ≤ 8 * ε
        linarith [dist_triangle y.1 y' (f x), dist_comm y.1 y', dist_comm y' (f x)])
      (x₀ := EBall.center a hT) (y₀ := EBall.center b hT) ⟨a, hZa⟩
      (by
        rw [EBall.dist_eq, EBall.dist_eq]
        show dist a a + dist b (f a) ≤ 8 * ε
        rw [dist_self, dist_comm]
        linarith [h.dist_base])
    exact this.trans (ENNReal.ofReal_le_ofReal (by linarith))

end RicciGeometry
