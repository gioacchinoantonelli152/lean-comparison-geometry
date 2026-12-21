module

public import RicciGeometry.GromovHausdorff.PointedBridge

/-!
# From the pointed GH distance of open balls to closed-ball approximations

Converse of `RicciGeometry.pghEDist_eball_le_of_ghClose`: if the pointed Gromov–Hausdorff distance
(`RicciGeometry.pghEDist`) of the open balls `(B_R(a), a)` and `(B_R(b), b)` is
`< δ`, and the target has approximate segments, then for every `0 ≤ S < R` there is a pointed
`8δ`-approximation `B̄_S(a) → B̄_S(b)` in the closed-ball convention of the intermediate-curvature
source (`IntermediateCurvature.IsPointedApprox`: exact base point, maps into the closed ball,
distortion and density `≤ 8δ`).

* `isPointedApprox_of_corr` — the metric core: a correspondence map `g` between the open balls
  with additive errors `2δ` gives the approximation after a retraction onto `B̄_S(b)` along
  approximate segments;
* `exists_corr_of_isometry` — the correspondence from a common ambient pseudometric space;
* **`exists_isPointedApprox_of_pghEDist_lt`**, `exists_ghClose_of_pghEDist_lt`.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped ENNReal

universe u v w

namespace RicciGeometry

open IntermediateCurvature

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

/-- **Retraction onto `B̄_S(b)`** along approximate segments: `ρ` fixes `B̄_S(b)` and moves a
point at distance `≤ S + c` from `b` by at most `c + η`. -/
theorem exists_retraction (hY : HasApproxSegments Y) (b : Y) {S η : ℝ} (hS : 0 ≤ S)
    (hη : 0 < η) :
    ∃ ρ : Y → Y, (∀ y, dist b y ≤ S → ρ y = y) ∧ (∀ y, dist b (ρ y) ≤ S) ∧
      ∀ y c, 0 ≤ c → dist b y ≤ S + c → dist (ρ y) y ≤ c + η := by
  classical
  have hz : ∀ y : Y, ¬ dist b y ≤ S →
      ∃ z, dist b z ≤ S ∧ dist z y ≤ dist b y - S + η := fun y hy ↦
    hY b y S hS (le_of_lt (not_le.1 hy)) η hη
  refine ⟨fun y ↦ if hy : dist b y ≤ S then y else (hz y hy).choose, fun y hy ↦ by simp [hy],
    fun y ↦ ?_, fun y c hc hyc ↦ ?_⟩
  · by_cases hy : dist b y ≤ S
    · simp [hy]
    · simpa [hy] using (hz y hy).choose_spec.1
  · by_cases hy : dist b y ≤ S
    · simp only [hy, dite_true, dist_self]; linarith
    · simp only [hy, dite_false]
      linarith [(hz y hy).choose_spec.2]

/-- **Metric core.** A map `g` with `g a = b` which, on `B_R(a)`, has additive distortion `≤ 2δ`,
moves distances to the base point by `≤ 2δ`, and is `2δ`-dense in `B_R(b)` with control of the
distance to `a`, gives a pointed `8δ`-approximation of `B̄_S(a)` by `B̄_S(b)` for `0 ≤ S < R`. -/
theorem isPointedApprox_of_corr (hY : HasApproxSegments Y) {a : X} {b : Y} {R S δ : ℝ}
    (hδ : 0 < δ) (hS : 0 ≤ S) (hSR : S < R) {g : X → Y} (hga : g a = b)
    (hdist : ∀ x ∈ ball a R, ∀ x' ∈ ball a R, |dist (g x) (g x') - dist x x'| ≤ 2 * δ)
    (hbase : ∀ x ∈ ball a R, dist b (g x) ≤ dist a x + 2 * δ)
    (hdense : ∀ y ∈ ball b R, ∃ x ∈ ball a R, dist a x ≤ dist b y + 2 * δ ∧
      dist (g x) y ≤ 2 * δ) :
    ∃ f : X → Y, IsPointedApprox f a b S (8 * δ) := by
  obtain ⟨ρ, hρfix, hρin, hρmove⟩ := exists_retraction hY b hS hδ
  have hsub : closedBall a S ⊆ ball a R := closedBall_subset_ball hSR
  have hmove : ∀ x ∈ closedBall a S, dist (ρ (g x)) (g x) ≤ 3 * δ := fun x hx ↦ by
    have h1 := hbase x (hsub hx)
    rw [mem_closedBall, dist_comm] at hx
    have := hρmove (g x) (2 * δ) (by linarith) (by linarith)
    linarith
  refine ⟨fun x ↦ ρ (g x), ⟨fun x _ ↦ ?_, ?_, fun x hx x' hx' ↦ ?_, fun y hy ↦ ?_⟩⟩
  · rw [mem_closedBall, dist_comm]; exact hρin _
  · simp only [hga]; exact hρfix b (by rw [dist_self]; exact hS)
  · have h1 := hdist x (hsub hx) x' (hsub hx')
    have h2 := hmove x hx
    have h3 := hmove x' hx'
    have h4 := dist_triangle4 (ρ (g x)) (g x) (g x') (ρ (g x'))
    have h5 := dist_triangle4 (g x) (ρ (g x)) (ρ (g x')) (g x')
    have h6 := dist_comm (ρ (g x')) (g x')
    have h7 := dist_comm (g x) (ρ (g x))
    rw [abs_le] at h1 ⊢
    constructor <;> linarith
  · rw [mem_closedBall, dist_comm] at hy
    by_cases hsmall : S < 5 * δ
    · refine ⟨a, mem_closedBall_self hS, ?_⟩
      simp only [hga, hρfix b (by rw [dist_self]; exact hS)]
      linarith
    · push Not at hsmall
      obtain ⟨y', hy'1, hy'2⟩ := exists_inward hY (b := b) (y := y) (s := S - 5 * δ) (R := S)
        (by linarith) hδ hy (by linarith)
      obtain ⟨x, hxR, hx1, hx2⟩ := hdense y' (mem_ball'.2 (by linarith))
      have hxS : x ∈ closedBall a S := by rw [mem_closedBall, dist_comm]; linarith
      refine ⟨x, hxS, ?_⟩
      have hgx : dist b (g x) ≤ S := by linarith [hbase x hxR]
      rw [hρfix (g x) hgx]
      linarith [dist_triangle (g x) y' y]

/-- **The correspondence from a common ambient space.** Isometric embeddings `ι, κ` of the open
balls `B_R(a)`, `B_R(b)` into a pseudometric space `W` with every point of either ball `δ`-close
to a point of the other and the centers `δ`-close give a map `g` as in
`isPointedApprox_of_corr`. -/
theorem exists_corr_of_isometry {W : Type w} [PseudoMetricSpace W] {a : X} {b : Y} {R δ : ℝ}
    (hR : 0 < R) {ι : EBall a R → W} {κ : EBall b R → W} (hι : Isometry ι) (hκ : Isometry κ)
    (hxy : ∀ x, ∃ y, dist (ι x) (κ y) < δ) (hyx : ∀ y, ∃ x, dist (ι x) (κ y) < δ)
    (h0 : dist (ι (EBall.center a hR)) (κ (EBall.center b hR)) < δ) :
    ∃ g : X → Y, g a = b ∧
      (∀ x ∈ ball a R, ∀ x' ∈ ball a R, |dist (g x) (g x') - dist x x'| ≤ 2 * δ) ∧
      (∀ x ∈ ball a R, dist b (g x) ≤ dist a x + 2 * δ) ∧
      (∀ y ∈ ball b R, ∃ x ∈ ball a R, dist a x ≤ dist b y + 2 * δ ∧
        dist (g x) y ≤ 2 * δ) := by
  classical
  have hmemX : ∀ x : X, x ∈ ball a R → x ∈ eball a (ENNReal.ofReal R) := fun x hx ↦ by
    rw [mem_eball_ofReal_iff, dist_comm]; exact mem_ball.1 hx
  have hmemY : ∀ y : Y, y ∈ ball b R → y ∈ eball b (ENNReal.ofReal R) := fun y hy ↦ by
    rw [mem_eball_ofReal_iff, dist_comm]; exact mem_ball.1 hy
  have hι' : ∀ x x' : EBall a R, dist (ι x) (ι x') = dist x.1 x'.1 := fun x x' ↦ by
    rw [hι.dist_eq, EBall.dist_eq]
  have hκ' : ∀ y y' : EBall b R, dist (κ y) (κ y') = dist y.1 y'.1 := fun y y' ↦ by
    rw [hκ.dist_eq, EBall.dist_eq]
  let g : X → Y := fun x ↦
    if hx : x ∈ eball a (ENNReal.ofReal R) then
      (if x = a then b else ((hxy ⟨x, hx⟩).choose : EBall b R).1)
    else b
  have hg : ∀ (x : X) (hx : x ∈ eball a (ENNReal.ofReal R)),
      ∃ y : EBall b R, y.1 = g x ∧ dist (ι ⟨x, hx⟩) (κ y) < δ := by
    intro x hx
    by_cases hxa : x = a
    · have hc : (⟨x, hx⟩ : EBall a R) = EBall.center a hR := Subtype.ext hxa
      refine ⟨EBall.center b hR, ?_, by rw [hc]; exact h0⟩
      show b = g x
      simp only [g]
      split_ifs
      rfl
    · refine ⟨(hxy ⟨x, hx⟩).choose, ?_, (hxy ⟨x, hx⟩).choose_spec⟩
      show _ = g x
      simp only [g]
      split_ifs
      rfl
  have hca : (⟨a, hmemX a (mem_ball_self hR)⟩ : EBall a R) = EBall.center a hR := rfl
  have hcb : (⟨b, hmemY b (mem_ball_self hR)⟩ : EBall b R) = EBall.center b hR := rfl
  refine ⟨g, by
    have := hmemX a (mem_ball_self hR)
    simp only [g]
    split_ifs
    rfl, fun x hx x' hx' ↦ ?_, fun x hx ↦ ?_,
    fun y hy ↦ ?_⟩
  · obtain ⟨y, hy, hd⟩ := hg x (hmemX x hx)
    obtain ⟨y', hy', hd'⟩ := hg x' (hmemX x' hx')
    have e1 := hκ' y y'
    have e2 := hι' ⟨x, hmemX x hx⟩ ⟨x', hmemX x' hx'⟩
    rw [hy, hy'] at e1
    simp only at e2
    have t1 := dist_triangle4 (κ y) (ι ⟨x, hmemX x hx⟩) (ι ⟨x', hmemX x' hx'⟩) (κ y')
    have t2 := dist_triangle4 (ι ⟨x, hmemX x hx⟩) (κ y) (κ y') (ι ⟨x', hmemX x' hx'⟩)
    have c1 := dist_comm (κ y) (ι ⟨x, hmemX x hx⟩)
    have c2 := dist_comm (κ y') (ι ⟨x', hmemX x' hx'⟩)
    rw [abs_le]
    constructor <;> linarith
  · obtain ⟨y, hy, hd⟩ := hg x (hmemX x hx)
    have e1 := hκ' (EBall.center b hR) y
    have e2 := hι' (EBall.center a hR) ⟨x, hmemX x hx⟩
    rw [hy] at e1
    have t := dist_triangle4 (κ (EBall.center b hR)) (ι (EBall.center a hR))
      (ι ⟨x, hmemX x hx⟩) (κ y)
    have c1 := dist_comm (κ (EBall.center b hR)) (ι (EBall.center a hR))
    change _ = dist b (g x) at e1
    change _ = dist a x at e2
    linarith
  · obtain ⟨x, hx⟩ := hyx ⟨y, hmemY y hy⟩
    have hxR : x.1 ∈ ball a R := by
      rw [mem_ball, dist_comm, ← mem_eball_ofReal_iff]; exact x.2
    refine ⟨x.1, hxR, ?_, ?_⟩
    · have e1 := hκ' (EBall.center b hR) ⟨y, hmemY y hy⟩
      have e2 := hι' (EBall.center a hR) x
      have t := dist_triangle4 (ι (EBall.center a hR)) (κ (EBall.center b hR))
        (κ ⟨y, hmemY y hy⟩) (ι x)
      have c1 := dist_comm (κ ⟨y, hmemY y hy⟩) (ι x)
      change _ = dist b y at e1
      change _ = dist a x.1 at e2
      linarith
    · obtain ⟨y', hy', hd'⟩ := hg x.1 x.2
      have hd'' : dist (ι x) (κ y') < δ := hd'
      have e1 := hκ' y' ⟨y, hmemY y hy⟩
      rw [hy'] at e1
      have t := dist_triangle (κ y') (ι x) (κ ⟨y, hmemY y hy⟩)
      have c1 := dist_comm (κ y') (ι x)
      change _ = dist (g x.1) y at e1
      linarith

/-- **Converse pointed GH bridge.** If `d_pGH((B_R(a), a), (B_R(b), b)) < δ` (open balls,
`RicciGeometry.pghEDist`) and `Y` has approximate segments, then for every `0 ≤ S < R` there is
a pointed `8δ`-approximation `B̄_S(a) → B̄_S(b)` (`IsPointedApprox`: exact base point, maps into
`B̄_S(b)`, distortion and density `≤ 8δ`). -/
theorem exists_isPointedApprox_of_pghEDist_lt (hY : HasApproxSegments Y) {a : X} {b : Y}
    {R S δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hS : 0 ≤ S) (hSR : S < R)
    (h : pghEDist (EBall a R) (EBall b R) (EBall.center a hR) (EBall.center b hR) <
      ENNReal.ofReal δ) :
    ∃ f : X → Y, IsPointedApprox f a b S (8 * δ) := by
  obtain ⟨c, hc⟩ := iInf_lt_iff.1 h
  rw [max_lt_iff] at hc
  obtain ⟨hH, h0⟩ := hc
  let := c.metric
  have hι : Isometry (Sum.inl : EBall a R → EBall a R ⊕ EBall b R) := c.isometry_inl
  have hκ : Isometry (Sum.inr : EBall b R → EBall a R ⊕ EBall b R) := c.isometry_inr
  have hH' : hausdorffEDist (range (Sum.inl : EBall a R → EBall a R ⊕ EBall b R))
      (range (Sum.inr : EBall b R → EBall a R ⊕ EBall b R)) < ENNReal.ofReal δ := hH
  obtain ⟨g, hga, hdist, hbase, hdense⟩ := exists_corr_of_isometry hR hι hκ
    (fun x ↦ by
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_edist_lt_of_hausdorffEDist_lt (mem_range_self x) hH'
      exact ⟨y, edist_lt_ofReal.1 hy⟩)
    (fun y ↦ by
      rw [hausdorffEDist_comm] at hH'
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_edist_lt_of_hausdorffEDist_lt (mem_range_self y) hH'
      exact ⟨x, by rw [dist_comm]; exact edist_lt_ofReal.1 hx⟩)
    (edist_lt_ofReal.1 h0)
  exact isPointedApprox_of_corr hY hδ hS hSR hga hdist hbase hdense

/-- `GHClose` form of `exists_isPointedApprox_of_pghEDist_lt`. -/
theorem exists_ghClose_of_pghEDist_lt (hY : HasApproxSegments Y) {a : X} {b : Y}
    {R S δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hS : 0 ≤ S) (hSR : S < R)
    (h : pghEDist (EBall a R) (EBall b R) (EBall.center a hR) (EBall.center b hR) <
      ENNReal.ofReal δ) :
    ∃ f : X → Y, GHClose f a b S (8 * δ) := by
  obtain ⟨f, hf⟩ := exists_isPointedApprox_of_pghEDist_lt hY hR hδ hS hSR h
  exact ⟨f, ⟨by rw [hf.map_base, dist_self]; positivity, hf.distortion, hf.dense⟩⟩

end RicciGeometry
