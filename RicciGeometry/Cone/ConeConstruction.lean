module

public import RicciGeometry.Cone.Basic
public import Mathlib.Analysis.Normed.Affine.Convex
public import RicciGeometry.GromovHausdorff.PointedBridge

/-!
# The cone over the space of directions (lecture notes, pp. 127–128)

Lecture notes, §18.6, Step 2 (pp. 127–128): in the limit space `X`, with `W` the unit-speed
minimizing geodesics from the base point `x` and `α(γ₁, γ₂) = arccos((2 − d²(γ₁(1), γ₂(1)))/2)`,
the identity (!!) `d²(γ₁(s₁), γ₂(s₂)) = s₁² + s₂² − 2 s₁ s₂ cos α(γ₁, γ₂)` shows that `α` is a
metric on `W̃ = W/{α = 0}` and that `(γ, s) ↦ γ(s)` induces an isometry
`B_1^{C(W̃)}(w*) ≅ B_1(x)`.

This file carries out that construction for a metric space `Y` with a base point `o`, in the
following form (no curves are needed):

* `IsConeLimitData o` — the two properties of the limit space used on pp. 127–128:
  `Y` is geodesic; the comparison cosine `cosAngle o b z` (cosine of the comparison angle at `o`)
  is constant along segments from `o` inside the punctured unit ball (Lemma 18.10 in the limit);
  every point of the punctured unit ball lies on a segment from `o` to a point at distance `1`
  (Step 1, from (37) in the limit).
* The cross-section is the sphere of radius `1/2` (`ConeSection o`; each direction has exactly
  one point there), with the angle metric `arccos (cosAngle o z w)`; its triangle inequality is the
  argument "(!!) … thus `α` is actually a metric" (planar development, `exists_coneDistFormula`).
* `exists_isometryEquiv_coneBall` — `B_1(o) ≃ᵢ B_1(tip) ⊂ C(Z)` sending `o` to the tip, with
  `diam Z ≤ π`; `pghEDist_eball_cone_eq_zero` — the pointed GH distance of the two balls is `0`.
-/

@[expose] public section

noncomputable section

open Set Metric Real
open scoped NNReal ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

/-! ### A planar development -/

/-- For `0 ≤ α, β` with `0 < α + β < π` and `r > 0` there is `s ∈ (0, r]` with
`d((r, 0), (s, α)) + d((s, α), (r, α + β)) = d((r, 0), (r, α + β))` in the plane. -/
theorem exists_coneDistFormula {r α β : ℝ} (hr : 0 < r) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ0 : 0 < α + β) (hαβ : α + β < π) :
    ∃ s, 0 < s ∧ s ≤ r ∧
      coneDistFormula r s α + coneDistFormula s r β = coneDistFormula r r (α + β) := by
  have hαp : α < π := by linarith
  have hβp : β < π := by linarith
  have sα : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα hαp.le
  have sβ : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ hβp.le
  have hS : 0 < Real.sin α + Real.sin β := by
    rcases hα.eq_or_lt with h | h
    · subst h
      have := Real.sin_pos_of_pos_of_lt_pi (by linarith) hβp
      linarith
    · have := Real.sin_pos_of_pos_of_lt_pi h hαp
      linarith
  have hsab : 0 < Real.sin (α + β) := Real.sin_pos_of_pos_of_lt_pi hαβ0 hαβ
  set S := Real.sin α + Real.sin β with hSdef
  refine ⟨r * Real.sin (α + β) / S, by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ hS, Real.sin_add]
    have := Real.cos_le_one α
    have := Real.cos_le_one β
    nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one β) sα,
      mul_le_mul_of_nonneg_left (Real.cos_le_one α) sβ]
  · set s := r * Real.sin (α + β) / S with hs
    have hmem : conePlanar s α ∈ segment ℝ (conePlanar r 0) (conePlanar r (α + β)) := by
      refine ⟨Real.sin β / S, Real.sin α / S, div_nonneg sβ hS.le, div_nonneg sα hS.le, ?_, ?_⟩
      · rw [← add_div, add_comm, div_self hS.ne']
      · apply Complex.ext
        · simp only [conePlanar, Complex.add_re, Complex.real_smul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Real.cos_zero, mul_one, hs]
          field_simp
          rw [Real.sin_add, Real.cos_add]
          linear_combination (-Real.sin β) * Real.sin_sq_add_cos_sq α
        · simp only [conePlanar, Complex.add_im, Complex.real_smul, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Real.sin_zero, mul_zero, hs]
          field_simp
          ring
    have h := dist_add_dist_of_mem_segment hmem
    rw [dist_conePlanar, dist_conePlanar, dist_conePlanar, zero_sub, coneDistFormula_neg,
      zero_sub, coneDistFormula_neg, show α - (α + β) = -β by ring, coneDistFormula_neg] at h
    exact h

/-! ### The comparison cosine at a base point -/

section Cosine

variable {Y : Type u} [MetricSpace Y]

/-- The cosine of the comparison angle at `o` of the triangle `o, a, b`:
`(d(o,a)² + d(o,b)² − d(a,b)²)/(2 d(o,a) d(o,b))`. -/
def cosAngle (o a b : Y) : ℝ :=
  (dist o a ^ 2 + dist o b ^ 2 - dist a b ^ 2) / (2 * dist o a * dist o b)

theorem cosAngle_comm (o a b : Y) : cosAngle o a b = cosAngle o b a := by
  unfold cosAngle
  rw [dist_comm a b]
  congr 1 <;> ring

theorem dist_sq_eq_cosAngle {o a b : Y} (ha : 0 < dist o a) (hb : 0 < dist o b) :
    dist a b ^ 2 = dist o a ^ 2 + dist o b ^ 2 - 2 * dist o a * dist o b * cosAngle o a b := by
  unfold cosAngle
  field_simp
  ring

theorem dist_eq_sqrt_cosAngle {o a b : Y} (ha : 0 < dist o a) (hb : 0 < dist o b) :
    dist a b = √(dist o a ^ 2 + dist o b ^ 2 - 2 * dist o a * dist o b * cosAngle o a b) := by
  rw [← dist_sq_eq_cosAngle ha hb, Real.sqrt_sq dist_nonneg]

theorem cosAngle_le_one {o a b : Y} (ha : 0 < dist o a) (hb : 0 < dist o b) :
    cosAngle o a b ≤ 1 := by
  unfold cosAngle
  rw [div_le_one (by positivity)]
  have h := abs_dist_sub_le a b o
  rw [dist_comm a o, dist_comm b o] at h
  obtain ⟨h1, h2⟩ := abs_le.1 h
  nlinarith [dist_nonneg (x := a) (y := b)]

theorem neg_one_le_cosAngle {o a b : Y} (ha : 0 < dist o a) (hb : 0 < dist o b) :
    -1 ≤ cosAngle o a b := by
  unfold cosAngle
  rw [le_div_iff₀ (by positivity)]
  have h := dist_triangle a o b
  rw [dist_comm a o] at h
  nlinarith [dist_nonneg (x := a) (y := b)]

theorem cosAngle_eq_one_of_aligned {o a b : Y} (ha : 0 < dist o a) (hb : 0 < dist o b)
    (h : dist o a + dist a b = dist o b) : cosAngle o a b = 1 := by
  unfold cosAngle
  rw [div_eq_one_iff_eq (by positivity)]
  have : dist a b = dist o b - dist o a := by linarith
  rw [this]
  ring

theorem dist_eq_abs_of_cosAngle_eq_one {o a b : Y} (ha : 0 < dist o a) (hb : 0 < dist o b)
    (h : cosAngle o a b = 1) : dist a b = |dist o a - dist o b| := by
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_eq_cosAngle ha hb, h, ← Real.sqrt_sq_eq_abs]
  congr 1
  ring

end Cosine

/-! ### The hypotheses on the limit space -/

section Data

variable {Y : Type u} [MetricSpace Y]

/-- The punctured open unit ball at `o`: `0 < d(o, a) < 1`. -/
def PuncturedUnit (o a : Y) : Prop := 0 < dist o a ∧ dist o a < 1

/-- **The properties of the limit space used on pp. 127–128.** `Y` is geodesic; the comparison
cosine at `o` is constant along segments from `o` in the punctured unit ball (the limit form of
Lemma 18.10); every point of the punctured unit ball lies on a segment from `o` to a point at
distance `1` (the limit form of (37), Step 1). -/
structure IsConeLimitData (o : Y) : Prop where
  geodesic : IsGeodesicSpace Y
  cos_eq : ∀ a b c : Y, PuncturedUnit o a → PuncturedUnit o b → PuncturedUnit o c →
    dist o a + dist a c = dist o c → cosAngle o b a = cosAngle o b c
  extend : ∀ a : Y, PuncturedUnit o a → ∃ w : Y, dist o w = 1 ∧ dist o a + dist a w = 1

variable {o : Y}

theorem exists_mem_segment (hY : IsGeodesicSpace Y) (x y : Y) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ dist x y) : ∃ z, dist x z = t ∧ dist z y = dist x y - t := by
  obtain ⟨γ, h0, h1, hγ⟩ := hY x y
  refine ⟨γ t, ?_, ?_⟩
  · have := hγ 0 ⟨le_rfl, dist_nonneg⟩ t ⟨ht0, ht⟩
    rw [h0] at this
    rw [this, zero_sub, abs_neg, abs_of_nonneg ht0]
  · have := hγ t ⟨ht0, ht⟩ (dist x y) ⟨dist_nonneg, le_rfl⟩
    rw [h1] at this
    rw [this, abs_of_nonpos (by linarith)]
    ring

/-- **Radial points.** Every direction of the punctured unit ball is realized at every radius
`t ∈ (0, 1)`. -/
theorem IsConeLimitData.exists_radial (H : IsConeLimitData o) {a : Y} (ha : PuncturedUnit o a)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ b, PuncturedUnit o b ∧ dist o b = t ∧ cosAngle o a b = 1 := by
  obtain ⟨w, hw1, hw⟩ := H.extend a ha
  rcases le_or_gt t (dist o a) with hts | hts
  · obtain ⟨z, hz1, hz2⟩ := exists_mem_segment H.geodesic o a ht0.le hts
    refine ⟨z, ⟨by linarith, by linarith⟩, hz1, ?_⟩
    rw [cosAngle_comm]
    exact cosAngle_eq_one_of_aligned (by linarith) ha.1 (by linarith)
  · have haw : dist a w = 1 - dist o a := by linarith
    obtain ⟨z, hz1, hz2⟩ := exists_mem_segment H.geodesic a w (t := t - dist o a)
      (by linarith) (by linarith)
    have hoz1 : dist o z ≤ t := by linarith [dist_triangle o a z]
    have hoz2 : t ≤ dist o z := by linarith [dist_triangle o z w]
    have hoz : dist o z = t := le_antisymm hoz1 hoz2
    refine ⟨z, ⟨by linarith, by linarith⟩, hoz, ?_⟩
    exact cosAngle_eq_one_of_aligned ha.1 (by linarith) (by linarith)

/-- Points in the same direction (`cosAngle = 1`) have the same comparison cosines. -/
theorem IsConeLimitData.cosAngle_congr (H : IsConeLimitData o) {a a' b : Y}
    (ha : PuncturedUnit o a) (ha' : PuncturedUnit o a') (hb : PuncturedUnit o b)
    (h : cosAngle o a a' = 1) : cosAngle o b a = cosAngle o b a' := by
  have hd := dist_eq_abs_of_cosAngle_eq_one ha.1 ha'.1 h
  rcases le_total (dist o a) (dist o a') with hle | hle
  · rw [abs_of_nonpos (by linarith)] at hd
    exact H.cos_eq a b a' ha hb ha' (by linarith)
  · rw [abs_of_nonneg (by linarith), dist_comm] at hd
    exact (H.cos_eq a' b a ha' hb ha (by linarith)).symm

end Data

/-! ### The cross-section -/

/-- The cross-section: the sphere of radius `1/2` about `o`. -/
@[ext]
structure ConeSection {Y : Type u} [MetricSpace Y] (o : Y) : Type u where
  /-- The point of `Y`. -/
  pt : Y
  dist_eq : dist o pt = 1 / 2

namespace ConeSection

variable {Y : Type u} [MetricSpace Y] {o : Y}

theorem puncturedUnit (z : ConeSection o) : PuncturedUnit o z.pt := by
  have := z.dist_eq; constructor <;> linarith

/-- The angle `arccos (cosAngle o z w)` between two points of the cross-section. -/
def angle (z w : ConeSection o) : ℝ := Real.arccos (cosAngle o z.pt w.pt)

theorem cos_angle (z w : ConeSection o) : Real.cos (angle z w) = cosAngle o z.pt w.pt :=
  Real.cos_arccos (neg_one_le_cosAngle (puncturedUnit z).1 (puncturedUnit w).1)
    (cosAngle_le_one (puncturedUnit z).1 (puncturedUnit w).1)

theorem angle_comm (z w : ConeSection o) : angle z w = angle w z := by
  rw [angle, angle, cosAngle_comm]

theorem cosAngle_self (z : ConeSection o) : cosAngle o z.pt z.pt = 1 :=
  cosAngle_eq_one_of_aligned (puncturedUnit z).1 (puncturedUnit z).1 (by simp)

theorem angle_self (z : ConeSection o) : angle z z = 0 := by
  rw [angle, cosAngle_self, Real.arccos_one]

theorem eq_of_cosAngle_eq_one {z w : ConeSection o} (h : cosAngle o z.pt w.pt = 1) : z = w := by
  have hd := dist_eq_abs_of_cosAngle_eq_one (puncturedUnit z).1 (puncturedUnit w).1 h
  rw [z.dist_eq, w.dist_eq, sub_self, abs_zero] at hd
  exact ConeSection.ext (dist_eq_zero.1 hd)

theorem angle_triangle (H : IsConeLimitData o) (z₁ z₂ z₃ : ConeSection o) :
    angle z₁ z₃ ≤ angle z₁ z₂ + angle z₂ z₃ := by
  set α := angle z₁ z₂
  set β := angle z₂ z₃
  have hα : 0 ≤ α := Real.arccos_nonneg _
  have hβ : 0 ≤ β := Real.arccos_nonneg _
  rcases le_or_gt π (α + β) with hπ | hπ
  · exact (Real.arccos_le_pi _).trans hπ
  rcases (add_nonneg hα hβ).eq_or_lt with h0 | h0
  · -- both angles vanish
    have hα0 : α = 0 := by linarith
    have hβ0 : β = 0 := by linarith
    have c12 : cosAngle o z₁.pt z₂.pt = 1 := Real.arccos_eq_zero.1 hα0 |>.antisymm' (cosAngle_le_one
      (puncturedUnit z₁).1 (puncturedUnit z₂).1)
    have c23 : cosAngle o z₂.pt z₃.pt = 1 := Real.arccos_eq_zero.1 hβ0 |>.antisymm' (cosAngle_le_one
      (puncturedUnit z₂).1 (puncturedUnit z₃).1)
    have e12 := eq_of_cosAngle_eq_one c12
    have e23 := eq_of_cosAngle_eq_one c23
    subst e12 e23
    rw [angle_self]
    exact add_nonneg hα hβ
  -- the planar development
  obtain ⟨s, hs0, hsr, hplanar⟩ := exists_coneDistFormula (r := 1 / 2) (by norm_num) hα hβ h0 hπ
  obtain ⟨b, hb, hob, hcb⟩ := H.exists_radial (puncturedUnit z₂) hs0 (by linarith)
  have p₁ := puncturedUnit z₁
  have p₂ := puncturedUnit z₂
  have p₃ := puncturedUnit z₃
  have c1b : cosAngle o z₁.pt b = Real.cos α := by
    rw [cos_angle, H.cosAngle_congr p₂ hb p₁ hcb]
  have cb3 : cosAngle o b z₃.pt = Real.cos β := by
    rw [cos_angle, cosAngle_comm, ← H.cosAngle_congr p₂ hb p₃ hcb, cosAngle_comm]
  have d1b : dist z₁.pt b = coneDistFormula (1 / 2) s α := by
    rw [dist_eq_sqrt_cosAngle p₁.1 hb.1, c1b, z₁.dist_eq, hob, coneDistFormula]
  have db3 : dist b z₃.pt = coneDistFormula s (1 / 2) β := by
    rw [dist_eq_sqrt_cosAngle hb.1 p₃.1, cb3, z₃.dist_eq, hob, coneDistFormula]
  have d13 : dist z₁.pt z₃.pt = coneDistFormula (1 / 2) (1 / 2) (angle z₁ z₃) := by
    rw [dist_eq_sqrt_cosAngle p₁.1 p₃.1, ← cos_angle, z₁.dist_eq, z₃.dist_eq, coneDistFormula]
  have htri := dist_triangle z₁.pt b z₃.pt
  rw [d1b, db3, hplanar, d13] at htri
  -- `√(1/2 − cos θ/2) ≤ √(1/2 − cos(α+β)/2)` gives `cos(α + β) ≤ cos θ`
  have hcos : Real.cos (α + β) ≤ Real.cos (angle z₁ z₃) := by
    unfold coneDistFormula at htri
    have harg : 0 ≤ (1 / 2 : ℝ) ^ 2 + (1 / 2) ^ 2 - 2 * (1 / 2) * (1 / 2) * Real.cos (α + β) := by
      nlinarith [Real.cos_le_one (α + β)]
    have := (Real.sqrt_le_sqrt_iff harg).1 htri
    linarith
  refine le_of_not_gt fun hlt ↦ ?_
  have := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le
    (show angle z₁ z₃ ≤ π from Real.arccos_le_pi _) hlt
  linarith

/-- The angle metric on the cross-section (a metric under `IsConeLimitData`). -/
@[instance_reducible]
def metric (H : IsConeLimitData o) : MetricSpace (ConeSection o) where
  dist := angle
  dist_self := angle_self
  dist_comm := angle_comm
  dist_triangle := angle_triangle H
  eq_of_dist_eq_zero := by
    intro z w h
    apply eq_of_cosAngle_eq_one
    exact (Real.arccos_eq_zero.1 h).antisymm' (cosAngle_le_one (puncturedUnit z).1
      (puncturedUnit w).1)

end ConeSection

/-! ### The isometry of the unit balls -/

section Isometry

variable {Y : Type u} [MetricSpace Y] {o : Y}

open MetricCone

/-- The direction of a point of the punctured unit ball: its point on the cross-section. -/
theorem IsConeLimitData.exists_dir (H : IsConeLimitData o) {a : Y} (ha : PuncturedUnit o a) :
    ∃ z : ConeSection o, cosAngle o a z.pt = 1 := by
  obtain ⟨b, -, hb, hab⟩ := H.exists_radial ha (t := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨⟨b, hb⟩, hab⟩

/-- **The isometry `B_1(o) ≅ B_1(tip)`** (p. 128): under `IsConeLimitData o`, the cross-section `Z`
(the sphere of radius `1/2` with the angle metric) has diameter `≤ π`, and the open unit ball at
`o` is isometric to the open unit ball at the tip of `C(Z)`, by an isometry sending `o` to the
tip. -/
theorem exists_isometryEquiv_coneBall (H : IsConeLimitData o) :
    ∃ (Z : Type u) (_ : MetricSpace Z), Metric.ediam (univ : Set Z) ≤ ENNReal.ofReal π ∧
      ∃ e : EBall o 1 ≃ᵢ EBall (tip : MetricCone Z) 1,
        e (EBall.center o one_pos) = EBall.center _ one_pos := by
  classical
  let _ : MetricSpace (ConeSection o) := ConeSection.metric H
  refine ⟨ConeSection o, ConeSection.metric H, ?_, ?_⟩
  · refine Metric.ediam_le fun z _ w _ ↦ ?_
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (Real.arccos_le_pi _)
  have hdist : ∀ z w : ConeSection o, dist z w = Real.arccos (cosAngle o z.pt w.pt) :=
    fun _ _ ↦ rfl
  -- the direction map
  let dir : ∀ a : Y, PuncturedUnit o a → ConeSection o := fun a ha ↦
    Classical.choose (H.exists_dir ha)
  have hdir : ∀ a (ha : PuncturedUnit o a), cosAngle o a (dir a ha).pt = 1 := fun a ha ↦
    Classical.choose_spec (H.exists_dir ha)
  have hdirp : ∀ a (ha : PuncturedUnit o a), PuncturedUnit o (dir a ha).pt := fun a ha ↦
    ConeSection.puncturedUnit _
  -- comparison cosines of directions
  have hcos : ∀ a b (ha : PuncturedUnit o a) (hb : PuncturedUnit o b),
      cosAngle o (dir a ha).pt (dir b hb).pt = cosAngle o a b := by
    intro a b ha hb
    rw [cosAngle_comm, ← H.cosAngle_congr ha (hdirp a ha) (hdirp b hb) (hdir a ha), cosAngle_comm,
      ← H.cosAngle_congr hb (hdirp b hb) ha (hdir b hb)]
  have hmem : ∀ a : EBall o 1, dist o a.1 < 1 := fun a ↦ mem_eball_ofReal_iff.1 a.2
  have hPU : ∀ a : EBall o 1, ¬ PuncturedUnit o a.1 → a.1 = o := fun a h ↦ by
    have : dist o a.1 = 0 := by
      by_contra h'
      exact h ⟨lt_of_le_of_ne dist_nonneg (Ne.symm h'), hmem a⟩
    exact (dist_eq_zero.1 this).symm
  let rad : EBall o 1 → ℝ≥0 := fun a ↦ ⟨dist o a.1, dist_nonneg⟩
  have hball : ∀ (a : EBall o 1) (z : ConeSection o),
      mk (rad a) z ∈ eball (tip : MetricCone (ConeSection o)) (ENNReal.ofReal 1) := fun a z ↦ by
    rw [mem_eball_ofReal_iff, dist_tip_mk]; exact hmem a
  have htip : (tip : MetricCone (ConeSection o)) ∈ eball tip (ENNReal.ofReal 1) := by
    rw [mem_eball_ofReal_iff, dist_self]; norm_num
  let Ψ : EBall o 1 → EBall (tip : MetricCone (ConeSection o)) 1 := fun a ↦
    if ha : PuncturedUnit o a.1 then ⟨mk (rad a) (dir a.1 ha), hball a _⟩ else ⟨tip, htip⟩
  have hΨp : ∀ a (ha : PuncturedUnit o a.1), (Ψ a).1 = mk (rad a) (dir a.1 ha) := fun a ha ↦ by
    rw [show Ψ a = ⟨mk (rad a) (dir a.1 ha), hball a _⟩ from dite_eq_left_of_eq_true (eq_true ha)]
  have hΨn : ∀ a, ¬ PuncturedUnit o a.1 → (Ψ a).1 = tip := fun a ha ↦ by
    rw [show Ψ a = ⟨tip, htip⟩ from dite_eq_right_of_eq_false (eq_false ha)]
  have hΨ : Isometry Ψ := by
    refine Isometry.of_dist_eq fun a b ↦ ?_
    rw [EBall.dist_eq, EBall.dist_eq]
    by_cases ha : PuncturedUnit o a.1 <;> by_cases hb : PuncturedUnit o b.1
    · rw [hΨp a ha, hΨp b hb, dist_mk_mk, min_eq_left ((hdist _ _).symm ▸ Real.arccos_le_pi _),
        hdist, Real.cos_arccos (neg_one_le_cosAngle (hdirp _ ha).1 (hdirp _ hb).1)
          (cosAngle_le_one (hdirp _ ha).1 (hdirp _ hb).1), hcos _ _ ha hb,
        dist_eq_sqrt_cosAngle ha.1 hb.1]
      rfl
    · rw [hΨp a ha, hΨn b hb, dist_mk_tip, hPU b hb, dist_comm]; rfl
    · rw [hΨn a ha, hΨp b hb, dist_tip_mk, hPU a ha]; rfl
    · rw [hΨn a ha, hΨn b hb, dist_self, hPU a ha, hPU b hb, dist_self]
  have hsurj : Function.Surjective Ψ := by
    rintro ⟨c, hc⟩
    have hc1 : dist (tip : MetricCone (ConeSection o)) c < 1 := mem_eball_ofReal_iff.1 hc
    have hcenter : Ψ (EBall.center o one_pos) = ⟨tip, htip⟩ := by
      have : ¬ PuncturedUnit o (EBall.center o one_pos : EBall o 1).1 := fun h ↦ by
        have := h.1; simp [EBall.center] at this
      exact Subtype.ext (hΨn _ this)
    rcases eq_tip_or_exists_mk c with rfl | ⟨t, z, rfl⟩
    · exact ⟨_, hcenter⟩
    rw [dist_tip_mk] at hc1
    rcases eq_or_ne t 0 with ht | ht
    · subst ht
      refine ⟨EBall.center o one_pos, ?_⟩
      rw [hcenter]
      exact Subtype.ext (mk_zero z).symm
    obtain ⟨b, hb, hob, hzb⟩ := H.exists_radial (ConeSection.puncturedUnit z) (t := t)
      (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)) hc1
    have hbB : b ∈ eball o (ENNReal.ofReal 1) := by rw [mem_eball_ofReal_iff, hob]; exact hc1
    refine ⟨⟨b, hbB⟩, ?_⟩
    apply Subtype.ext
    rw [hΨp ⟨b, hbB⟩ hb]
    have hrad : rad ⟨b, hbB⟩ = t := NNReal.eq hob
    have hdz : dir b hb = z := by
      apply ConeSection.eq_of_cosAngle_eq_one
      rw [cosAngle_comm, ← H.cosAngle_congr hb (hdirp b hb) (ConeSection.puncturedUnit z)
        (hdir b hb)]
      exact hzb
    rw [hrad, hdz]
  let e : EBall o 1 ≃ᵢ EBall (tip : MetricCone (ConeSection o)) 1 :=
    { Equiv.ofBijective Ψ ⟨hΨ.injective, hsurj⟩ with isometry_toFun := hΨ }
  refine ⟨e, ?_⟩
  show Ψ _ = _
  have : ¬ PuncturedUnit o (EBall.center o one_pos : EBall o 1).1 := fun h ↦ by
    have := h.1; simp [EBall.center] at this
  exact Subtype.ext (hΨn _ this)

/-- The pointed GH distance of a pointed metric space to itself is `0`. -/
theorem pghEDist_self {X : Type u} [MetricSpace X] (x : X) : pghEDist X X x x = 0 := by
  refine le_antisymm ?_ bot_le
  refine (pghEDist_le_of_isometry isometry_id isometry_id x x).trans ?_
  simp

/-- **The unit ball of the limit is a cone ball** (pp. 127–128): under `IsConeLimitData o` there is
a metric space `Z` with `diam Z ≤ π` whose cone ball `B_1(z*)` has pointed GH distance `0` from
`B_1(o)`. -/
theorem exists_cone_pghEDist_eq_zero (H : IsConeLimitData o) :
    ∃ (Z : Type u) (_ : MetricSpace Z), Metric.ediam (univ : Set Z) ≤ ENNReal.ofReal π ∧
      pghEDist (EBall o 1) (EBall (tip : MetricCone Z) 1) (EBall.center o one_pos)
        (EBall.center _ one_pos) = 0 := by
  obtain ⟨Z, _, hdiam, e, he⟩ := exists_isometryEquiv_coneBall H
  refine ⟨Z, inferInstance, hdiam, ?_⟩
  have := pghEDist_congr e (IsometryEquiv.refl (EBall (tip : MetricCone Z) 1))
    (EBall.center o one_pos) (EBall.center _ one_pos)
  rw [he] at this
  exact this.symm.trans (pghEDist_self _)

end Isometry

end RicciGeometry
