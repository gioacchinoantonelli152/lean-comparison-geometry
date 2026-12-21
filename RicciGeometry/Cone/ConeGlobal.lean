module

public import RicciGeometry.Cone.ConeConstruction
public import RicciGeometry.Cone.Rescale

/-!
# The global cone construction (Theorem 18.6, p. 121)

`ConeConstruction.lean` identifies the unit ball of a pointed space satisfying `IsConeLimitData`
with a cone ball (pp. 127–128). For Theorem 18.6 the whole space must be a metric cone. This file
proves the global version:

* `IsConeData o` — the global form of the hypotheses of the cone construction: `Y` geodesic, the
  comparison cosine at `o` is constant along segments from `o` (no radius bound), and every
  segment from `o` extends to every larger radius.
* `IsConeData.exists_isometryEquiv_cone` — under `IsConeData o`, `Y ≃ᵢ C(Z)` with `o ↦` tip and
  `diam Z ≤ π` (`Z` the sphere of radius `1/2` with the angle metric, as on p. 128).
* `isConeData_of_rescaled` — if the unit ball of every rescaling `(Y, R⁻¹ d, o)`, `R > 0`, satisfies
  `IsConeLimitData`, then `IsConeData o` (comparison cosines and alignment are scale invariant).
-/

@[expose] public section

noncomputable section

open Set Metric Real
open scoped NNReal ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature MetricCone

section Global

variable {Y : Type u} [MetricSpace Y] {o : Y}

/-- **Global cone data at `o`**: `Y` geodesic; the comparison cosine at `o` is constant along
segments from `o`; every segment from `o` to `a ≠ o` extends to every radius `T > d(o, a)`. -/
structure IsConeData (o : Y) : Prop where
  geodesic : IsGeodesicSpace Y
  cos_eq : ∀ a b c : Y, 0 < dist o a → 0 < dist o b → 0 < dist o c →
    dist o a + dist a c = dist o c → cosAngle o b a = cosAngle o b c
  extend : ∀ a : Y, 0 < dist o a → ∀ T : ℝ, dist o a < T →
    ∃ w : Y, dist o w = T ∧ dist o a + dist a w = T

namespace IsConeData

theorem toIsConeLimitData (H : IsConeData o) : IsConeLimitData o :=
  ⟨H.geodesic, fun a b c ha hb hc hal ↦ H.cos_eq a b c ha.1 hb.1 hc.1 hal,
    fun a ha ↦ H.extend a ha.1 1 ha.2⟩

/-- Every direction is realized at every radius `t > 0`. -/
theorem exists_radial (H : IsConeData o) {a : Y} (ha : 0 < dist o a) {t : ℝ} (ht0 : 0 < t) :
    ∃ b, dist o b = t ∧ cosAngle o a b = 1 := by
  rcases le_or_gt t (dist o a) with hts | hts
  · obtain ⟨z, hz1, hz2⟩ := exists_mem_segment H.geodesic o a ht0.le hts
    refine ⟨z, hz1, ?_⟩
    rw [cosAngle_comm]
    exact cosAngle_eq_one_of_aligned (by linarith) ha (by linarith)
  · obtain ⟨w, hw1, hw⟩ := H.extend a ha t hts
    exact ⟨w, hw1, cosAngle_eq_one_of_aligned ha (by linarith) (by linarith)⟩

/-- Points in the same direction have the same comparison cosines. -/
theorem cosAngle_congr (H : IsConeData o) {a a' b : Y} (ha : 0 < dist o a) (ha' : 0 < dist o a')
    (hb : 0 < dist o b) (h : cosAngle o a a' = 1) : cosAngle o b a = cosAngle o b a' := by
  have hd := dist_eq_abs_of_cosAngle_eq_one ha ha' h
  rcases le_total (dist o a) (dist o a') with hle | hle
  · rw [abs_of_nonpos (by linarith)] at hd
    exact H.cos_eq a b a' ha hb ha' (by linarith)
  · rw [abs_of_nonneg (by linarith), dist_comm] at hd
    exact (H.cos_eq a' b a ha' hb ha (by linarith)).symm

/-- **The space is a metric cone** (global form of p. 128): under `IsConeData o`, the
cross-section `Z` (the sphere of radius `1/2` with the angle metric) has diameter `≤ π`, and `Y`
is isometric to `C(Z)` by an isometry sending `o` to the tip. -/
theorem exists_isometryEquiv_cone (H : IsConeData o) :
    ∃ (Z : Type u) (_ : MetricSpace Z), Metric.ediam (univ : Set Z) ≤ ENNReal.ofReal π ∧
      ∃ e : Y ≃ᵢ MetricCone Z, e o = tip := by
  classical
  have H₁ := H.toIsConeLimitData
  let _ : MetricSpace (ConeSection o) := ConeSection.metric H₁
  refine ⟨ConeSection o, ConeSection.metric H₁, ?_, ?_⟩
  · refine Metric.ediam_le fun z _ w _ ↦ ?_
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (Real.arccos_le_pi _)
  have hdist : ∀ z w : ConeSection o, dist z w = Real.arccos (cosAngle o z.pt w.pt) :=
    fun _ _ ↦ rfl
  have hex : ∀ a : Y, 0 < dist o a → ∃ z : ConeSection o, cosAngle o a z.pt = 1 := fun a ha ↦ by
    obtain ⟨b, hb, hab⟩ := H.exists_radial ha (t := 1 / 2) (by norm_num)
    exact ⟨⟨b, hb⟩, hab⟩
  let dir : ∀ a : Y, 0 < dist o a → ConeSection o := fun a ha ↦ Classical.choose (hex a ha)
  have hdir : ∀ a (ha : 0 < dist o a), cosAngle o a (dir a ha).pt = 1 := fun a ha ↦
    Classical.choose_spec (hex a ha)
  have hdirp : ∀ a (ha : 0 < dist o a), 0 < dist o (dir a ha).pt := fun a ha ↦
    (ConeSection.puncturedUnit _).1
  have hcos : ∀ a b (ha : 0 < dist o a) (hb : 0 < dist o b),
      cosAngle o (dir a ha).pt (dir b hb).pt = cosAngle o a b := by
    intro a b ha hb
    rw [cosAngle_comm, ← H.cosAngle_congr ha (hdirp a ha) (hdirp b hb) (hdir a ha), cosAngle_comm,
      ← H.cosAngle_congr hb (hdirp b hb) ha (hdir b hb)]
  have hz : ∀ a : Y, ¬ 0 < dist o a → a = o := fun a h ↦ by
    have : dist o a = 0 := le_antisymm (not_lt.1 h) dist_nonneg
    exact (dist_eq_zero.1 this).symm
  let rad : Y → ℝ≥0 := fun a ↦ ⟨dist o a, dist_nonneg⟩
  let Ψ : Y → MetricCone (ConeSection o) := fun a ↦
    if ha : 0 < dist o a then MetricCone.mk (rad a) (dir a ha) else tip
  have hΨp : ∀ a (ha : 0 < dist o a), Ψ a = MetricCone.mk (rad a) (dir a ha) :=
    fun a ha ↦ dite_eq_left_of_eq_true (eq_true ha)
  have hΨn : ∀ a, ¬ 0 < dist o a → Ψ a = tip :=
    fun a ha ↦ dite_eq_right_of_eq_false (eq_false ha)
  have ho : ¬ 0 < dist o o := by simp
  have hΨ : Isometry Ψ := by
    refine Isometry.of_dist_eq fun a b ↦ ?_
    by_cases ha : 0 < dist o a <;> by_cases hb : 0 < dist o b
    · rw [hΨp a ha, hΨp b hb, dist_mk_mk, min_eq_left ((hdist _ _).symm ▸ Real.arccos_le_pi _),
        hdist, Real.cos_arccos (neg_one_le_cosAngle (hdirp _ ha) (hdirp _ hb))
          (cosAngle_le_one (hdirp _ ha) (hdirp _ hb)), hcos _ _ ha hb,
        dist_eq_sqrt_cosAngle ha hb]
      rfl
    · rw [hΨp a ha, hΨn b hb, dist_mk_tip, hz b hb, dist_comm]; rfl
    · rw [hΨn a ha, hΨp b hb, dist_tip_mk, hz a ha]; rfl
    · rw [hΨn a ha, hΨn b hb, dist_self, hz a ha, hz b hb, dist_self]
  have hsurj : Function.Surjective Ψ := by
    intro c
    rcases eq_tip_or_exists_mk c with rfl | ⟨t, z, rfl⟩
    · exact ⟨o, hΨn o ho⟩
    rcases eq_or_ne t 0 with ht | ht
    · subst ht
      exact ⟨o, (hΨn o ho).trans (mk_zero z).symm⟩
    have ht0 : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    obtain ⟨b, hob, hzb⟩ := H.exists_radial (ConeSection.puncturedUnit z).1 ht0
    have hb : 0 < dist o b := by rw [hob]; exact ht0
    refine ⟨b, ?_⟩
    rw [hΨp b hb]
    have hrad : rad b = t := NNReal.eq hob
    have hdz : dir b hb = z := by
      apply ConeSection.eq_of_cosAngle_eq_one
      rw [cosAngle_comm, ← H.cosAngle_congr hb (hdirp b hb) (ConeSection.puncturedUnit z).1
        (hdir b hb)]
      exact hzb
    rw [hrad, hdz]
  let e : Y ≃ᵢ MetricCone (ConeSection o) :=
    { Equiv.ofBijective Ψ ⟨hΨ.injective, hsurj⟩ with isometry_toFun := hΨ }
  exact ⟨e, hΨn o ho⟩

end IsConeData

/-- Comparison cosines are invariant under rescaling. -/
theorem cosAngle_toRescaled {R : ℝ} (hR : 0 < R) (o a b : Y) :
    cosAngle (toRescaled R o) (toRescaled R a) (toRescaled R b) = cosAngle o a b := by
  unfold cosAngle
  rw [dist_toRescaled hR, dist_toRescaled hR, dist_toRescaled hR]
  have hR2 : R⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hR.ne')
  rw [show (R⁻¹ * dist o a) ^ 2 + (R⁻¹ * dist o b) ^ 2 - (R⁻¹ * dist a b) ^ 2 =
      R⁻¹ ^ 2 * (dist o a ^ 2 + dist o b ^ 2 - dist a b ^ 2) by ring,
    show 2 * (R⁻¹ * dist o a) * (R⁻¹ * dist o b) = R⁻¹ ^ 2 * (2 * dist o a * dist o b) by ring,
    mul_div_mul_left _ _ hR2]

theorem puncturedUnit_toRescaled {R : ℝ} (hR : 0 < R) {a : Y} (h0 : 0 < dist o a)
    (h1 : dist o a < R) : PuncturedUnit (toRescaled R o) (toRescaled R a) := by
  rw [PuncturedUnit, dist_toRescaled hR]
  refine ⟨by positivity, ?_⟩
  rw [inv_mul_lt_iff₀ hR, mul_one]
  exact h1

/-- **Global cone data from the rescaled unit balls**: if `Y` is geodesic and the unit ball of
`(Y, R⁻¹ d, o)` satisfies `IsConeLimitData` for every `R > 0`, then `IsConeData o`. -/
theorem isConeData_of_rescaled (hY : IsGeodesicSpace Y)
    (H : ∀ R : ℝ, 0 < R → IsConeLimitData (toRescaled R o)) : IsConeData o := by
  refine ⟨hY, fun a b c ha hb hc hal ↦ ?_, fun a ha T hT ↦ ?_⟩
  · set R := dist o a + dist o b + dist o c + 1 with hRdef
    have hR : 0 < R := by positivity
    have h := (H R hR).cos_eq (toRescaled R a) (toRescaled R b) (toRescaled R c)
      (puncturedUnit_toRescaled hR ha (by linarith)) (puncturedUnit_toRescaled hR hb (by linarith))
      (puncturedUnit_toRescaled hR hc (by linarith))
      (by rw [dist_toRescaled hR, dist_toRescaled hR, dist_toRescaled hR, ← mul_add, hal])
    rwa [cosAngle_toRescaled hR, cosAngle_toRescaled hR] at h
  · have hT0 : 0 < T := ha.trans hT
    obtain ⟨w, hw1, hw⟩ := (H T hT0).extend (toRescaled T a) (puncturedUnit_toRescaled hT0 ha hT)
    change dist (toRescaled T o) (toRescaled T (ofRescaled w)) = 1 at hw1
    change dist (toRescaled T o) (toRescaled T a) +
      dist (toRescaled T a) (toRescaled T (ofRescaled w)) = 1 at hw
    rw [dist_toRescaled hT0] at hw1
    rw [dist_toRescaled hT0, dist_toRescaled hT0, ← mul_add] at hw
    refine ⟨ofRescaled w, ?_, ?_⟩
    · field_simp at hw1; linarith
    · field_simp at hw; linarith

end Global

end RicciGeometry
