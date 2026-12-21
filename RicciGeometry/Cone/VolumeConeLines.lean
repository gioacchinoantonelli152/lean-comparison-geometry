module

public import RicciGeometry.Cone.ConeGlobal

/-!
# Spaces that are metric cones at every point: rays, lines and quadratic distances

Supporting infrastructure for the converse part of Theorem 16.18 (p. 100). In the contradiction argument, a limit space which is
a global metric cone (`IsConeData`) with respect to **each** of its points must be Euclidean. This
file proves the first half of that rigidity statement, purely metrically:

* `IsConeData.exists_ray` — every direction at a cone vertex is carried by a ray `ρ : [0, ∞) → Y`;
* `IsConeData.exists_dist_sq_ray` — along a ray from a vertex `o`, `d(c, ρ t)² = d(c, o)² + t² + β t`
  for `t ≥ 0` (cone formula, the comparison cosine being constant along the ray);
* `exists_line_of_isConeData` — two distinct cone vertices lie on a line (the angle at the first
  vertex between the second vertex and the backward ray is `π`);
* `exists_dist_sq_line` — if `ℓ` is a line whose points `ℓ 0`, `ℓ 1` are cone vertices, then
  `t ↦ d(c, ℓ t)²` is a monic quadratic polynomial on all of `ℝ`.

No curvature, measure or properness hypothesis is used.
-/

@[expose] public section

noncomputable section

open Set Metric Real

universe u

namespace RicciGeometry

variable {Y : Type u} [MetricSpace Y]

/-- Three-point identity: if `d(o, a) = x > 0`, `d(o, b) = y > 0` and `d(a, b) = |x − y|`, the
comparison cosine at `o` is `1`. -/
theorem cosAngle_eq_one_of_dist {o a b : Y} {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : dist o a = x) (hb : dist o b = y) (hab : dist a b = |x - y|) : cosAngle o a b = 1 := by
  unfold cosAngle
  rw [ha, hb, hab, sq_abs, div_eq_one_iff_eq (by positivity)]
  ring

namespace IsConeData

variable {o : Y}

/-- **Rays.** At a cone vertex `o`, every point `a ≠ o` lies on a ray from `o`:
`ρ 0 = o`, `ρ` is isometric on `[0, ∞)` and `ρ (d(o, a)) = a`. -/
theorem exists_ray (H : IsConeData o) {a : Y} (ha : 0 < dist o a) :
    ∃ ρ : ℝ → Y, ρ 0 = o ∧ (∀ s t, 0 ≤ s → 0 ≤ t → dist (ρ s) (ρ t) = |s - t|) ∧
      ρ (dist o a) = a := by
  classical
  have hex : ∀ t : ℝ, 0 < t → ∃ b, dist o b = t ∧ cosAngle o a b = 1 :=
    fun t ht ↦ H.exists_radial ha ht
  let ρ : ℝ → Y := fun t ↦ if h : 0 < t then Classical.choose (hex t h) else o
  have hpos : ∀ t (h : 0 < t), ρ t = Classical.choose (hex t h) := fun t h ↦ dite_eq_left_of_eq_true (eq_true h)
  have hd : ∀ t, 0 ≤ t → dist o (ρ t) = t := by
    intro t ht
    rcases ht.eq_or_lt with rfl | h
    · simp [ρ]
    · rw [hpos t h]; exact (Classical.choose_spec (hex t h)).1
  have hc : ∀ t (h : 0 < t), cosAngle o a (ρ t) = 1 := by
    intro t h
    rw [hpos t h]; exact (Classical.choose_spec (hex t h)).2
  have h0 : ρ 0 = o := by simp [ρ]
  refine ⟨ρ, h0, fun s t hs ht ↦ ?_, ?_⟩
  · rcases hs.eq_or_lt with rfl | hs'
    · rw [h0, hd t ht, zero_sub, abs_neg, abs_of_nonneg ht]
    rcases ht.eq_or_lt with rfl | ht'
    · rw [h0, dist_comm, hd s hs, sub_zero, abs_of_nonneg hs]
    have hs0 : 0 < dist o (ρ s) := by rw [hd s hs]; exact hs'
    have ht0 : 0 < dist o (ρ t) := by rw [hd t ht]; exact ht'
    have h1 : cosAngle o (ρ s) (ρ t) = 1 := by
      rw [← H.cosAngle_congr ha ht0 hs0 (hc t ht'), cosAngle_comm]
      exact hc s hs'
    rw [dist_eq_abs_of_cosAngle_eq_one hs0 ht0 h1, hd s hs, hd t ht]
  · have hD : 0 ≤ dist o a := dist_nonneg
    have hρ0 : 0 < dist o (ρ (dist o a)) := by rw [hd _ hD]; exact ha
    have := dist_eq_abs_of_cosAngle_eq_one ha hρ0 (hc _ ha)
    rw [hd _ hD, sub_self, abs_zero, dist_eq_zero] at this
    exact this.symm

/-- **Quadratic distances along a ray** from a cone vertex: for `t ≥ 0`,
`d(c, ρ t)² = d(c, o)² + t² + β t`. -/
theorem exists_dist_sq_ray (H : IsConeData o) {ρ : ℝ → Y} (h0 : ρ 0 = o)
    (hρ : ∀ s t, 0 ≤ s → 0 ≤ t → dist (ρ s) (ρ t) = |s - t|) (c : Y) :
    ∃ β : ℝ, ∀ t, 0 ≤ t → dist c (ρ t) ^ 2 = dist c o ^ 2 + t ^ 2 + β * t := by
  have hdo : ∀ s, 0 ≤ s → dist o (ρ s) = s := by
    intro s hs
    rw [← h0, hρ 0 s le_rfl hs, zero_sub, abs_neg, abs_of_nonneg hs]
  by_cases hc : c = o
  · subst hc
    refine ⟨0, fun t ht ↦ ?_⟩
    rw [hdo t ht, dist_self]
    ring
  have hc0 : 0 < dist o c := dist_pos.2 (Ne.symm hc)
  refine ⟨-2 * dist c o * cosAngle o c (ρ 1), fun t ht ↦ ?_⟩
  rcases ht.eq_or_lt with rfl | htp
  · rw [h0]; ring
  have h1 : 0 < dist o (ρ 1) := by rw [hdo 1 zero_le_one]; norm_num
  have htd : 0 < dist o (ρ t) := by rw [hdo t ht]; exact htp
  have hcos : cosAngle o c (ρ t) = cosAngle o c (ρ 1) := by
    rcases le_total 1 t with h | h
    · refine (H.cos_eq (ρ 1) c (ρ t) h1 hc0 htd ?_).symm
      rw [hdo 1 zero_le_one, hdo t ht, hρ 1 t zero_le_one ht, abs_of_nonpos (by linarith)]
      ring
    · refine H.cos_eq (ρ t) c (ρ 1) htd hc0 h1 ?_
      rw [hdo 1 zero_le_one, hdo t ht, hρ t 1 ht zero_le_one, abs_of_nonpos (by linarith)]
      ring
  rw [dist_sq_eq_cosAngle hc0 htd, hcos, hdo t ht, dist_comm c o]
  ring

end IsConeData

/-- **Two cone vertices lie on a line.** If `Y` is a metric cone with respect to `a` and to
`b ≠ a`, there is an isometric `ℓ : ℝ → Y` with `ℓ 0 = a` and `ℓ (d(a, b)) = b`. -/
theorem exists_line_of_isConeData {a b : Y} (Ha : IsConeData a) (Hb : IsConeData b)
    (hab : a ≠ b) :
    ∃ ℓ : ℝ → Y, (∀ s t, dist (ℓ s) (ℓ t) = |s - t|) ∧ ℓ 0 = a ∧ ℓ (dist a b) = b := by
  classical
  set D := dist a b with hDdef
  have hD : 0 < D := dist_pos.2 hab
  obtain ⟨σ, hσ0, hσ, hσD⟩ := Ha.exists_ray hD
  have hD' : 0 < dist b a := by rw [dist_comm]; exact hD
  obtain ⟨γ, hγ0, hγ, hγD⟩ := Hb.exists_ray hD'
  rw [dist_comm] at hγD
  -- distances from `a` and `b` along the two rays
  have hσa : ∀ s, 0 ≤ s → dist a (σ s) = s := by
    intro s hs; rw [← hσ0, hσ 0 s le_rfl hs, zero_sub, abs_neg, abs_of_nonneg hs]
  have hγb : ∀ t, 0 ≤ t → dist b (γ t) = t := by
    intro t ht; rw [← hγ0, hγ 0 t le_rfl ht, zero_sub, abs_neg, abs_of_nonneg ht]
  have hγa : ∀ t, D ≤ t → dist a (γ t) = t - D := by
    intro t ht
    rw [← hγD, hγ D t hD.le (by linarith), abs_of_nonpos (by linarith)]
    ring
  -- the mixed distances
  have hmix : ∀ s t, 0 ≤ s → D ≤ t → dist (σ s) (γ t) = s + t - D := by
    intro s t hs ht
    rcases hs.eq_or_lt with rfl | hs'
    · rw [hσ0, hγa t ht]; ring
    rcases ht.eq_or_lt with rfl | ht'
    · rw [hγD, dist_comm, hσa s hs]; ring
    have hs0 : 0 < dist a (σ s) := by rw [hσa s hs]; exact hs'
    have ht0 : 0 < dist a (γ t) := by rw [hγa t ht]; linarith
    have hcb : cosAngle a b (σ s) = 1 :=
      cosAngle_eq_one_of_dist hD hs' rfl (hσa s hs)
        (by rw [← hσD, hσ D s hD.le hs])
    have hcm : cosAngle a b (γ t) = -1 := by
      unfold cosAngle
      rw [hγa t ht, hγb t (by linarith), ← hDdef]
      have : t - D ≠ 0 := by linarith
      have := hD.ne'
      field_simp
      ring
    have hcos : cosAngle a (σ s) (γ t) = -1 := by
      rw [cosAngle_comm, ← Ha.cosAngle_congr hD hs0 ht0 hcb, cosAngle_comm, hcm]
    have hsq := dist_sq_eq_cosAngle hs0 ht0
    rw [hcos, hσa s hs, hγa t ht] at hsq
    have hnn : 0 ≤ s + t - D := by linarith
    have : dist (σ s) (γ t) ^ 2 = (s + t - D) ^ 2 := by rw [hsq]; ring
    exact (sq_eq_sq₀ dist_nonneg hnn).1 this
  let ℓ : ℝ → Y := fun u ↦ if 0 ≤ u then σ u else γ (D - u)
  have hℓp : ∀ u, 0 ≤ u → ℓ u = σ u := fun u h ↦ by simp only [ℓ, h, ite_true]
  have hℓn : ∀ u, u < 0 → ℓ u = γ (D - u) := fun u h ↦ by simp only [ℓ, not_le.2 h, ite_false]
  refine ⟨ℓ, fun s t ↦ ?_, by rw [hℓp 0 le_rfl, hσ0], by rw [hℓp D hD.le, hσD]⟩
  rcases le_or_gt 0 s with hs | hs <;> rcases le_or_gt 0 t with ht | ht
  · rw [hℓp s hs, hℓp t ht, hσ s t hs ht]
  · rw [hℓp s hs, hℓn t ht, hmix s (D - t) hs (by linarith), abs_of_nonneg (by linarith)]
    ring
  · rw [hℓn s hs, hℓp t ht, dist_comm, hmix t (D - s) ht (by linarith),
      abs_of_nonpos (by linarith)]
    ring
  · rw [hℓn s hs, hℓn t ht, hγ (D - s) (D - t) (by linarith) (by linarith)]
    rw [show D - s - (D - t) = -(s - t) by ring, abs_neg]

/-- **Distances squared are quadratic along lines through two cone vertices.** If `ℓ : ℝ → Y` is
isometric and `Y` is a metric cone with respect to `ℓ 0` and to `ℓ 1`, then for every `c` there
are `β, γ` with `d(c, ℓ t)² = t² + β t + γ` for all `t ∈ ℝ`. -/
theorem exists_dist_sq_line {ℓ : ℝ → Y} (hℓ : ∀ s t, dist (ℓ s) (ℓ t) = |s - t|)
    (H0 : IsConeData (ℓ 0)) (H1 : IsConeData (ℓ 1)) (c : Y) :
    ∃ β γ : ℝ, ∀ t, dist c (ℓ t) ^ 2 = t ^ 2 + β * t + γ := by
  obtain ⟨β₀, hP⟩ := H0.exists_dist_sq_ray rfl (fun s t _ _ ↦ hℓ s t) c
  obtain ⟨β₁, hQ⟩ := H1.exists_dist_sq_ray (ρ := fun u ↦ ℓ (1 - u)) (by simp)
    (fun s t _ _ ↦ by rw [hℓ, show 1 - s - (1 - t) = -(s - t) by ring, abs_neg]) c
  have e0 := hQ 1 zero_le_one
  have e1 := hP 1 zero_le_one
  simp only [sub_self] at e0
  norm_num at e0 e1
  refine ⟨β₀, dist c (ℓ 0) ^ 2, fun t ↦ ?_⟩
  rcases le_total 0 t with ht | ht
  · rw [hP t ht]; ring
  · have h := hQ (1 - t) (by linarith)
    simp only [sub_sub_cancel] at h
    rw [h]
    linear_combination (-1 + t) * e0 + t * e1
