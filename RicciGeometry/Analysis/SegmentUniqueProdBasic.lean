module

public import RicciGeometry.Analysis.SegmentPrinted

/-!
# Segments through interior points are unique (Theorem 14.2 (1), geometric part)

Lecture notes, Theorem 14.2 (1) (p. 82), geometric ingredients for the product form
(`RicciGeometry/Analysis/SegmentUniqueProd.lean`), for connected complete `M^{m+1}`:

* `concatPath`, `edist_concatPath`: two shortest paths glued at a common endpoint give a shortest
  path when the total length equals the distance of the endpoints;
* `exists_isUnitSegment`: any two points are joined by a unit-speed segment (Hopf–Rinow);
* `unitSegment_unique_of_interior`: if `y` lies in the interior of a minimizing segment
  `x → z` (`d(x, z) = d(x, y) + d(y, z)`, `d(y, z) > 0`), the unit segment `x → y` is unique;
* `exists_interior_of_mem_segInt`: if `v ∈ segInt x`, `v ≠ 0`, then `exp_x v` is such a point.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Concat

variable {X : Type*} [EMetricSpace X]

/-- The concatenation of `α` on `[0, a]` and `β` on `[0, b]`, on `[0, a + b]`. -/
def concatPath (α β : ℝ → X) (a : ℝ) (r : ℝ) : X := if r ≤ a then α r else β (r - a)

omit [EMetricSpace X] in
theorem concatPath_of_le {α β : ℝ → X} {a r : ℝ} (h : r ≤ a) : concatPath α β a r = α r := by
  simp [concatPath, h]

omit [EMetricSpace X] in
theorem concatPath_of_ge {α β : ℝ → X} {a r : ℝ} (hab : α a = β 0) (h : a ≤ r) :
    concatPath α β a r = β (r - a) := by
  rcases h.lt_or_eq with h | h
  · simp [concatPath, not_le.mpr h]
  · subst h; simp [concatPath, hab]

/-- Two shortest paths glued at a common point form a shortest path if the endpoints are at the
total distance. -/
theorem edist_concatPath {α β : ℝ → X} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα : ∀ s ∈ Icc 0 a, ∀ t ∈ Icc 0 a, edist (α s) (α t) = ENNReal.ofReal |s - t|)
    (hβ : ∀ s ∈ Icc 0 b, ∀ t ∈ Icc 0 b, edist (β s) (β t) = ENNReal.ofReal |s - t|)
    (hab : α a = β 0) (htot : edist (α 0) (β b) = ENNReal.ofReal (a + b)) :
    ∀ s ∈ Icc 0 (a + b), ∀ t ∈ Icc 0 (a + b),
      edist (concatPath α β a s) (concatPath α β a t) = ENNReal.ofReal |s - t| := by
  have key : ∀ s t : ℝ, s ∈ Icc 0 (a + b) → t ∈ Icc 0 (a + b) → s ≤ t →
      edist (concatPath α β a s) (concatPath α β a t) = ENNReal.ofReal |s - t| := by
    intro s t hs ht hst
    by_cases h1 : t ≤ a
    · rw [concatPath_of_le h1, concatPath_of_le (hst.trans h1)]
      exact hα s ⟨hs.1, hst.trans h1⟩ t ⟨hs.1.trans hst, h1⟩
    by_cases h2 : a ≤ s
    · rw [concatPath_of_ge hab h2, concatPath_of_ge hab (h2.trans hst)]
      rw [hβ (s - a) ⟨by linarith, by linarith [hs.2]⟩ (t - a) ⟨by linarith, by linarith [ht.2]⟩]
      congr 2; ring
    push Not at h1 h2
    have c0 : concatPath α β a 0 = α 0 := concatPath_of_le ha
    have cs : concatPath α β a s = α s := concatPath_of_le h2.le
    have ct : concatPath α β a t = β (t - a) := concatPath_of_ge hab h1.le
    have ce : concatPath α β a (a + b) = β b := by
      rw [concatPath_of_ge hab (by linarith)]; congr 1; ring
    have e1 : edist (α s) (α a) = ENNReal.ofReal (a - s) := by
      rw [hα s ⟨hs.1, h2.le⟩ a ⟨ha, le_rfl⟩, abs_sub_comm, abs_of_nonneg (by linarith)]
    have e2 : edist (β 0) (β (t - a)) = ENNReal.ofReal (t - a) := by
      rw [hβ 0 ⟨le_rfl, hb⟩ (t - a) ⟨by linarith, by linarith [ht.2]⟩, zero_sub, abs_neg,
        abs_of_nonneg (by linarith)]
    have hup : edist (α s) (β (t - a)) ≤ ENNReal.ofReal (t - s) := by
      calc edist (α s) (β (t - a)) ≤ edist (α s) (α a) + edist (β 0) (β (t - a)) := by
            rw [← hab]; exact edist_triangle _ _ _
        _ = ENNReal.ofReal (t - s) := by
            rw [e1, e2, ← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
    have hd1 : edist (α 0) (α s) = ENNReal.ofReal s := by
      rw [hα 0 ⟨le_rfl, ha⟩ s ⟨hs.1, h2.le⟩, zero_sub, abs_neg, abs_of_nonneg hs.1]
    have hd2 : edist (β (t - a)) (β b) = ENNReal.ofReal (a + b - t) := by
      rw [hβ (t - a) ⟨by linarith, by linarith [ht.2]⟩ b ⟨hb, le_rfl⟩,
        abs_of_nonpos (by linarith [ht.2])]
      congr 1; ring
    have htri : edist (α 0) (β b) ≤ edist (α 0) (α s) + edist (α s) (β (t - a)) +
        edist (β (t - a)) (β b) := by
      calc edist (α 0) (β b) ≤ edist (α 0) (α s) + edist (α s) (β b) := edist_triangle _ _ _
        _ ≤ edist (α 0) (α s) + (edist (α s) (β (t - a)) + edist (β (t - a)) (β b)) := by
            gcongr; exact edist_triangle _ _ _
        _ = _ := by ring
    rw [cs, ct]
    have hy : edist (α 0) (α s) + edist (β (t - a)) (β b) ≤ ENNReal.ofReal (s + (a + b - t)) := by
      rw [hd1, hd2, ENNReal.ofReal_add hs.1 (by linarith [ht.2])]
    have := eq_ofReal_of_add_le (x := edist (α s) (β (t - a))) (y := _) (a := t - s)
      (b := s + (a + b - t)) (by linarith [hs.1, ht.2]) hup hy (by
        rw [show t - s + (s + (a + b - t)) = a + b by ring, ← htot]
        calc edist (α 0) (β b) ≤ _ := htri
          _ = _ := by ring)
    rw [this, abs_of_nonpos (by linarith)]
    congr 1; ring
  intro s hs t ht
  rcases le_total s t with h | h
  · exact key s t hs ht h
  · rw [edist_comm, abs_sub_comm]; exact key t s ht hs h

end Concat

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]

include m in
/-- Any two points of a connected complete Riemannian manifold are joined by a unit segment. -/
theorem exists_isUnitSegment [CompleteSpace M] [ConnectedSpace M] (x y : M) :
    ∃ γ : ℝ → M, IsUnitSegment x y γ := by
  obtain ⟨v, hv, rfl⟩ := exists_mem_segDom_expMap_eq (E := 𝔼 (m + 1)) x y
  exact ⟨_, isUnitSegment_expMap hv⟩

include m in
/-- **Uniqueness through interior points.** If `y` lies in the interior of a minimizing segment
from `x` to `z` (`d(x, z) = d(x, y) + d(y, z)`, `d(y, z) > 0`), then any two unit segments from
`x` to `y` agree. -/
theorem unitSegment_unique_of_interior [CompleteSpace M] [ConnectedSpace M] {x y z : M}
    (hz : edist x z = edist x y + edist y z) (hyz : 0 < edist y z)
    {γ₁ γ₂ : ℝ → M} (h₁ : IsUnitSegment x y γ₁) (h₂ : IsUnitSegment x y γ₂) :
    EqOn γ₁ γ₂ (Icc 0 (edist x y).toReal) := by
  obtain ⟨σ, hσ⟩ := exists_isUnitSegment (m := m) y z
  have hfxy := edist_ne_top_of_connectedSpace x y
  have hfyz := edist_ne_top_of_connectedSpace y z
  have hfxz := edist_ne_top_of_connectedSpace x z
  set D₁ := (edist x y).toReal with hD₁
  set e := (edist y z).toReal with he
  have he0 : 0 < e := ENNReal.toReal_pos hyz.ne' hfyz
  have hD₁0 : 0 ≤ D₁ := ENNReal.toReal_nonneg
  have hD : edist x z = ENNReal.ofReal (e + D₁) := by
    rw [← ENNReal.ofReal_toReal hfxz, hz, ENNReal.toReal_add hfxy hfyz]; congr 1; ring
  -- reversed pieces
  have hα : ∀ s ∈ Icc 0 e, ∀ t ∈ Icc 0 e,
      edist (σ (e - s)) (σ (e - t)) = ENNReal.ofReal |s - t| := fun s hs t ht ↦ by
    rw [hσ.2.2 _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ _
      ⟨by linarith [ht.2], by linarith [ht.1]⟩, show e - s - (e - t) = -(s - t) by ring, abs_neg]
  have hβ : ∀ {γ : ℝ → M}, IsUnitSegment x y γ → ∀ s ∈ Icc 0 D₁, ∀ t ∈ Icc 0 D₁,
      edist (γ (D₁ - s)) (γ (D₁ - t)) = ENNReal.ofReal |s - t| := fun {γ} hγ s hs t ht ↦ by
    rw [hγ.2.2 _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ _
      ⟨by linarith [ht.2], by linarith [ht.1]⟩, show D₁ - s - (D₁ - t) = -(s - t) by ring, abs_neg]
  have hab : ∀ {γ : ℝ → M}, IsUnitSegment x y γ →
      (fun t ↦ σ (e - t)) e = (fun t ↦ γ (D₁ - t)) 0 := fun {γ} hγ ↦ by
    simp only [sub_self, sub_zero]; rw [hσ.1, hγ.2.1]
  have hshort : ∀ {γ : ℝ → M}, IsUnitSegment x y γ → ∀ s ∈ Icc 0 (e + D₁), ∀ t ∈ Icc 0 (e + D₁),
      edist (concatPath (fun t ↦ σ (e - t)) (fun t ↦ γ (D₁ - t)) e s)
        (concatPath (fun t ↦ σ (e - t)) (fun t ↦ γ (D₁ - t)) e t) = ENNReal.ofReal |s - t| :=
    fun {γ} hγ ↦ edist_concatPath he0.le hD₁0 hα (hβ hγ) (hab hγ) (by
      simp only [sub_zero, sub_self]
      rw [hσ.2.1, hγ.1, edist_comm, hD])
  have heq := eqOn_of_isShortestPath (𝔼 (m + 1)) (by linarith : 0 < e + D₁) he0
    (hshort h₁) (hshort h₂) (fun τ hτ ↦ by
      have : τ ≤ e := hτ.2.trans (min_le_left _ _)
      rw [concatPath_of_le this, concatPath_of_le this])
  intro t ht
  have hr : e ≤ e + D₁ - t := by linarith [ht.2]
  have hr' : e + D₁ - t ∈ Icc 0 (e + D₁) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have key : ∀ {γ : ℝ → M}, IsUnitSegment x y γ →
      concatPath (fun t ↦ σ (e - t)) (fun t ↦ γ (D₁ - t)) e (e + D₁ - t) = γ t := fun {γ} hγ ↦ by
    rw [concatPath_of_ge (hab hγ) hr]; congr 1; ring
  rw [← key h₁, ← key h₂]
  exact heq hr'

include m in
/-- If `v ∈ segInt x`, `v ≠ 0`, then `exp_x v` is an interior point of a minimizing segment from
`x` (to `exp_x (s v)`, `s > 1`). -/
theorem exists_interior_of_mem_segInt [CompleteSpace M] {x : M} {v : 𝔼 (m + 1)}
    (hv : v ∈ segInt (𝔼 (m + 1)) x) (hv0 : v ≠ 0) :
    ∃ z : M, edist x z = edist x (expMap (E := 𝔼 (m + 1)) x v) +
        edist (expMap (E := 𝔼 (m + 1)) x v) z ∧
      0 < edist (expMap (E := 𝔼 (m + 1)) x v) z := by
  obtain ⟨s, hs, hsv⟩ := hv
  have hv' : v ∈ segInt (𝔼 (m + 1)) x := ⟨s, hs, hsv⟩
  set N := @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x) _ v with hN
  have hN0 : 0 < N := (tnorm_nonneg x v).lt_of_ne' (fun h ↦ hv0 ((tnorm_eq_zero x).mp h))
  set y := expMap (E := 𝔼 (m + 1)) x v with hy
  set z := expMap (E := 𝔼 (m + 1)) x (s • v : 𝔼 (m + 1)) with hzdef
  have hd1 : edist x y = ENNReal.ofReal N := segInt_subset_segDom hv'
  have hd2 : edist x z = ENNReal.ofReal (s * N) := by
    have h : edist x z = ENNReal.ofReal
        (@norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x) _ (s • v : 𝔼 (m + 1))) := hsv
    rw [h, tnorm_smul, abs_of_pos (by linarith)]
  have hd3 : edist y z ≤ ENNReal.ofReal (N * (s - 1)) := by
    have h := edist_expMap_smul_le (E := 𝔼 (m + 1)) x v (a := 1) (b := s) hs.le
    rw [one_smul] at h
    exact h
  have hd4 : ENNReal.ofReal (s * N - N) ≤ edist y z :=
    ofReal_sub_le_of_le_add hN0.le hd1.le (by rw [← hd2]; exact edist_triangle x y z)
  have hd5 : edist y z = ENNReal.ofReal (N * (s - 1)) :=
    le_antisymm hd3 (by rw [show N * (s - 1) = s * N - N by ring]; exact hd4)
  refine ⟨z, ?_, ?_⟩
  · rw [hd2, hd1, hd5, ← ENNReal.ofReal_add hN0.le (by nlinarith)]; congr 1; ring
  · rw [hd5]; exact ENNReal.ofReal_pos.mpr (by nlinarith)

end RicciGeometry
