module

public import RicciGeometry.Comparison.StratificationDefs
public import RicciGeometry.GromovHausdorff.SegmentLp
public import RicciGeometry.GromovHausdorff.LimitProduct

/-!
# The flat slab through a concatenated segment (auxiliary)

* `exists_segment_through`: in a geodesic space, if `d(p, v) = d(p, y) + η` and `d(y, v) = η`, there
  is a unit speed segment `γ : [0, d(p, y) + η] → C` with `γ 0 = p` and `γ (d(p, y)) = y`
  (concatenation of segments `p → y → v`);
* `exists_slab`: for `C ≃ᵢ ℝᵏ × W` and such a configuration with `(e p).2 ≠ (e y).2`, there is
  an isometric embedding `F` of a ball of `ℝᵏ × ℝ` into `C` with `F 0 = y`.
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped Topology

universe w

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **Concatenated segment.** -/
theorem exists_segment_through {C : Type w} [MetricSpace C] (hC : IsGeodesicSpace C) {p y v : C}
    {η : ℝ} (hη : 0 ≤ η) (h1 : dist p v = dist p y + η) (h2 : dist y v = η) :
    ∃ γ : ℝ → C, γ 0 = p ∧ γ (dist p y) = y ∧
      ∀ s ∈ Icc (0 : ℝ) (dist p y + η), ∀ t ∈ Icc (0 : ℝ) (dist p y + η),
        dist (γ s) (γ t) = |s - t| := by
  obtain ⟨γ₁, h10, h1a, h1d⟩ := hC p y
  obtain ⟨γ₂, h20, h2a, h2d⟩ := hC y v
  rw [h2] at h2a h2d
  set a := dist p y with ha
  have ha0 : 0 ≤ a := dist_nonneg
  let γ : ℝ → C := fun s ↦ if s ≤ a then γ₁ s else γ₂ (s - a)
  have hγ1 : ∀ s, s ≤ a → γ s = γ₁ s := fun s hs ↦ by simp [γ, hs]
  have hγ2 : ∀ s, ¬ s ≤ a → γ s = γ₂ (s - a) := fun s hs ↦ by simp [γ, hs]
  -- mixed case
  have mixed : ∀ s t : ℝ, s ∈ Icc (0 : ℝ) a → t ∈ Icc a (a + η) →
      dist (γ₁ s) (γ₂ (t - a)) = t - s := by
    intro s t hs ht
    have hs' : s ∈ Icc (0 : ℝ) a := hs
    have hta : t - a ∈ Icc (0 : ℝ) η := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have e1 : dist p (γ₁ s) = s := by
      have := h1d 0 ⟨le_rfl, ha0⟩ s hs'
      rw [h10] at this; rw [this, zero_sub, abs_neg, abs_of_nonneg hs.1]
    have e2 : dist (γ₁ s) y = a - s := by
      have := h1d s hs' a ⟨ha0, le_rfl⟩
      rw [h1a] at this; rw [this, abs_of_nonpos (by linarith [hs.2])]; ring
    have e3 : dist y (γ₂ (t - a)) = t - a := by
      have := h2d 0 ⟨le_rfl, hη⟩ (t - a) hta
      rw [h20] at this; rw [this, zero_sub, abs_neg, abs_of_nonneg hta.1]
    have e4 : dist (γ₂ (t - a)) v = η - (t - a) := by
      have := h2d (t - a) hta η ⟨hη, le_rfl⟩
      rw [h2a] at this; rw [this, abs_of_nonpos (by linarith [hta.2])]; ring
    have u1 := dist_triangle (γ₁ s) y (γ₂ (t - a))
    have u2 := dist_triangle p (γ₁ s) v
    have u3 := dist_triangle (γ₁ s) (γ₂ (t - a)) v
    have u4 := dist_triangle p (γ₁ s) (γ₂ (t - a))
    have u5 := dist_triangle p (γ₂ (t - a)) v
    apply le_antisymm
    · linarith
    · nlinarith [dist_nonneg (x := γ₁ s) (y := γ₂ (t - a))]
  refine ⟨γ, by rw [hγ1 0 ha0, h10], by rw [hγ1 a le_rfl, h1a], ?_⟩
  intro s hs t ht
  by_cases hsa : s ≤ a <;> by_cases hta : t ≤ a
  · rw [hγ1 s hsa, hγ1 t hta]; exact h1d s ⟨hs.1, hsa⟩ t ⟨ht.1, hta⟩
  · rw [hγ1 s hsa, hγ2 t hta]
    have := mixed s t ⟨hs.1, hsa⟩ ⟨(not_le.1 hta).le, ht.2⟩
    rw [this, abs_of_nonpos (by linarith [not_le.1 hta])]; ring
  · rw [hγ2 s hsa, hγ1 t hta, dist_comm]
    have := mixed t s ⟨ht.1, hta⟩ ⟨(not_le.1 hsa).le, hs.2⟩
    rw [this, abs_of_nonneg (by linarith [not_le.1 hsa])]
  · rw [hγ2 s hsa, hγ2 t hta]
    rw [h2d _ ⟨by linarith [not_le.1 hsa], by linarith [hs.2]⟩ _
      ⟨by linarith [not_le.1 hta], by linarith [ht.2]⟩]
    congr 1; ring

/-- **The flat slab** (E2 applied to the concatenated segment `p → y → v`). -/
theorem exists_slab {C : Type w} [MetricSpace C] (hC : IsGeodesicSpace C) {k : ℕ} {W : Type*}
    [MetricSpace W] (e : C ≃ᵢ WithLp 2 ((𝔼 k) × W)) {p y v : C} {η : ℝ} (hη : 0 < η)
    (ha : 0 < dist p y) (hD : 0 < dist (e p).snd (e y).snd) (h1 : dist p v = dist p y + η)
    (h2 : dist y v = η) {R : ℝ} (hR1 : R ≤ dist (e p).snd (e y).snd)
    (hR2 : R * dist p y ≤ dist (e p).snd (e y).snd * η) :
    ∃ F : WithLp 2 ((𝔼 k) × ℝ) → C, F 0 = y ∧
      ∀ p' q', dist p' 0 ≤ R → dist q' 0 ≤ R → dist (F p') (F q') = dist p' q' := by
  obtain ⟨γ, hγ0, hγa, hγd⟩ := exists_segment_through hC hη.le h1 h2
  set a := dist p y with hadef
  set D := dist (e p).snd (e y).snd with hDdef
  have hseg : ∀ s ∈ Icc (0 : ℝ) (a + η), ∀ u ∈ Icc (0 : ℝ) (a + η),
      dist (e (γ s)) (e (γ u)) = |s - u| := fun s hs u hu ↦ by rw [e.dist_eq, hγd s hs u hu]
  obtain ⟨c, hc0, hc1, hcd⟩ := exists_const_speed_of_isSegment
    (γ := fun s ↦ e (γ s)) (a := 0) (b := a + η) hseg (by linarith)
  have hca : c * a = D := by
    have := (hcd 0 ⟨le_rfl, by linarith⟩ a ⟨ha.le, by linarith⟩).1
    simp only [hγ0, hγa] at this
    rw [hDdef, this, zero_sub, abs_neg, abs_of_pos ha]
  have hcpos : 0 < c := by
    refine hc0.lt_of_ne fun h0 ↦ ?_
    rw [← h0, zero_mul] at hca; exact hD.ne hca
  have hRc1 : R ≤ c * a := hca ▸ hR1
  have hRc2 : R ≤ c * η := by
    refine le_of_mul_le_mul_right ?_ ha
    calc R * a ≤ D * η := hR2
      _ = c * η * a := by rw [← hca]; ring
  set a₀ : 𝔼 k := (e y).fst with ha₀
  let F : WithLp 2 ((𝔼 k) × ℝ) → C := fun q ↦
    e.symm (WithLp.toLp 2 (a₀ + q.fst, (e (γ (a + q.snd / c))).snd))
  have hsnd : ∀ q : WithLp 2 ((𝔼 k) × ℝ), dist q 0 ≤ R → a + q.snd / c ∈ Icc (0 : ℝ) (a + η) := by
    intro q hq
    have h2' : dist q.snd 0 ≤ dist q 0 := by
      have := withLp_dist_sq q 0
      have h3 : dist q.snd (0 : WithLp 2 ((𝔼 k) × ℝ)).snd ^ 2 ≤ dist q 0 ^ 2 := by
        rw [this]; nlinarith [sq_nonneg (dist q.fst (0 : WithLp 2 ((𝔼 k) × ℝ)).fst)]
      exact le_of_sq_le_sq (by simpa using h3) dist_nonneg
    rw [Real.dist_eq, sub_zero] at h2'
    have h4 : |q.snd| ≤ R := by simpa [sub_zero] using h2'.trans hq
    have h5 := abs_le.1 h4
    constructor
    · have : -a ≤ q.snd / c := by rw [le_div_iff₀ hcpos]; linarith
      linarith
    · have : q.snd / c ≤ η := by rw [div_le_iff₀ hcpos]; linarith
      linarith
  refine ⟨F, ?_, fun p' q' hp hq ↦ ?_⟩
  · simp only [F]
    have : (e (γ (a + (0 : WithLp 2 ((𝔼 k) × ℝ)).snd / c))) = e y := by
      simp [hγa]
    rw [this]
    exact e.symm_apply_eq.2 (WithLp.ofLp_injective 2 (Prod.ext (by simp [ha₀]) rfl))
  · simp only [F]
    rw [e.symm.dist_eq]
    have h1 : dist (WithLp.toLp 2 (a₀ + p'.fst, (e (γ (a + p'.snd / c))).snd) :
        WithLp 2 ((𝔼 k) × W)).fst (WithLp.toLp 2 (a₀ + q'.fst, (e (γ (a + q'.snd / c))).snd) :
        WithLp 2 ((𝔼 k) × W)).fst = dist p'.fst q'.fst := dist_add_left _ _ _
    have h2 : dist (WithLp.toLp 2 (a₀ + p'.fst, (e (γ (a + p'.snd / c))).snd) :
        WithLp 2 ((𝔼 k) × W)).snd (WithLp.toLp 2 (a₀ + q'.fst, (e (γ (a + q'.snd / c))).snd) :
        WithLp 2 ((𝔼 k) × W)).snd = dist p'.snd q'.snd := by
      show dist (e (γ (a + p'.snd / c))).snd (e (γ (a + q'.snd / c))).snd = dist p'.snd q'.snd
      rw [(hcd _ (hsnd p' hp) _ (hsnd q' hq)).1, Real.dist_eq,
        add_sub_add_left_eq_sub, ← sub_div, abs_div, abs_of_pos hcpos]
      field_simp
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
    rw [withLp_dist_sq, withLp_dist_sq, h1, h2]

end RicciGeometry
