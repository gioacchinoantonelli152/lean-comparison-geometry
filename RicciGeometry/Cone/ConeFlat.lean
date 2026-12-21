module

public import RicciGeometry.Cone.Basic
public import RicciGeometry.GromovHausdorff.FlatLimitAux
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Flats in metric cones

* `exists_isometry_extend_of_isIsometryOn_tip`: in `MetricCone Z` an isometric embedding of
  `closedBall (0 : 𝔼 m) 1` sending `0` to the tip extends to an isometric embedding of `𝔼 m`.
* `not_exists_isometry_euclidean_of_lt`: there is no isometric embedding `𝔼 m → 𝔼 j`, `j < m`.
-/

@[expose] public section

noncomputable section

open Set Metric NNReal

universe u

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **E4.** There is no isometric embedding `𝔼 m → 𝔼 j` for `j < m`. -/
theorem not_exists_isometry_euclidean_of_lt {m j : ℕ} (hjm : j < m) :
    ¬ ∃ f : (𝔼 m) → (𝔼 j), Isometry f := by
  rintro ⟨f, hf⟩
  have hinj := hf.affineIsometryOfStrictConvexSpace.linearIsometry.injective
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [finrank_euclideanSpace_fin] at this
  omega

namespace MetricCone

variable {Z : Type u} [MetricSpace Z]

/-- A point at distance `1` from the tip is `mk 1 z`. -/
theorem exists_mk_one_of_dist_tip_eq {p : MetricCone Z} (h : dist (tip : MetricCone Z) p = 1) :
    ∃ z : Z, p = mk 1 z := by
  rcases eq_tip_or_exists_mk p with rfl | ⟨t, z, rfl⟩
  · simp at h
  · rw [dist_tip_mk] at h
    have : t = 1 := by exact_mod_cast h
    exact ⟨z, by rw [this]⟩

/-- Key identity: the directions of an isometric unit sphere have cone-angle cosine equal to the
inner product. -/
theorem cos_min_dist_eq_inner {m : ℕ} {f : (𝔼 m) → MetricCone Z}
    (hf : IsIsometryOn f (closedBall 0 1)) {θ : (𝔼 m) → Z} {u v : 𝔼 m} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (hfu : f u = mk 1 (θ u)) (hfv : f v = mk 1 (θ v)) :
    Real.cos (min (dist (θ u) (θ v)) Real.pi) = inner ℝ u v := by
  have h := hf u (by simp [hu]) v (by simp [hv])
  rw [hfu, hfv, dist_mk_mk, dist_eq_norm] at h
  have h2 := congrArg (· ^ 2) h
  rw [Real.sq_sqrt (coneDistFormula_arg_nonneg _ _ _), norm_sub_sq_real, hu, hv] at h2
  simp only [NNReal.coe_one] at h2
  linarith

/-- **E3 (cone extension).** In `MetricCone Z`, an isometric embedding of `closedBall (0 : 𝔼 m) 1`
sending `0` to the tip extends to an isometric embedding of `𝔼 m`. -/
theorem exists_isometry_extend_of_isIsometryOn_tip {m : ℕ} {f : (𝔼 m) → MetricCone Z}
    (hf : IsIsometryOn f (closedBall 0 1)) (h0 : f 0 = tip) :
    ∃ g : (𝔼 m) → MetricCone Z, Isometry g ∧ ∀ x ∈ closedBall (0 : 𝔼 m) 1, g x = f x := by
  classical
  have hdt : ∀ x ∈ closedBall (0 : 𝔼 m) 1, dist (tip : MetricCone Z) (f x) = ‖x‖ := by
    intro x hx
    rw [← h0, hf 0 (by simp) x hx, dist_zero_left]
  by_cases hZ : Nonempty Z
  swap
  · have : IsEmpty Z := not_nonempty_iff.1 hZ
    have hsub : ∀ v : 𝔼 m, v = 0 := by
      intro v
      have hw : ((‖v‖ + 1)⁻¹ • v : 𝔼 m) ∈ closedBall (0 : 𝔼 m) 1 := by
        rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
        rw [inv_mul_le_iff₀ (by positivity)]
        linarith
      have := hf _ hw 0 (by simp)
      rw [eq_tip_of_isEmpty (f _), eq_tip_of_isEmpty (f 0), dist_self, eq_comm, dist_zero_right,
        norm_smul, mul_eq_zero] at this
      rcases this with h | h
      · exact absurd h (norm_ne_zero_iff.2 (inv_ne_zero (show ‖v‖ + 1 ≠ 0 by positivity)))
      · exact norm_eq_zero.1 h
    refine ⟨fun _ ↦ tip, Isometry.of_dist_eq fun x y ↦ ?_, fun x _ ↦
      (eq_tip_of_isEmpty (f x)).symm⟩
    rw [hsub x, hsub y]; simp
  have hθ : ∀ u : 𝔼 m, ∃ z : Z, ‖u‖ = 1 → f u = mk 1 z := by
    intro u
    by_cases hu : ‖u‖ = 1
    · obtain ⟨z, hz⟩ := exists_mk_one_of_dist_tip_eq (p := f u)
        (by rw [hdt u (by simp [hu]), hu])
      exact ⟨z, fun _ ↦ hz⟩
    · exact ⟨Classical.arbitrary Z, fun h ↦ absurd h hu⟩
  choose θ hθ using hθ
  have hunit : ∀ x : 𝔼 m, x ≠ 0 → ‖(‖x‖⁻¹ • x : 𝔼 m)‖ = 1 := by
    intro x hx
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  let g : (𝔼 m) → MetricCone Z := fun x ↦ mk ‖x‖₊ (θ (‖x‖⁻¹ • x))
  have hxy : ∀ x y : 𝔼 m, ‖x‖ * ‖y‖ * Real.cos (min (dist (θ (‖x‖⁻¹ • x)) (θ (‖y‖⁻¹ • y)))
      Real.pi) = inner ℝ x y := by
    intro x y
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    rw [cos_min_dist_eq_inner hf (hunit x hx) (hunit y hy) (hθ _ (hunit x hx))
      (hθ _ (hunit y hy)), inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    field_simp [norm_ne_zero_iff.2 hx, norm_ne_zero_iff.2 hy]
  refine ⟨g, Isometry.of_dist_eq fun x y ↦ ?_, fun x hx ↦ ?_⟩
  · show dist (mk ‖x‖₊ _) (mk ‖y‖₊ _) = dist x y
    rw [dist_mk_mk, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (x - y)), norm_sub_sq_real]
    congr 1
    simp only [coe_nnnorm]
    rw [← hxy x y]; ring
  · by_cases hx0 : x = 0
    · subst hx0
      show mk ‖(0 : 𝔼 m)‖₊ _ = _
      rw [h0]; simp [mk_zero]
    · have hr : 0 < ‖x‖ := norm_pos_iff.2 hx0
      have hr1 : ‖x‖ ≤ 1 := by simpa using hx
      set u : 𝔼 m := ‖x‖⁻¹ • x with hu
      have hfu := hθ u (hunit x hx0)
      have hxu : x = ‖x‖ • u := by
        rw [hu, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      have hdx := hdt x hx
      rcases eq_tip_or_exists_mk (f x) with h | ⟨t, z, h⟩
      · rw [h] at hdx; simp at hdx; linarith
      · rw [h, dist_tip_mk] at hdx
        have ht : t = ‖x‖₊ := by
          apply NNReal.coe_injective; simpa using hdx
        subst ht
        have hu1 : u ∈ closedBall (0 : 𝔼 m) 1 := by
          rw [mem_closedBall, dist_zero_right]; exact (hunit x hx0).le
        have hd := hf x hx u hu1
        rw [h, hfu, dist_eq_norm] at hd
        have hn : ‖x - u‖ = 1 - ‖x‖ := by
          have : x - u = (‖x‖ - 1) • u := by rw [sub_smul, one_smul, ← hxu]
          rw [this, norm_smul, hunit x hx0, mul_one, Real.norm_eq_abs,
            abs_of_nonpos (by linarith)]; ring
        have hz : z = θ u := by
          refine eq_of_dist_tip_add_dist_eq (t := ‖x‖₊) (s := 1) (x := z) (y := θ u)
            (by exact_mod_cast hr) ?_
          rw [dist_tip_mk, dist_tip_mk, hd, hn]; simp
        show mk ‖x‖₊ (θ u) = f x
        rw [h, hz]

end MetricCone

end RicciGeometry
