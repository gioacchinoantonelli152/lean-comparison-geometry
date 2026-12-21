module

public import RicciGeometry

/-!
# Example: the Busemann function of a coordinate ray in `ℝⁿ`

Lecture notes, Example 12.9 (p. 65): for `γ(t) = (t, 0)`, `t ≥ 0`, in `ℝⁿ` and `x = (x₁, x′)`,
`b_t(x) = d(x, γ(t)) − t = √((x₁ − t)² + |x′|²) − t → −x₁` as `t → ∞`; hence `b_γ(x) = −x₁`.
Only the interface declarations `RicciGeometry.busemann` and `RicciGeometry.IsRay` are used.
-/

public section

open Filter Topology
open scoped NNReal

namespace RicciGeometryExamples

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The ray `t ↦ (t, 0)` of Example 12.9 in `ℝⁿ`, `n ≥ 1`. -/
noncomputable def coordRay {n : ℕ} (hn : 0 < n) (t : ℝ≥0) : 𝔼 n :=
  (t : ℝ) • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)

/-- `t ↦ (t, 0)` is a ray (Definition 12.3, metric reading). -/
theorem isRay_coordRay {n : ℕ} (hn : 0 < n) : RicciGeometry.IsRay (coordRay hn) := by
  intro s t
  rw [coordRay, coordRay, dist_eq_norm, ← sub_smul, norm_smul, EuclideanSpace.single, PiLp.norm_single]
  simp [Real.norm_eq_abs]

/-- `b_t(x) = √((x₁ − t)² + |x′|²) − t`, with `|x′|² = ∑_{i ≠ 1} xᵢ²` (Example 12.9). -/
theorem busemannApprox_coordRay {n : ℕ} (hn : 0 < n) (t : ℝ≥0) (x : 𝔼 n) :
    RicciGeometry.busemannApprox (coordRay hn) t x =
      √((x ⟨0, hn⟩ - t) ^ 2 + ∑ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), x i ^ 2) - t := by
  rw [RicciGeometry.busemannApprox_eq, EuclideanSpace.dist_eq]
  simp only [Real.dist_eq, sq_abs]
  congr 2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
  congr 1
  · simp [coordRay]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have : i ≠ ⟨0, hn⟩ := Finset.ne_of_mem_erase hi
    simp [coordRay, EuclideanSpace.single, this]

/-- **Example 12.9.** The Busemann function of the ray `t ↦ (t, 0)` in `ℝⁿ` is `b(x) = −x₁`. -/
theorem busemann_coordRay {n : ℕ} (hn : 0 < n) (x : 𝔼 n) :
    RicciGeometry.busemann (coordRay hn) x = -x ⟨0, hn⟩ := by
  set a : ℝ := x ⟨0, hn⟩ with ha
  set q : ℝ := ∑ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), x i ^ 2 with hq
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hlim : Tendsto (fun t : ℝ≥0 ↦ RicciGeometry.busemannApprox (coordRay hn) t x) atTop
      (𝓝 (-a)) := by
    have hc : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop :=
      NNReal.tendsto_coe_atTop.mpr tendsto_id
    have h0 : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ) - a) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-a) hc
    have h1 : Tendsto (fun t : ℝ≥0 ↦ 2 * ((t : ℝ) - a)) atTop atTop :=
      h0.const_mul_atTop (by norm_num)
    have hup : Tendsto (fun t : ℝ≥0 ↦ -a + q / (2 * ((t : ℝ) - a))) atTop (𝓝 (-a)) := by
      simpa using (tendsto_const_nhds (x := -a)).add (h1.const_div_atTop q)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · refine Eventually.of_forall fun t ↦ ?_
      rw [busemannApprox_coordRay]
      have : |a - t| ≤ √((a - t) ^ 2 + q) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith)
      have h2 : (t : ℝ) - a ≤ |a - t| := by rw [abs_sub_comm]; exact le_abs_self _
      linarith
    · filter_upwards [hc.eventually_gt_atTop (a + 1)] with t ht
      rw [busemannApprox_coordRay]
      have hpos : 0 < (t : ℝ) - a := by linarith
      have : √((a - t) ^ 2 + q) ≤ ((t : ℝ) - a) + q / (2 * ((t : ℝ) - a)) := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        have : ((t : ℝ) - a + q / (2 * ((t : ℝ) - a))) ^ 2 =
            (a - t) ^ 2 + q + (q / (2 * ((t : ℝ) - a))) ^ 2 := by
          field_simp
          ring
        rw [this]
        nlinarith [sq_nonneg (q / (2 * ((t : ℝ) - a)))]
      linarith
  exact hlim.limUnder_eq

end RicciGeometryExamples
