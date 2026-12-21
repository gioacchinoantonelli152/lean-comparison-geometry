module

public import RicciGeometry.GromovHausdorff.Convergence
public import IntermediateCurvature.Metric.GromovNets
public import IntermediateCurvature.Metric.ProductApprox

/-!
# Pointed limits: geodesy of the limit and change of base point

Two pieces of the limit-space API used by Theorem 16.2:

* `isGeodesicSpace_of_pointedGHCloseConverges` — a proper limit (weak diagonal form
  `PointedGHCloseConverges`, hence also Definition 9.6) of geodesic spaces is geodesic: the images
  of midpoints are approximate midpoints, and in a proper space approximate midpoints give exact
  ones (`IntermediateCurvature.exists_midpoint_of_approx`, `isGeodesicSpace_of_midpoints`).
* `PointedConverges.exists_recenter` — change of base point: if `(X i, x i) → (Y, y)`
  (`PointedConverges`, geodesic `Y`) and `y' ∈ Y`, there are `q i ∈ X i` with
  `(X i, q i) → (Y, y')` and `d(q i, x i) ≤ d(y, y') + 1` for large `i`
  (`IntermediateCurvature.GHClose.recenter` followed by Lemma C.4.1).
-/

@[expose] public section

open Set Metric Filter
open scoped Topology

noncomputable section

universe u v

namespace RicciGeometry

open IntermediateCurvature

variable {X : ℕ → Type u} {Y : Type v}

/-- **Limits of geodesic spaces are geodesic.** If the geodesic spaces `(X i, x i)` converge to
the proper metric space `(Y, y)` in the weak diagonal sense, then `Y` is a geodesic space. -/
theorem isGeodesicSpace_of_pointedGHCloseConverges [∀ i, PseudoMetricSpace (X i)]
    {x : ∀ i, X i} [MetricSpace Y] [ProperSpace Y] {y : Y}
    (hX : ∀ i, IsGeodesicSpace (X i)) (h : PointedGHCloseConverges x y) : IsGeodesicSpace Y := by
  obtain ⟨T, ε, f, hT, hε, hf⟩ := h
  refine isGeodesicSpace_of_midpoints (exists_midpoint_of_approx fun y₁ y₂ η hη ↦ ?_)
  set R₀ := max (dist y₁ y) (dist y₂ y) with hR₀
  have hev : ∀ᶠ i in atTop, (dist (f i (x i)) y ≤ ε i ∧
      DistortionLE (f i) (closedBall (x i) (T i)) (ε i) ∧
      ∀ w ∈ closedBall y (T i - ε i), ∃ a ∈ closedBall (x i) (T i), dist (f i a) w ≤ ε i) ∧
      2 * R₀ + 7 ≤ T i ∧ ε i ≤ min (η / 4) 1 :=
    hf.and ((hT.eventually_ge_atTop _).and (hε.eventually (ge_mem_nhds (by positivity))))
  obtain ⟨i, ⟨h1, h2, h3⟩, hTi, hεi⟩ := hev.exists
  have hε1 : ε i ≤ 1 := hεi.trans (min_le_right _ _)
  have hεη : ε i ≤ η / 4 := hεi.trans (min_le_left _ _)
  have hε0 : 0 ≤ ε i := dist_nonneg.trans h1
  have hR₁ : dist y₁ y ≤ R₀ := le_max_left _ _
  have hR₂ : dist y₂ y ≤ R₀ := le_max_right _ _
  have hR0 : 0 ≤ R₀ := dist_nonneg.trans hR₁
  obtain ⟨a₁, ha₁, hfa₁⟩ := h3 y₁ (mem_closedBall.2 (by linarith))
  obtain ⟨a₂, ha₂, hfa₂⟩ := h3 y₂ (mem_closedBall.2 (by linarith))
  have hxi : x i ∈ closedBall (x i) (T i) := mem_closedBall_self (by linarith)
  have hd₁ : dist a₁ (x i) ≤ R₀ + 3 * ε i := by
    have k := h2.dist_le ha₁ hxi
    linarith [dist_triangle4 (f i a₁) y₁ y (f i (x i)), dist_comm y (f i (x i))]
  have hd₂ : dist a₂ (x i) ≤ R₀ + 3 * ε i := by
    have k := h2.dist_le ha₂ hxi
    linarith [dist_triangle4 (f i a₂) y₂ y (f i (x i)), dist_comm y (f i (x i))]
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := hX i a₁ a₂
  set d := dist a₁ a₂ with hd
  have hd0 : 0 ≤ d := dist_nonneg
  have hmid : d / 2 ∈ Icc 0 d := ⟨by linarith, by linarith⟩
  have hm1 : dist a₁ (γ (d / 2)) = d / 2 := by
    have := hγ 0 ⟨le_rfl, hd0⟩ (d / 2) hmid
    rw [hγ0] at this
    rw [this, zero_sub, abs_neg, abs_of_nonneg (by linarith)]
  have hm2 : dist (γ (d / 2)) a₂ = d / 2 := by
    have := hγ (d / 2) hmid d ⟨hd0, le_rfl⟩
    rw [hγ1] at this
    rw [this, abs_of_nonpos (by linarith)]
    ring
  have hdd : d ≤ dist y₁ y₂ + 3 * ε i := by
    have k := h2.dist_le ha₁ ha₂
    linarith [dist_triangle4 (f i a₁) y₁ y₂ (f i a₂), dist_comm y₂ (f i a₂)]
  have hm : γ (d / 2) ∈ closedBall (x i) (T i) := by
    rw [mem_closedBall]
    have : d ≤ 2 * R₀ + 6 * ε i := by
      linarith [dist_triangle a₁ (x i) a₂, dist_comm (x i) a₂]
    linarith [dist_triangle (γ (d / 2)) a₁ (x i), dist_comm (γ (d / 2)) a₁]
  refine ⟨f i (γ (d / 2)), ?_, ?_⟩
  · have k := h2.dist_map_le ha₁ hm
    linarith [dist_triangle y₁ (f i a₁) (f i (γ (d / 2))), dist_comm y₁ (f i a₁)]
  · have k := h2.dist_map_le hm ha₂
    linarith [dist_triangle (f i (γ (d / 2))) (f i a₂) y₂]

/-- **Change of base point** for strong pointed convergence to a geodesic space. -/
theorem PointedConverges.exists_recenter [∀ i, PseudoMetricSpace (X i)] {x : ∀ i, X i}
    [PseudoMetricSpace Y] {y : Y} (hY : IsGeodesicSpace Y) (h : PointedConverges x y) (y' : Y) :
    ∃ q : ∀ i, X i, PointedConverges q y' ∧ ∀ᶠ i in atTop, dist (q i) (x i) ≤ dist y y' + 1 := by
  classical
  obtain ⟨T, ε, f, hT, hε, hf⟩ := h
  set D := dist y y' with hD
  have hD0 : 0 ≤ D := dist_nonneg
  -- good indices
  let P : ℕ → Prop := fun i ↦ IsPointedApprox (f i) (x i) y (T i) (ε i) ∧ 2 * D + 1 ≤ T i ∧
    ε i ≤ 1 / 3
  have hP : ∀ᶠ i in atTop, P i :=
    hf.and ((hT.eventually_ge_atTop _).and (hε.eventually (ge_mem_nhds (by norm_num))))
  have hq : ∀ i, ∃ q : X i, P i → q ∈ closedBall (x i) (T i) ∧ dist (f i q) y' ≤ ε i := by
    intro i
    by_cases hi : P i
    · obtain ⟨q, hq, hqy⟩ := hi.1.dense y' (mem_closedBall.2 (by
        rw [dist_comm]; linarith [hi.2.1]))
      exact ⟨q, fun _ ↦ ⟨hq, hqy⟩⟩
    · exact ⟨x i, fun h' ↦ absurd h' hi⟩
  choose q hq using hq
  set S : ℕ → ℝ := fun i ↦ T i - D - 3 * ε i
  have hS : Tendsto S atTop atTop := by
    have h3 : Tendsto (fun i ↦ -D - 3 * ε i) atTop (𝓝 (-D - 3 * 0)) :=
      tendsto_const_nhds.sub (hε.const_mul 3)
    have : Tendsto (fun i ↦ T i + (-D - 3 * ε i)) atTop atTop := hT.atTop_add h3
    refine this.congr fun i ↦ ?_
    simp only [S]; ring
  have hg : ∀ i, ∃ g : X i → Y, P i → 0 ≤ S i → IsPointedApprox g (q i) y' (S i) (7 * (6 * ε i)) ∧
      dist (q i) (x i) ≤ D + 3 * ε i := by
    intro i
    by_cases hi : P i ∧ 0 ≤ S i
    · have hc := (hi.1.1.ghClose (by linarith [hi.1.2.1])).recenter hY.hasApproxSegments
        (hq i hi.1).1 (hq i hi.1).2 hi.2 (by simp only [S]; linarith)
      obtain ⟨g, hg, -⟩ := hc.1.exists_isPointedApprox hY hi.2 le_rfl
      exact ⟨g, fun _ _ ↦ ⟨hg.mono (by unfold recenterConst; linarith), hc.2⟩⟩
    · exact ⟨fun _ ↦ y', fun h1 h2 ↦ absurd ⟨h1, h2⟩ hi⟩
  choose g hg using hg
  refine ⟨q, ⟨S, fun i ↦ 7 * (6 * ε i), g, hS, by simpa using (hε.const_mul 6).const_mul 7, ?_⟩, ?_⟩
  · filter_upwards [hP, hS.eventually_ge_atTop 0] with i hi hSi
    exact (hg i hi hSi).1
  · filter_upwards [hP, hS.eventually_ge_atTop 0] with i hi hSi
    have := (hg i hi hSi).2
    linarith [hi.2.2]

end RicciGeometry
