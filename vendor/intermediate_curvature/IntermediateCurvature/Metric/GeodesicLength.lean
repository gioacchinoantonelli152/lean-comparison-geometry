module

public import IntermediateCurvature.Metric.GHApprox

/-!
# Geodesic spaces are length spaces; transport along isometries and `ULift` (QS plan G1)

* `isLengthSpace_of_isGeodesicSpace`: a geodesic space is a length space (the unit-speed segment,
  reparametrised on `[0,1]`, has length `d(x,y)`).
* Transport along isometric equivalences `e : X ≃ᵢ Y`: `IsGeodesicSpace.of_isometryEquiv`,
  `ProperSpace.of_isometryEquiv`, and for pointed approximations
  `IsPointedApprox.isometryEquiv_comp` / `IsPointedApprox.comp_isometryEquiv`,
  `GHClose.isometryEquiv_comp` / `GHClose.comp_isometryEquiv`.
* `ULift`: `isometryEquivULift : Y ≃ᵢ ULift Y`, `ProperSpace (ULift Y)`, `isGeodesicSpace_ulift`
  (used by the universe transfer of the GEO lemma, `Metric/Geodesify.lean`).
-/

@[expose] public section

open Set Metric

noncomputable section

universe u v

namespace IntermediateCurvature

/-- **A geodesic space is a length space.** -/
theorem isLengthSpace_of_isGeodesicSpace {Y : Type*} [PseudoMetricSpace Y]
    (h : IsGeodesicSpace Y) : IsLengthSpace Y := by
  refine IsLengthSpace.of_forall_exists_lt fun x y r hr => ?_
  obtain ⟨γ, h0, h1, hγ⟩ := h x y
  set d := dist x y with hd
  have hd0 : 0 ≤ d := dist_nonneg
  let c : ℝ → Y := fun t => γ (t * d)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, s * d ∈ Icc 0 d := fun s hs =>
    ⟨mul_nonneg hs.1 hd0, by nlinarith [hs.2]⟩
  have hc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (c s) (c t) = |s - t| * d := by
    intro s hs t ht
    simp only [c]
    rw [hγ _ (hmem s hs) _ (hmem t ht), ← sub_mul, abs_mul, abs_of_nonneg hd0]
  have hc0 : c 0 = x := by simp [c, h0]
  have hc1 : c 1 = y := by simp [c, h1]
  refine ⟨c, ?_, hc0, hc1, ?_⟩
  · refine (LipschitzOnWith.of_dist_le_mul (K := ⟨d, hd0⟩) fun s hs t ht => ?_).continuousOn
    rw [hc s hs t ht, Real.dist_eq]
    exact le_of_eq (mul_comm _ _)
  · rw [eVariationOn_eq_of_constSpeed hc0 hc1 (by simpa [← hd] using hc)]
    exact hr

section Isometry

variable {X X' Y Y' : Type*} [PseudoMetricSpace X] [PseudoMetricSpace X'] [PseudoMetricSpace Y]
  [PseudoMetricSpace Y']

/-- Geodesic spaces are invariant under isometric equivalences. -/
theorem IsGeodesicSpace.of_isometryEquiv (e : Y ≃ᵢ Y') (h : IsGeodesicSpace Y) :
    IsGeodesicSpace Y' := by
  intro x y
  obtain ⟨γ, h0, h1, hγ⟩ := h (e.symm x) (e.symm y)
  rw [e.symm.dist_eq] at h1 hγ
  refine ⟨fun t => e (γ t), by simp [h0], by simp [h1], fun s hs t ht => ?_⟩
  rw [e.dist_eq]; exact hγ s hs t ht

/-- Proper spaces are invariant under isometric equivalences. -/
theorem ProperSpace.of_isometryEquiv [ProperSpace Y] (e : Y ≃ᵢ Y') : ProperSpace Y' :=
  ⟨fun y r => by
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← e.image_closedBall]
    exact (isCompact_closedBall x r).image e.continuous⟩

/-- Post-composition of a pointed approximation with an isometric equivalence. -/
theorem IsPointedApprox.isometryEquiv_comp (e : Y ≃ᵢ Y') {f : X → Y} {a : X} {b : Y} {T ε : ℝ}
    (h : IsPointedApprox f a b T ε) : IsPointedApprox (fun x => e (f x)) a (e b) T ε where
  mapsTo x hx := by rw [mem_closedBall, e.dist_eq]; exact h.mapsTo hx
  map_base := by rw [h.map_base]
  distortion x hx x' hx' := by rw [e.dist_eq]; exact h.distortion x hx x' hx'
  dense y hy := by
    obtain ⟨w, rfl⟩ := e.surjective y
    rw [mem_closedBall, e.dist_eq] at hy
    obtain ⟨x, hx, hxw⟩ := h.dense w hy
    exact ⟨x, hx, by rw [e.dist_eq]; exact hxw⟩

/-- Pre-composition of a pointed approximation with an isometric equivalence. -/
theorem IsPointedApprox.comp_isometryEquiv (e : X' ≃ᵢ X) {f : X → Y} {a : X'} {b : Y} {T ε : ℝ}
    (h : IsPointedApprox f (e a) b T ε) : IsPointedApprox (fun x => f (e x)) a b T ε where
  mapsTo x hx := h.mapsTo (by rw [mem_closedBall, e.dist_eq]; exact hx)
  map_base := h.map_base
  distortion x hx x' hx' := by
    rw [← e.dist_eq x x']
    exact h.distortion _ (by rw [mem_closedBall, e.dist_eq]; exact hx) _
      (by rw [mem_closedBall, e.dist_eq]; exact hx')
  dense y hy := by
    obtain ⟨x, hx, hxy⟩ := h.dense y hy
    obtain ⟨w, rfl⟩ := e.surjective x
    exact ⟨w, by rw [mem_closedBall, ← e.dist_eq]; exact hx, hxy⟩

/-- Post-composition of a `GHClose` map with an isometric equivalence. -/
theorem GHClose.isometryEquiv_comp (e : Y ≃ᵢ Y') {f : X → Y} {a : X} {b : Y} {T ε : ℝ}
    (h : GHClose f a b T ε) : GHClose (fun x => e (f x)) a (e b) T ε where
  dist_base := by rw [e.dist_eq]; exact h.dist_base
  distortion x hx x' hx' := by rw [e.dist_eq]; exact h.distortion x hx x' hx'
  dense y hy := by
    obtain ⟨w, rfl⟩ := e.surjective y
    rw [mem_closedBall, e.dist_eq] at hy
    obtain ⟨x, hx, hxw⟩ := h.dense w hy
    exact ⟨x, hx, by rw [e.dist_eq]; exact hxw⟩

/-- Pre-composition of a `GHClose` map with an isometric equivalence. -/
theorem GHClose.comp_isometryEquiv (e : X' ≃ᵢ X) {f : X → Y} {a : X'} {b : Y} {T ε : ℝ}
    (h : GHClose f (e a) b T ε) : GHClose (fun x => f (e x)) a b T ε where
  dist_base := h.dist_base
  distortion x hx x' hx' := by
    rw [← e.dist_eq x x']
    exact h.distortion _ (by rw [mem_closedBall, e.dist_eq]; exact hx) _
      (by rw [mem_closedBall, e.dist_eq]; exact hx')
  dense y hy := by
    obtain ⟨x, hx, hxy⟩ := h.dense y hy
    obtain ⟨w, rfl⟩ := e.surjective x
    exact ⟨w, by rw [mem_closedBall, ← e.dist_eq]; exact hx, hxy⟩

end Isometry

section ULift

variable {Y : Type u} [PseudoMetricSpace Y]

/-- `ULift.up` as an isometric equivalence. -/
def isometryEquivULift : Y ≃ᵢ ULift.{v} Y where
  toEquiv := Equiv.ulift.symm
  isometry_toFun := fun _ _ => rfl

@[simp] theorem isometryEquivULift_apply (y : Y) :
    isometryEquivULift.{u, v} y = ULift.up y := rfl

instance properSpace_ulift [ProperSpace Y] : ProperSpace (ULift.{v} Y) :=
  ProperSpace.of_isometryEquiv isometryEquivULift

theorem isGeodesicSpace_ulift (h : IsGeodesicSpace Y) : IsGeodesicSpace (ULift.{v} Y) :=
  h.of_isometryEquiv isometryEquivULift

end ULift

end IntermediateCurvature
