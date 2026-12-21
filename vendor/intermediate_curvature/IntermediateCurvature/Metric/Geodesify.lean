module

public import IntermediateCurvature.Metric.GromovMidpoint
public import IntermediateCurvature.Metric.GeodesicLength
public import IntermediateCurvature.Metric.RescaleGH

/-!
# The GEO lemma: finite spaces with approximate midpoints are close to geodesic spaces

* `GeoModelStatement R θ τ R' N`: every **finite** pointed metric space `(A, a₀)` **in `Type`**
  with `CoveredBy a₀ N` and `τ`-approximate midpoints on `B̄_{R'}(a₀)` has a pointed
  `θ`-approximation `B̄_R(a₀) → B̄_R(y)` into a proper geodesic space `(Y, y)` in `Type`.
  The statement quantifies over `Type` only, so it has no universe parameter.
* `exists_geoModel` (by contradiction and `gromovPrecompactness_of_midpoints`): for `θ > 0`
  there are `τ > 0` and `R' ≥ R` with `GeoModelStatement R θ τ R' N`.
* `geoTau R θ N`, `geoRad R θ N`: the chosen `τ`, `R'` (`Classical.choose` of a `Prop` mentioning
  only `Type`; universe-free). `geoTau_pos`, `le_geoRad`, `geoModel_spec`.
* **`exists_geodesic_model`**: the GEO lemma for finite `A : Type u` in **every universe**,
  transported through `GeoCopy A := Fin (Nat.card A)` (isometric copy, `geoCopyIso`) and `ULift`.
* **`exists_geodesic_model_scaled`**: the version at scale `t > 0`: covering
  function `N (R/t) (θ/t)`, midpoints `geoTau · t` on `B̄_{geoRad · t}(a₀)`, approximation at
  radius `R t` with error `θ t` (via `ScaledMetric t⁻¹ A` and `IsPointedApprox.scale`).
-/

@[expose] public section

open Set Metric Filter
open scoped Topology

noncomputable section

universe u

namespace IntermediateCurvature

/-! ### Transport of the hypotheses along isometric equivalences -/

section Transport

variable {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]

theorem CoveredBy.of_isometryEquiv (e : A ≃ᵢ B) {a₀ : A} {N : ℝ → ℝ → ℕ} (h : CoveredBy a₀ N) :
    CoveredBy (e a₀) N := by
  classical
  intro R θ hR hθ
  obtain ⟨s, hs, hcov⟩ := h R θ hR hθ
  refine ⟨s.image e, Finset.card_image_le.trans hs, ?_⟩
  rw [← e.image_closedBall]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 (hcov hx)
  refine mem_iUnion₂.2 ⟨e w, Finset.mem_image_of_mem e hw, ?_⟩
  rw [mem_closedBall, e.dist_eq]; exact hxw

theorem HasMidpointsOn.of_isometryEquiv (e : A ≃ᵢ B) {a₀ : A} {R τ : ℝ}
    (h : HasMidpointsOn (closedBall a₀ R) τ) : HasMidpointsOn (closedBall (e a₀) R) τ := by
  intro x hx y hy
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  rw [mem_closedBall, e.dist_eq] at hx hy
  obtain ⟨m, h1, h2⟩ := h x hx y hy
  exact ⟨e m, by rw [e.dist_eq, e.dist_eq]; exact h1, by rw [e.dist_eq, e.dist_eq]; exact h2⟩

end Transport

/-! ### The statement over `Type` and its constants -/

/-- **GEO model statement** (over `Type`). -/
def GeoModelStatement (R θ τ R' : ℝ) (N : ℝ → ℝ → ℕ) : Prop :=
  ∀ (A : Type) [MetricSpace A] [Finite A] (a₀ : A), CoveredBy a₀ N →
    HasMidpointsOn (closedBall a₀ R') τ →
    ∃ (Y : Type) (_ : MetricSpace Y), ProperSpace Y ∧ IsGeodesicSpace Y ∧
      ∃ (y : Y) (f : A → Y), IsPointedApprox f a₀ y R θ

/-- **The GEO lemma over `Type`**, by contradiction with Gromov precompactness. -/
theorem exists_geoModel (R θ : ℝ) (hθ : 0 < θ) (N : ℝ → ℝ → ℕ) :
    ∃ p : ℝ × ℝ, 0 < p.1 ∧ R ≤ p.2 ∧ GeoModelStatement R θ p.1 p.2 N := by
  by_contra hcon
  have h' : ∀ i : ℕ, ¬ GeoModelStatement R θ (1 / ((i : ℝ) + 1)) (R + i) N := fun i hi =>
    hcon ⟨(1 / ((i : ℝ) + 1), R + i), by positivity, by simp, hi⟩
  simp only [GeoModelStatement, not_forall, not_exists, not_and] at h'
  choose A instA finA a hcov hmid hno using h'
  obtain ⟨φ, Y, instY, y, -, hprop, hgeo, T, ε, f, hT, hε, hf⟩ :=
    gromovPrecompactness_of_midpoints (Z := A) a N (fun i => R + i) (fun i => 1 / ((i : ℝ) + 1))
      (tendsto_atTop_add_const_left _ R tendsto_natCast_atTop_atTop)
      tendsto_one_div_add_atTop_nhds_zero_nat hmid hcov
  have e1 : ∀ᶠ j in atTop, max R 0 ≤ T j := hT.eventually_ge_atTop _
  have e2 : ∀ᶠ j in atTop, ε j < θ / 7 := hε.eventually (gt_mem_nhds (by positivity))
  obtain ⟨j, hj1, hj2, hj3⟩ := (e1.and (e2.and hf)).exists
  have hT0 : 0 ≤ T j := (le_max_right R 0).trans hj1
  have hε0 : 0 ≤ ε j := hj3.nonneg hT0
  rcases lt_or_ge R 0 with hR | hR
  · refine hno (φ j) Y instY hprop hgeo y (fun _ => y) ⟨fun x hx => ?_, rfl, fun x hx => ?_,
      fun z hz => ?_⟩
    all_goals
      first
      | exact absurd (le_trans dist_nonneg (mem_closedBall.1 hx)) (not_le.2 hR)
      | exact absurd (le_trans dist_nonneg (mem_closedBall.1 hz)) (not_le.2 hR)
  · obtain ⟨g, hg, -⟩ := isPointedApprox_of_margin hgeo (by rw [hj3.map_base, dist_self]; exact hε0)
      hj3.distortion (by simpa using hj3.dense) le_rfl hR (by linarith [le_max_left R 0])
    exact hno (φ j) Y instY hprop hgeo y g (hg.mono (by linarith))

/-- The GEO midpoint accuracy `τ` (universe-free; `1` if `θ ≤ 0`). -/
def geoTau (R θ : ℝ) (N : ℝ → ℝ → ℕ) : ℝ :=
  if h : 0 < θ then (exists_geoModel R θ h N).choose.1 else 1

/-- The GEO midpoint radius `R' ≥ R` (universe-free; `R` if `θ ≤ 0`). -/
def geoRad (R θ : ℝ) (N : ℝ → ℝ → ℕ) : ℝ :=
  if h : 0 < θ then (exists_geoModel R θ h N).choose.2 else R

theorem geoTau_pos (R θ : ℝ) (N : ℝ → ℝ → ℕ) : 0 < geoTau R θ N := by
  unfold geoTau
  split_ifs with h
  · exact (exists_geoModel R θ h N).choose_spec.1
  · exact one_pos

theorem le_geoRad (R θ : ℝ) (N : ℝ → ℝ → ℕ) : R ≤ geoRad R θ N := by
  unfold geoRad
  split_ifs with h
  · exact (exists_geoModel R θ h N).choose_spec.2.1
  · exact le_rfl

theorem geoModel_spec {R θ : ℝ} (hθ : 0 < θ) (N : ℝ → ℝ → ℕ) :
    GeoModelStatement R θ (geoTau R θ N) (geoRad R θ N) N := by
  unfold geoTau geoRad
  simp only [hθ, ↓reduceDIte]
  exact (exists_geoModel R θ hθ N).choose_spec.2.2

/-! ### Transfer to every universe -/

/-- An isometric copy of a finite metric space in `Type`. -/
def GeoCopy (A : Type u) [Finite A] : Type := Fin (Nat.card A)

/-- The identification `A ≃ GeoCopy A`. -/
def geoCopyEquiv (A : Type u) [Finite A] : A ≃ GeoCopy A := Finite.equivFin A

instance (A : Type u) [MetricSpace A] [Finite A] : MetricSpace (GeoCopy A) :=
  MetricSpace.induced (geoCopyEquiv A).symm (geoCopyEquiv A).symm.injective ‹_›

instance (A : Type u) [Finite A] : Finite (GeoCopy A) := inferInstanceAs (Finite (Fin _))

/-- `A ≃ᵢ GeoCopy A`. -/
def geoCopyIso (A : Type u) [MetricSpace A] [Finite A] : A ≃ᵢ GeoCopy A where
  toEquiv := geoCopyEquiv A
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    show dist ((geoCopyEquiv A).symm (geoCopyEquiv A x))
      ((geoCopyEquiv A).symm (geoCopyEquiv A y)) = dist x y
    simp

/-- **The GEO lemma, every universe.** A finite pointed metric space `(A, a₀)` with
`CoveredBy a₀ N` and `geoTau`-approximate midpoints on `B̄_{geoRad}(a₀)` has a pointed
`θ`-approximation `B̄_R(a₀) → B̄_R(y)` into a proper geodesic space `(Y, y)` in the same
universe. -/
theorem exists_geodesic_model {R θ : ℝ} (hθ : 0 < θ) (N : ℝ → ℝ → ℕ) {A : Type u}
    [MetricSpace A] [Finite A] (a₀ : A) (hN : CoveredBy a₀ N)
    (hmid : HasMidpointsOn (closedBall a₀ (geoRad R θ N)) (geoTau R θ N)) :
    ∃ (Y : Type u) (_ : MetricSpace Y), ProperSpace Y ∧ IsGeodesicSpace Y ∧
      ∃ (y : Y) (f : A → Y), IsPointedApprox f a₀ y R θ := by
  set e := geoCopyIso A
  obtain ⟨Y, instY, hprop, hgeo, y, f, hf⟩ := geoModel_spec hθ N (GeoCopy A) (e a₀)
    (hN.of_isometryEquiv e) (hmid.of_isometryEquiv e)
  exact ⟨ULift.{u} Y, inferInstance, properSpace_ulift, isGeodesicSpace_ulift hgeo,
    ULift.up y, fun x => ULift.up (f (e x)),
    (hf.comp_isometryEquiv e).isometryEquiv_comp isometryEquivULift⟩

/-- **The GEO lemma at scale `t > 0`.** -/
theorem exists_geodesic_model_scaled {R θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t) (N : ℝ → ℝ → ℕ)
    {A : Type u} [MetricSpace A] [Finite A] (a₀ : A)
    (hN : CoveredBy a₀ (fun R' θ' => N (R' / t) (θ' / t)))
    (hmid : HasMidpointsOn (closedBall a₀ (geoRad R θ N * t)) (geoTau R θ N * t)) :
    ∃ (Y : Type u) (_ : MetricSpace Y), ProperSpace Y ∧ IsGeodesicSpace Y ∧
      ∃ (y : Y) (f : A → Y), IsPointedApprox f a₀ y (R * t) (θ * t) := by
  have : Fact (0 < t⁻¹) := ⟨inv_pos.2 ht⟩
  have : Fact (0 < t) := ⟨ht⟩
  have : Finite (ScaledMetric t⁻¹ A) := inferInstanceAs (Finite A)
  have hN' : CoveredBy (ScaledMetric.toScaled t⁻¹ a₀) N := by
    classical
    intro R' θ' hR' hθ'
    obtain ⟨s, hs, hcov⟩ := hN (R' * t) (θ' * t) (by positivity) (by positivity)
    simp only [mul_div_cancel_right₀ _ ht.ne'] at hs
    refine ⟨s.image (ScaledMetric.toScaled t⁻¹), Finset.card_image_le.trans hs, fun x hx => ?_⟩
    rw [mem_closedBall, ScaledMetric.dist_scaled] at hx
    simp only [ScaledMetric.ofScaled_toScaled] at hx
    have hx2 := (inv_mul_le_iff₀ ht).1 hx
    have hx' : ScaledMetric.ofScaled x ∈ closedBall a₀ (R' * t) := by
      rw [mem_closedBall]; linarith
    obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 (hcov hx')
    refine mem_iUnion₂.2 ⟨ScaledMetric.toScaled t⁻¹ w, Finset.mem_image_of_mem _ hw, ?_⟩
    rw [mem_closedBall, ScaledMetric.dist_scaled]
    simp only [ScaledMetric.ofScaled_toScaled]
    rw [mem_closedBall] at hxw
    rw [inv_mul_le_iff₀ ht]
    linarith
  have hmid' : HasMidpointsOn (closedBall (ScaledMetric.toScaled t⁻¹ a₀) (geoRad R θ N))
      (geoTau R θ N) := by
    intro x hx y hy
    rw [mem_closedBall, ScaledMetric.dist_scaled] at hx hy
    simp only [ScaledMetric.ofScaled_toScaled] at hx hy
    have hx2 := (inv_mul_le_iff₀ ht).1 hx
    have hy2 := (inv_mul_le_iff₀ ht).1 hy
    obtain ⟨m, h1, h2⟩ := hmid (ScaledMetric.ofScaled x) (by rw [mem_closedBall]; linarith)
      (ScaledMetric.ofScaled y) (by rw [mem_closedBall]; linarith)
    have key : ∀ d : ℝ, t⁻¹ * (d / 2 + geoTau R θ N * t) = t⁻¹ * d / 2 + geoTau R θ N := by
      intro d; field_simp
    refine ⟨ScaledMetric.toScaled t⁻¹ m, ?_, ?_⟩
    · rw [ScaledMetric.dist_scaled, ScaledMetric.dist_scaled]
      simp only [ScaledMetric.ofScaled_toScaled]
      have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 ht.le)
      linarith [key (dist (ScaledMetric.ofScaled x) (ScaledMetric.ofScaled y))]
    · rw [ScaledMetric.dist_scaled, ScaledMetric.dist_scaled]
      simp only [ScaledMetric.ofScaled_toScaled]
      have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 ht.le)
      linarith [key (dist (ScaledMetric.ofScaled x) (ScaledMetric.ofScaled y))]
  obtain ⟨Y, instY, hprop, hgeo, y, f, hf⟩ :=
    exists_geodesic_model hθ N (A := ScaledMetric t⁻¹ A) (ScaledMetric.toScaled t⁻¹ a₀) hN' hmid'
  have hφ : ∀ a b : A, dist a b = t * dist (ScaledMetric.toScaled t⁻¹ a)
      (ScaledMetric.toScaled t⁻¹ b) := by
    intro a b
    rw [ScaledMetric.dist_toScaled, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  have hg := hf.scale (φ := ScaledMetric.toScaled t⁻¹) (ψ := ScaledMetric.toScaled t) ht
    ScaledMetric.toScaled_surjective hφ ScaledMetric.toScaled_surjective
    (fun a b => ScaledMetric.dist_toScaled a b)
  rw [mul_comm R, mul_comm θ]
  exact ⟨ScaledMetric t Y, inferInstance, inferInstance, ScaledMetric.isGeodesicSpace_scaled hgeo,
    _, _, hg⟩

end IntermediateCurvature
