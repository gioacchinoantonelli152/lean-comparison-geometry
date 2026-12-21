module

public import RicciGeometry.Comparison.Corollary1620Flat
public import RicciGeometry.GromovHausdorff.BallFlatLimit
public import RicciGeometry.Cone.TangentCone
public import RicciGeometry.Cone.VolumeConeFixedBalls

/-!
# Corollary 16.20: one Euclidean tangent cone implies all

Lecture notes, Corollary 16.20 (p. 100): "If one tangent cone at a point of a Ricci-limit space is
`ℝⁿ`, then all tangent cones at that point are `ℝⁿ`."

Readings: a *Ricci-limit space* is a proper
space `X` with a point `x` such that `(PointedComponent n (p i), base) → (X, x)` in the sense of
Definition 9.6 (`PointedGHConverges`) for complete Riemannian `n`-manifolds `M i` (not necessarily
connected, read on the component of `p i`) with `Ric ≥ −1` (`RicciGE n (M i) (-1)`, no factor
`n − 1`); *no* noncollapsing assumption. The normalization `−1` is immaterial. "`ℝⁿ`" is read with
the dimension `n` of the `M i`. A *tangent cone* at `x'` is `IsTangentCone X x' Y y`
(`Cone/TangentCone.lean`); "is `ℝⁿ`" is `Nonempty (Y ≃ᵢ 𝔼 n)`. No connectedness and no volume
measure is assumed.

Route: the Euclidean tangent cone gives, at a small scale `ρ`, a Euclidean-close unit ball of
`(X, ρ⁻¹ d)` at `x'`, hence of the rescaled manifolds `(M i, ρ⁻² g)` (recentred at `q i → x'`);
Corollary 16.19 (`flat_rescaled_pc`) gives `ε s`-flatness of all balls at all scales `s ≤ 1/4`;
limit-closedness (`pghEDist_eball_lt_of_weak_flat`) gives `2 ε s`-closeness of `B_s(x')` in `X`;
every tangent cone is a pointed limit of the `(X, r⁻¹ d, x')`, hence all its balls are `0`-close to
Euclidean balls for every `ε`, so it is `𝔼 n`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal

universe u v v' w

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- If `Y ≃ᵢ 𝔼 n`, every ball of `Y` is at pointed distance `0` from the Euclidean ball. -/
theorem pghEDist_eball_eq_zero_of_isometryEquiv {Y : Type v} [MetricSpace Y] {n : ℕ}
    (e : Y ≃ᵢ 𝔼 n) (y : Y) {R : ℝ} (hR : 0 < R) :
    pghEDist (EBall y R) (EBall (0 : 𝔼 n) R) (EBall.center y hR) (EBall.center 0 hR) = 0 := by
  have hφ : (e.trans (IsometryEquiv.addRight (-(e y)))) y = 0 := by simp
  have eq := pghEDist_congr (EBall.isometryEquivOf (e.trans (IsometryEquiv.addRight (-(e y)))) hφ R)
    (IsometryEquiv.refl (EBall (0 : 𝔼 n) R)) (EBall.center y hR) (EBall.center 0 hR)
  have hc : EBall.isometryEquivOf (e.trans (IsometryEquiv.addRight (-(e y)))) hφ R
      (EBall.center y hR) = EBall.center (0 : 𝔼 n) hR := Subtype.ext hφ
  rw [hc] at eq
  rw [← eq]
  exact pghEDist_self _

section Main

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]

/-- **Euclidean flatness of the limit around `x'` at all small scales** (the limit-closedness step
of the proof of Corollary 16.20). If a tangent cone at `x'` is isometric to `𝔼 n`, then for every
`ε > 0` there is `ρ > 0` with `d_pGH((B_t(x'), x'), (B_t(0), 0)) < 2 ε t` for all `0 < t < ρ/2`. -/
theorem flat_limit_of_euclidean_tangent_cone (hn : 1 ≤ n) (hRic : ∀ i, RicciGE n (M i) (-1))
    (p : ∀ i, M i) {X : Type w} [MetricSpace X] [ProperSpace X] {x : X}
    (hconv : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x) (x' : X)
    {Y₀ : Type v'} [MetricSpace Y₀] [ProperSpace Y₀] {y₀ : Y₀} (h₀ : IsTangentCone X x' Y₀ y₀)
    (e₀ : Y₀ ≃ᵢ 𝔼 n) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (t : ℝ) (ht : 0 < t), t < ρ / 2 →
      pghEDist (EBall x' t) (EBall (0 : 𝔼 n) t) (EBall.center x' ht) (EBall.center 0 ht) <
        ENNReal.ofReal (2 * ε * t) := by
  obtain ⟨δ, hδ, F⟩ := flat_rescaled_pc.{u} n hn hε
  have hXc := hconv.pointedGHCloseConverges
  have hXg : IsGeodesicSpace X :=
    isGeodesicSpace_of_pointedGHCloseConverges (fun i ↦ isGeodesicSpace_pointedComponent (p i)) hXc
  obtain ⟨q, hq, -⟩ := PointedConverges.exists_recenter hXg (hXc.pointedConverges hXg) x'
  have hqc := pointedGHCloseConverges_of_pointedConverges hq
  obtain ⟨r₀, hr₀, hr₀0, φ₀, hφ₀, hY₀⟩ := h₀
  have hY₀g : IsGeodesicSpace Y₀ :=
    isGeodesicSpace_of_pointedGHCloseConverges (fun j ↦ isGeodesicSpace_rescaled hXg)
      hY₀.pointedGHCloseConverges
  have hlim := tendsto_pghEDist_eball_of_pointedGHConverges hY₀
    (fun j ↦ (isGeodesicSpace_rescaled hXg).hasApproxSegments) hY₀g.hasApproxSegments one_pos
  have hδ2 : (0 : ℝ≥0∞) < ENNReal.ofReal (δ / 2) := ENNReal.ofReal_pos.2 (by positivity)
  have hr00 : Tendsto (fun j ↦ (n : ℝ) * r₀ (φ₀ j) ^ 2) atTop (𝓝 0) := by
    simpa using ((hr₀0.comp hφ₀.tendsto_atTop).pow 2).const_mul (n : ℝ)
  obtain ⟨j, hj1, hj2⟩ := ((hlim.eventually (gt_mem_nhds hδ2)).and
    (hr00.eventually (ge_mem_nhds hδ))).exists
  set ρ : ℝ := r₀ (φ₀ j) with hρdef
  have hρ : 0 < ρ := hr₀ _
  have hB1 : pghEDist (EBall (toRescaled ρ x') 1) (EBall (0 : 𝔼 n) 1) (EBall.center _ one_pos)
      (EBall.center 0 one_pos) < ENNReal.ofReal (δ / 2) := by
    have h0 := pghEDist_eball_eq_zero_of_isometryEquiv e₀ y₀ one_pos
    have := pghEDist_triangle (EBall.center (toRescaled ρ x') one_pos) (EBall.center y₀ one_pos)
      (EBall.center (0 : 𝔼 n) one_pos)
    rw [h0, add_zero] at this
    exact lt_of_le_of_lt this hj1
  -- the rescaled manifolds converge to the rescaled limit
  have hρ' := hqc.rescale hρ
  have hAg : ∀ i, HasApproxSegments (Rescaled ρ (PointedComponent n (p i))) := fun i ↦
    (isGeodesicSpace_rescaled (isGeodesicSpace_pointedComponent (p i))).hasApproxSegments
  have hBg : HasApproxSegments (Rescaled ρ X) := (isGeodesicSpace_rescaled hXg).hasApproxSegments
  have hlim2 := tendsto_pghEDist_eball_of_weak hρ' hAg hBg one_pos
  have hunit : ∀ᶠ i in atTop, pghEDist (EBall (toRescaled ρ (q i)) 1) (EBall (0 : 𝔼 n) 1)
      (EBall.center _ one_pos) (EBall.center 0 one_pos) < ENNReal.ofReal δ := by
    filter_upwards [hlim2.eventually (gt_mem_nhds hδ2)] with i hi
    have := pghEDist_triangle (EBall.center (toRescaled ρ (q i)) one_pos)
      (EBall.center (toRescaled ρ x') one_pos) (EBall.center (0 : 𝔼 n) one_pos)
    refine lt_of_le_of_lt this ?_
    calc _ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := ENNReal.add_lt_add hi hB1
      _ = ENNReal.ofReal δ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  have hflat : ∀ᶠ i in atTop, ∀ z : Rescaled ρ (PointedComponent n (p i)), ∀ (s : ℝ) (hs : 0 < s),
      dist (toRescaled ρ (q i)) z + s < 1 / 2 →
      pghEDist (EBall z s) (EBall (0 : 𝔼 n) s) (EBall.center z hs) (EBall.center 0 hs) <
        ENNReal.ofReal (ε * s) := by
    filter_upwards [hunit] with i hi z s hs hzs
    exact F (M i) (hRic i) (p i) ρ hρ hj2 (q i) hi z s hs hzs.le
  refine ⟨ρ, hρ, fun t ht htρ ↦ ?_⟩
  have hs : 0 < t / ρ := div_pos ht hρ
  have hs2 : t / ρ < 1 / 2 := by rw [div_lt_iff₀ hρ]; linarith
  have key := pghEDist_eball_lt_of_weak_flat hρ' hAg hBg (e := (0 : 𝔼 n)) (c₀ := 1 / 2) hε hflat
    (toRescaled ρ x') hs (by rw [dist_self]; linarith)
  have hρt : ρ * (t / ρ) = t := by field_simp
  rw [pghEDist_eball_toRescaled' x' hρ hs ht hρt n]
  have h2 : ENNReal.ofReal (2 * ε * t) = ENNReal.ofReal ρ * ENNReal.ofReal (2 * ε * (t / ρ)) := by
    rw [← ENNReal.ofReal_mul hρ.le]; congr 1; field_simp
  rw [h2]
  exact (ENNReal.mul_lt_mul_iff_right (by simpa using hρ) ENNReal.ofReal_ne_top).2 key

/-- **Corollary 16.20** (lecture notes, p. 100; Cheeger–Colding "Corollary II"). Let `(M i, p i)`
be complete Riemannian `n`-manifolds with `Ric ≥ −1` whose pointed components converge in the sense
of Definition 9.6 to `(X, x)` (a Ricci-limit space, no noncollapsing). If one tangent cone of `X`
at `x'` is isometric to `ℝⁿ`, then every tangent cone of `X` at `x'` is isometric to `ℝⁿ`. -/
theorem corollary_16_20 (hRic : ∀ i, RicciGE n (M i) (-1)) (p : ∀ i, M i)
    {X : Type w} [MetricSpace X] [ProperSpace X] {x : X}
    (hconv : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x) (x' : X)
    {Y₀ : Type v'} [MetricSpace Y₀] [ProperSpace Y₀] {y₀ : Y₀} (h₀ : IsTangentCone X x' Y₀ y₀)
    (e₀ : Nonempty (Y₀ ≃ᵢ 𝔼 n)) :
    ∀ (Y : Type v) [MetricSpace Y] [ProperSpace Y] (y : Y), IsTangentCone X x' Y y →
      Nonempty (Y ≃ᵢ 𝔼 n) := by
  intro Y _ _ y hY
  have hXc := hconv.pointedGHCloseConverges
  obtain ⟨r, hr, hr0, φ, hφ, hYc'⟩ := hY
  have hYc := hYc'.pointedGHCloseConverges
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `n = 0`: the components, hence `X` and `Y`, are points
    have hpt : ∀ i (z : PointedComponent 0 (p i)), z = PointedComponent.base 0 (p i) := by
      intro i z
      refine dist_le_zero.1 (le_of_eq ?_)
      rw [dist_pc, pcVal_base, eq_of_edist_ne_top_of_dim_zero
        (edist_pc_ne_top z (PointedComponent.base 0 (p i))), pcVal_base, edist_self,
        ENNReal.toReal_zero]
    have hX := hXc.eq_of_subsingleton hpt
    have hYs := hYc.eq_of_subsingleton fun j z ↦
      (show ofRescaled z = x' from (hX (ofRescaled z)).trans (hX x').symm)
    exact ⟨{ toFun := fun _ ↦ 0
             invFun := fun _ ↦ y
             left_inv := fun z ↦ (hYs z).symm
             right_inv := fun w ↦ Subsingleton.elim _ _
             isometry_toFun := fun a b ↦ by rw [hYs a, hYs b, edist_self, edist_self] }⟩
  obtain ⟨e₀⟩ := e₀
  have hXg : IsGeodesicSpace X :=
    isGeodesicSpace_of_pointedGHCloseConverges (fun i ↦ isGeodesicSpace_pointedComponent (p i)) hXc
  have hYg : IsGeodesicSpace Y :=
    isGeodesicSpace_of_pointedGHCloseConverges (fun j ↦ isGeodesicSpace_rescaled hXg) hYc
  refine exists_isometryEquiv_euclidean_of_pghEDist_eq_zero n y fun R hR ↦ ?_
  refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_)
  rw [zero_add]
  have hη' : (0 : ℝ) < η := by exact_mod_cast hη
  obtain ⟨ρ, hρ, hflat⟩ := flat_limit_of_euclidean_tangent_cone hn hRic p hconv x' h₀ e₀
    (ε := η / (4 * R)) (by positivity)
  have hlim := tendsto_pghEDist_eball_of_pointedGHConverges hYc'
    (fun j ↦ (isGeodesicSpace_rescaled hXg).hasApproxSegments) hYg.hasApproxSegments hR
  have hη2 : (0 : ℝ≥0∞) < ENNReal.ofReal (η / 2) := ENNReal.ofReal_pos.2 (by positivity)
  have hrR : Tendsto (fun j ↦ R * r (φ j)) atTop (𝓝 0) := by
    simpa using (hr0.comp hφ.tendsto_atTop).const_mul R
  obtain ⟨j, hj1, hj2⟩ := ((hlim.eventually (gt_mem_nhds hη2)).and
    (hrR.eventually (gt_mem_nhds (show (0 : ℝ) < ρ / 2 by positivity)))).exists
  have hrj : 0 < r (φ j) := hr _
  have hRr : 0 < r (φ j) * R := mul_pos hrj hR
  have hfl := hflat (r (φ j) * R) hRr (by linarith)
  rw [pghEDist_eball_toRescaled' x' hrj hR hRr rfl n] at hfl
  have h2 : ENNReal.ofReal (2 * (η / (4 * R)) * (r (φ j) * R)) =
      ENNReal.ofReal (r (φ j)) * ENNReal.ofReal (η / 2) := by
    rw [← ENNReal.ofReal_mul hrj.le]; congr 1; (field_simp; ring)
  rw [h2] at hfl
  have hfl' := (ENNReal.mul_lt_mul_iff_right (by simpa using hrj) ENNReal.ofReal_ne_top).1 hfl
  have htri := pghEDist_triangle (EBall.center y hR)
    (EBall.center (toRescaled (r (φ j)) x') hR) (EBall.center (0 : 𝔼 n) hR)
  have hc := pghEDist_comm (EBall.center (toRescaled (r (φ j)) x') hR) (EBall.center y hR)
  calc _ ≤ _ := htri
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) :=
        add_le_add (hc.le.trans hj1.le) hfl'.le
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    _ = (η : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal

end Main

end RicciGeometry
