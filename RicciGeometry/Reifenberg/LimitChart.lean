module

public import RicciGeometry.Comparison.Corollary1620
public import RicciGeometry.Reifenberg.Scaled

/-!
# Bi-Hölder charts near a Euclidean-tangent-cone point of a Ricci limit

Derived consequence (not printed in the notes) of Corollary 16.19/16.20
(neighbourhood flatness of the limit, via limit-closedness of ball flatness) and the scaled
Reifenberg theorem `reifenberg_interior_scaled`. If one tangent cone of the Ricci-limit space `X` at
`x'` is isometric to `𝔼 n`, there is a bi-Hölder embedding of a Euclidean ball into `X` whose range
contains a ball about `x'`. No noncollapsing hypothesis, no connectedness; no uniformity of the
constants is claimed.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal

universe u v' w

namespace RicciGeometry

open IntermediateCurvature ReifenbergCheegerColding

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Main

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]

/-- **Euclidean flatness of the limit in a neighbourhood of `x'` at all small scales.** If a tangent
cone at `x'` is isometric to `𝔼 n`, then for every `ε > 0` there is `ρ > 0` with
`d_pGH((B_t(z), z), (B_t(0), 0)) < 2 ε t` whenever `d(x', z) + t < ρ / 2`. -/
theorem flat_limit_nbhd_of_euclidean_tangent_cone (hn : 1 ≤ n)
    (hRic : ∀ i, RicciGE n (M i) (-1))
    (p : ∀ i, M i) {X : Type w} [MetricSpace X] [ProperSpace X] {x : X}
    (hconv : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x) (x' : X)
    {Y₀ : Type v'} [MetricSpace Y₀] [ProperSpace Y₀] {y₀ : Y₀} (h₀ : IsTangentCone X x' Y₀ y₀)
    (e₀ : Y₀ ≃ᵢ 𝔼 n) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (z : X) (t : ℝ) (ht : 0 < t), dist x' z + t < ρ / 2 →
      pghEDist (EBall z t) (EBall (0 : 𝔼 n) t) (EBall.center z ht) (EBall.center 0 ht) <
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
  refine ⟨ρ, hρ, fun z t ht hzt ↦ ?_⟩
  have hs : 0 < t / ρ := div_pos ht hρ
  have hρt : ρ * (t / ρ) = t := by field_simp
  have hd : dist (toRescaled ρ x') (toRescaled ρ z) = ρ⁻¹ * dist x' z := dist_toRescaled hρ _ _
  have hxs : dist (toRescaled ρ x') (toRescaled ρ z) + t / ρ < 1 / 2 := by
    rw [hd, div_eq_inv_mul, ← mul_add]
    have := mul_lt_mul_of_pos_left hzt (inv_pos.2 hρ)
    have e : ρ⁻¹ * (ρ / 2) = 1 / 2 := by field_simp
    linarith
  have key := pghEDist_eball_lt_of_weak_flat hρ' hAg hBg (e := (0 : 𝔼 n)) (c₀ := 1 / 2) hε hflat
    (toRescaled ρ z) hs hxs
  rw [pghEDist_eball_toRescaled' z hρ hs ht hρt n]
  have h2 : ENNReal.ofReal (2 * ε * t) = ENNReal.ofReal ρ * ENNReal.ofReal (2 * ε * (t / ρ)) := by
    rw [← ENNReal.ofReal_mul hρ.le]; congr 1; field_simp
  rw [h2]
  exact (ENNReal.mul_lt_mul_iff_right (by simpa using hρ) ENNReal.ofReal_ne_top).2 key

end Main

end RicciGeometry
