module

public import RicciGeometry.BV.Cutoff
public import RicciGeometry.Analysis.SobolevDirichletAnnulus

/-!
# The cutoff of Corollary 15.10

`ballCutoff p R x = min (max (8 (9/8 - d(p,x)/R)) 0) 1`: `1` on `d ≤ R`, `0` on `d ≥ 9R/8`,
`(8/R)`-Lipschitz, with `∇ = 0` on the open sets `d < R` and `d > 9R/8`.

For a measurable `E ⊆ B_R(p)` and `u` locally Lipschitz, with `v = ramp ∘ u` and `w = cutoff · v`,
`‖∇ w‖ ≤ ‖∇ u‖ + (8/R) 1_{B̄_{9R/8}} ‖v - χ_E‖` a.e. and `‖w - χ_E‖ ≤ 1_{B̄_{9R/8}} ‖v - χ_E‖`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace RicciGeometry

/-- The cutoff between radii `R` and `9R/8`. -/
def ballCutoff {M : Type u} [EMetricSpace M] (p : M) (R : ℝ) (x : M) : ℝ :=
  ramp (R / 8) (-(9 * R / 8)) (-distFn p x)

section Basic

variable {M : Type u} [EMetricSpace M] [ConnectedSpace M] {p : M} {R : ℝ}

theorem ballCutoff_nonneg (p : M) (R : ℝ) (x : M) : 0 ≤ ballCutoff p R x := ramp_nonneg _ _ _

theorem ballCutoff_le_one (p : M) (R : ℝ) (x : M) : ballCutoff p R x ≤ 1 := ramp_le_one _ _ _

theorem ballCutoff_eq_one (hR : 0 < R) {x : M} (h : distFn p x ≤ R) : ballCutoff p R x = 1 :=
  ramp_eq_one (by linarith) (by positivity)

theorem ballCutoff_eq_zero (hR : 0 < R) {x : M} (h : 9 * R / 8 ≤ distFn p x) :
    ballCutoff p R x = 0 :=
  ramp_eq_zero (by linarith) (by positivity)

theorem lipschitzWith_ballCutoff (hR : 0 < R) :
    LipschitzWith (Real.toNNReal (R / 8)⁻¹) (ballCutoff p R) := by
  have h := (lipschitzWith_ramp (show 0 < R / 8 by positivity) (-(9 * R / 8))).comp
    (lipschitzWith_distFn p).neg
  rw [mul_one] at h
  exact h

theorem continuous_ballCutoff (hR : 0 < R) : Continuous (ballCutoff p R) :=
  (lipschitzWith_ballCutoff hR).continuous

theorem distFn_lt_iff {x : M} (hR : 0 < R) :
    distFn p x < R ↔ x ∈ eball p (ENNReal.ofReal R) := by
  rw [mem_eball, edist_comm, distFn, ← ENNReal.lt_ofReal_iff_toReal_lt
    (edist_ne_top_of_connectedSpace p x)]

theorem distFn_le_of_mem_closedEBall {x : M} {r : ℝ} (hr : 0 ≤ r)
    (h : x ∈ closedEBall p (ENNReal.ofReal r)) : distFn p x ≤ r := by
  rw [mem_closedEBall] at h
  rw [distFn, edist_comm]
  exact ENNReal.toReal_le_of_le_ofReal hr h

theorem lt_distFn_of_notMem_closedEBall {x : M} {r : ℝ} (hr : 0 ≤ r)
    (h : x ∉ closedEBall p (ENNReal.ofReal r)) : r < distFn p x := by
  rw [mem_closedEBall, not_le] at h
  rw [distFn, edist_comm p x]
  exact (ENNReal.ofReal_lt_iff_lt_toReal hr (edist_ne_top_of_connectedSpace x p)).1 h

end Basic

section Grad

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] {p : M} {R : ℝ}

theorem norm_rgrad_ballCutoff_le (hR : 0 < R) (x : M) :
    ‖rgrad (E := 𝔼 n) (ballCutoff p R) x‖ ≤ 8 / R := by
  have h := norm_rgrad_le_of_lipschitzWith (E := 𝔼 n) (f := ballCutoff p R)
    (lipschitzWith_ballCutoff (p := p) hR) x
  refine h.trans (le_of_eq ?_)
  rw [Real.coe_toNNReal _ (by positivity)]
  field_simp

theorem rgrad_ballCutoff_eq_zero_of_lt (hR : 0 < R) {x : M} (hx : distFn p x < R) :
    rgrad (E := 𝔼 n) (ballCutoff p R) x = 0 := by
  have hev : ∀ᶠ z in 𝓝 x, ballCutoff p R z = 1 := by
    filter_upwards [(continuous_distFn p).continuousAt.eventually (gt_mem_nhds hx)] with z hz
    exact ballCutoff_eq_one hR hz.le
  rw [rgrad_congr (g := fun _ ↦ (1 : ℝ)) hev]
  exact rgrad_const 1 x

theorem rgrad_ballCutoff_eq_zero_of_gt (hR : 0 < R) {x : M} (hx : 9 * R / 8 < distFn p x) :
    rgrad (E := 𝔼 n) (ballCutoff p R) x = 0 := by
  have hev : ∀ᶠ z in 𝓝 x, ballCutoff p R z = 0 := by
    filter_upwards [(continuous_distFn p).continuousAt.eventually (lt_mem_nhds hx)] with z hz
    exact ballCutoff_eq_zero hR hz.le
  rw [rgrad_congr (g := fun _ ↦ (0 : ℝ)) hev]
  exact rgrad_const 0 x

end Grad

end RicciGeometry
