module

public import RicciGeometry.Comparison.Theorem101
public import RicciGeometry.Analysis.SobolevPoincare

/-!
# Auxiliary facts for Theorem 10.1(2), (3)

Distance function and balls on a connected Riemannian manifold, finite real ball volumes, the
`k = 0` monotone ratio of Bishop–Gromov in the form `V(t) sⁿ ≤ V(s) tⁿ`, and the existence of points
at every distance on a noncompact complete connected manifold.
-/

@[expose] public section

noncomputable section

open Set Filter Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff Real Topology

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M]

/-- Membership in a ball in terms of the real distance function. -/
theorem mem_eball_ofReal_iff_distFn (p x : M) (t : ℝ) :
    x ∈ eball p (ENNReal.ofReal t) ↔ distFn p x < t := by
  rw [Metric.mem_eball, edist_comm, ENNReal.lt_ofReal_iff_toReal_lt (edist_ne_top_of_connectedSpace p x)]
  rfl

/-- The triangle inequality for `distFn`. -/
theorem distFn_le_add_distFn (p q x : M) : distFn p x ≤ distFn p q + distFn q x := by
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨edist_ne_top_of_connectedSpace p q, edist_ne_top_of_connectedSpace q x⟩) (edist_triangle p q x)
  rwa [ENNReal.toReal_add (edist_ne_top_of_connectedSpace p q)
    (edist_ne_top_of_connectedSpace q x)] at h

theorem distFn_comm_of_connected (p x : M) : distFn p x = distFn x p := by
  simp only [distFn, edist_comm]

/-- Real volume of a ball. -/
def ballVol (μ : Measure M) (p : M) (t : ℝ) : ℝ := (μ (eball p (ENNReal.ofReal t))).toReal

theorem ballVol_nonneg (μ : Measure M) (p : M) (t : ℝ) : 0 ≤ ballVol μ p t :=
  ENNReal.toReal_nonneg

theorem ballVol_mono {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M) {s t : ℝ}
    (h : s ≤ t) : ballVol μ p s ≤ ballVol μ p t :=
  ENNReal.toReal_mono (measure_eball_lt_top_of_connected hμ p t)
    (measure_mono (eball_subset_eball (ENNReal.ofReal_le_ofReal h)))

theorem ballVol_pos {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M) {t : ℝ}
    (ht : 0 < t) : 0 < ballVol μ p t :=
  ENNReal.toReal_pos (measure_eball_pos hμ p ht).ne' (measure_eball_lt_top_of_connected hμ p t)

/-- Bishop–Gromov for `Ric ≥ 0`: `V(t) sⁿ ≤ V(s) tⁿ` for `0 < s ≤ t`. -/
theorem ballVol_mul_pow_le (hn : 1 ≤ n) (hRic : RicciGE n M 0) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ballVol μ p t * s ^ n ≤ ballVol μ p s * t ^ n := by
  have hRic' : RicciGE n M (((n : ℝ) - 1) * 0) := by simpa using hRic
  have hA := antitoneOn_measure_eball_div_volModel_of_ricciGE hn hRic' hμ p
  have hv : ∀ s, volModel n 0 s = unitBallVolume n * s ^ n := volModel_zero_curv_eq hn
  have hω : 0 < unitBallVolume n := unitBallVolume_pos (Nat.cast_nonneg n)
  have ht : 0 < t := hs.trans_le hst
  have h := hA (show s ∈ {r | 0 < r ∧ (0 ≤ 0 ∨ r < π / √0)} from ⟨hs, Or.inl le_rfl⟩)
    (show t ∈ {r | 0 < r ∧ (0 ≤ 0 ∨ r < π / √0)} from ⟨ht, Or.inl le_rfl⟩) hst
  simp only at h
  have hne : μ (eball p (ENNReal.ofReal s)) / ENNReal.ofReal (volModel n 0 s) ≠ ⊤ := by
    refine ENNReal.div_ne_top (measure_eball_lt_top_of_connected hμ p s) ?_
    rw [hv]; exact (ENNReal.ofReal_pos.2 (mul_pos hω (pow_pos hs n))).ne'
  have h2 := ENNReal.toReal_mono hne h
  rw [ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_ofReal, ENNReal.toReal_ofReal,
    hv, hv] at h2
  · change ballVol μ p t / _ ≤ ballVol μ p s / _ at h2
    rw [div_le_div_iff₀ (mul_pos hω (pow_pos ht n)) (mul_pos hω (pow_pos hs n))] at h2
    have : unitBallVolume n * (ballVol μ p t * s ^ n) ≤ unitBallVolume n * (ballVol μ p s * t ^ n) := by
      linarith
    exact le_of_mul_le_mul_left this hω
  · rw [hv]; exact (mul_pos hω (pow_pos hs n)).le
  · rw [hv]; exact (mul_pos hω (pow_pos ht n)).le

/-- `1 - αⁿ ≤ n (1 - α)` for `α ∈ [0, 1]`. -/
theorem one_sub_pow_le (n : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1) : 1 - α ^ n ≤ n * (1 - α) := by
  have := one_add_mul_le_pow (a := -(1 - α)) (by linarith) n
  have e : 1 + -(1 - α) = α := by ring
  rw [e] at this
  linarith

variable (n) in
include n in
/-- On a noncompact complete connected manifold every distance occurs. -/
theorem exists_distFn_eq (hnc : ¬ CompactSpace M) (p : M) {R : ℝ} (hR : 0 ≤ R) :
    ∃ q : M, distFn p q = R := by
  have hun : ∃ x : M, R < distFn p x := by
    by_contra hcon
    simp only [not_exists, not_lt] at hcon
    apply hnc
    refine ⟨?_⟩
    have hc := isCompact_closedEBall_of_complete (n := n) p (r := ENNReal.ofReal R)
      ENNReal.ofReal_ne_top
    convert hc using 1
    refine (eq_univ_of_forall fun x ↦ ?_).symm
    rw [Metric.mem_closedEBall, edist_comm,
      ENNReal.le_ofReal_iff_toReal_le (edist_ne_top_of_connectedSpace p x) hR]
    exact hcon x
  obtain ⟨x, hx⟩ := hun
  have hcont : ContinuousOn (distFn p) univ := (continuous_distFn p).continuousOn
  have := isPreconnected_univ.intermediate_value (mem_univ p) (mem_univ x) hcont
  obtain ⟨q, -, hq⟩ := this ⟨by rw [distFn_self]; exact hR, hx.le⟩
  exact ⟨q, hq⟩

end RicciGeometry
