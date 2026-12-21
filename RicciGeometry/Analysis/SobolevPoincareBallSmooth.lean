module

public import RicciGeometry.Analysis.SobolevPoincareBallFamily
public import IntermediateCurvature.Analysis.LipSmoothing3

/-!
# Theorem 14.5, second sentence

Lecture notes, p. 84: "smoothness of `u` on `B_R(p)` coupled with `∫_{B_R(p)} |∇u| + |u| < ∞` is
actually enough" (the printed statement omits `< ∞`). `u` is `C^∞` on the open
ball, `u` and `|∇u|` are integrable on it, and the conclusion includes integrability of the left side
(otherwise the Bochner junk value `0` could make it vacuous).

Proof: for `ρ < R`, `exists_global_eq_near` gives a smooth `F'` equal to `u` near
the closed ball `B̄_ρ(p)`; `sobolev_poincare` for `F'`, then `sobolev_poincare_of_ball_family`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace RicciGeometry

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- Transfer of the ball inequality along a function agreeing with `u` (and `rgrad`) on the ball. -/
theorem ball_ineq_of_eqOn {μ : Measure M} {s : Set M} (hs : MeasurableSet s) {u F : M → ℝ} {q : ℝ}
    (hF : EqOn F u s) (hg : EqOn (fun x ↦ ‖rgrad (E := 𝔼 n) F x‖)
      (fun x ↦ ‖rgrad (E := 𝔼 n) u x‖) s) :
    (IntegrableOn (fun x ↦ |F x - ⨍ y in s, F y ∂μ| ^ q) s μ →
      IntegrableOn (fun x ↦ |u x - ⨍ y in s, u y ∂μ| ^ q) s μ) ∧
    (⨍ x in s, |F x - ⨍ y in s, F y ∂μ| ^ q ∂μ = ⨍ x in s, |u x - ⨍ y in s, u y ∂μ| ^ q ∂μ) ∧
    (⨍ x in s, ‖rgrad (E := 𝔼 n) F x‖ ∂μ = ⨍ x in s, ‖rgrad (E := 𝔼 n) u x‖ ∂μ) := by
  have hm : ⨍ y in s, F y ∂μ = ⨍ y in s, u y ∂μ := by
    simp only [setAverage_eq, setIntegral_congr_fun hs hF]
  have h2 : EqOn (fun x ↦ |F x - ⨍ y in s, F y ∂μ| ^ q) (fun x ↦ |u x - ⨍ y in s, u y ∂μ| ^ q) s :=
    fun x hx ↦ by simp only [hF hx, hm]
  refine ⟨fun h ↦ h.congr_fun h2 hs, ?_, ?_⟩
  · have key : ∀ c : ℝ, ⨍ x in s, |F x - c| ^ q ∂μ = ⨍ x in s, |u x - c| ^ q ∂μ := fun c ↦ by
      have h3 : EqOn (fun x ↦ |F x - c| ^ q) (fun x ↦ |u x - c| ^ q) s := fun x hx ↦ by
        simp only [hF hx]
      simp only [setAverage_eq, setIntegral_congr_fun hs h3]
    rw [hm]; exact key _
  · simp only [setAverage_eq, setIntegral_congr_fun hs hg]

/-- The ball inequality at radius `ρ < R` for `u` smooth on `B_R(p)`. -/
theorem ball_ineq_of_contMDiffOn [CompleteSpace M] [ConnectedSpace M] (hn : 2 ≤ n) {k : ℝ}
    (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {u : M → ℝ} (p : M) {R : ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ u (eball p (ENNReal.ofReal R))) {ρ : ℝ} (hρ : 0 < ρ)
    (hρR : ρ < R) :
    IntegrableOn (fun x ↦ |u x - ⨍ y in eball p (ENNReal.ofReal ρ), u y ∂μ| ^
        ((n : ℝ) / ((n : ℝ) - 1))) (eball p (ENNReal.ofReal ρ)) μ ∧
      (⨍ x in eball p (ENNReal.ofReal ρ),
          |u x - ⨍ y in eball p (ENNReal.ofReal ρ), u y ∂μ| ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ)
          ^ (((n : ℝ) - 1) / n) ≤
        sobPoincConst n (k * ρ ^ 2) * ρ *
          ⨍ x in eball p (ENNReal.ofReal ρ), ‖rgrad (E := 𝔼 n) u x‖ ∂μ := by
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hcpt : IsCompact (closedEBall p (ENNReal.ofReal ρ)) :=
    isCompact_closedEBall_of_complete n p ENNReal.ofReal_ne_top
  have hKV : closedEBall p (ENNReal.ofReal ρ) ⊆ eball p (ENNReal.ofReal R) := fun x hx ↦
    lt_of_le_of_lt (mem_closedEBall.1 hx) ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hρR)
  obtain ⟨F, hF, -, -, hFe⟩ := exists_global_eq_near isOpen_eball hcpt hKV hu
  have hEq : EqOn F u (eball p (ENNReal.ofReal ρ)) := fun x hx ↦
    (hFe x (eball_subset_closedEBall hx)).eq_of_nhds
  have hgEq : EqOn (fun x ↦ ‖rgrad (E := 𝔼 n) F x‖) (fun x ↦ ‖rgrad (E := 𝔼 n) u x‖)
      (eball p (ENNReal.ofReal ρ)) := fun x hx ↦ by
    simp only [rgrad_congr (hFe x (eball_subset_closedEBall hx))]
  obtain ⟨hI, hA, hG⟩ := ball_ineq_of_eqOn (μ := μ) (q := (n : ℝ) / ((n : ℝ) - 1))
    isOpen_eball.measurableSet hEq hgEq
  have hsp := sobolev_poincare hn hk hRic hμ hF p hρ
  have hFc : Continuous F := hF.continuous
  have hint : IntegrableOn (fun x ↦ |F x - ⨍ y in eball p (ENNReal.ofReal ρ), F y ∂μ| ^
      ((n : ℝ) / ((n : ℝ) - 1))) (eball p (ENNReal.ofReal ρ)) μ := by
    have hc : Continuous fun x ↦ |F x - ⨍ y in eball p (ENNReal.ofReal ρ), F y ∂μ| ^
        ((n : ℝ) / ((n : ℝ) - 1)) :=
      (continuous_abs.comp (hFc.sub continuous_const)).rpow_const fun _ ↦
        Or.inr (le_trans zero_le_one (one_le_hedbergExp hn))
    exact (hc.continuousOn.integrableOn_compact hcpt).mono_set eball_subset_closedEBall
  refine ⟨hI hint, ?_⟩
  rw [← hA, ← hG]
  exact hsp

/-- **Theorem 14.5, second sentence** (lecture notes, p. 84): smoothness of `u` on `B_R(p)` together
with `∫_{B_R(p)} (|∇u| + |u|) < ∞` is enough; then `|u − u_B|^{n/(n−1)}` is integrable on `B_R(p)` and
`(⨍_{B_R(p)} |u − u_B|^{n/(n−1)})^{(n−1)/n} ≤ C(n, kR²) R ⨍_{B_R(p)} |∇u|`. -/
theorem sobolev_poincare_of_contMDiffOn [CompleteSpace M] [ConnectedSpace M] (hn : 2 ≤ n)
    {k : ℝ} (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) {R : ℝ} (hR : 0 < R) {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ u (eball p (ENNReal.ofReal R)))
    (hui : IntegrableOn u (eball p (ENNReal.ofReal R)) μ)
    (hgi : IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) u x‖) (eball p (ENNReal.ofReal R)) μ) :
    IntegrableOn (fun x ↦ |u x - ⨍ y in eball p (ENNReal.ofReal R), u y ∂μ| ^
        ((n : ℝ) / ((n : ℝ) - 1))) (eball p (ENNReal.ofReal R)) μ ∧
      (⨍ x in eball p (ENNReal.ofReal R),
          |u x - ⨍ y in eball p (ENNReal.ofReal R), u y ∂μ| ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ)
          ^ (((n : ℝ) - 1) / n) ≤
        sobPoincConst n (k * R ^ 2) * R *
          ⨍ x in eball p (ENNReal.ofReal R), ‖rgrad (E := 𝔼 n) u x‖ ∂μ :=
  sobolev_poincare_of_ball_family hn hk hμ p hR hui hgi fun _ hρ hρR ↦
    ball_ineq_of_contMDiffOn hn hk hRic hμ p hu hρ hρR

end RicciGeometry
