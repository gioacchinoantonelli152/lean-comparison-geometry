module

public import RicciGeometry.Analysis.SobolevPoincareBallLip

/-!
# Theorem 14.5 for locally Lipschitz functions on a ball

Interface form (not printed): `u` locally Lipschitz on `B_R(p)`
with `u` and `|∇u|` (Rademacher gradient) integrable on `B_R(p)`. This is the form needed by the
approximants of Definition 6.8 (Theorem 15.1).

Proof: on the compact `B̄_ρ(p) ⊆ B_R(p)`, `u` is Lipschitz
(`LocallyLipschitzOn.exists_lipschitzOnWith_of_compact`); McShane extension to a global Lipschitz
`f`, which agrees with `u` on the open ball `B_ρ(p)` (so also their gradients); the globally
Lipschitz case for `f` on `B_ρ(p)`; then the exhaustion `sobolev_poincare_of_ball_family`.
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

/-- The ball inequality at radius `ρ < R` for `u` locally Lipschitz on `B_R(p)`. -/
theorem ball_ineq_of_locallyLipschitzOn [CompleteSpace M] [ConnectedSpace M] (hn : 2 ≤ n)
    {k : ℝ} (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {u : M → ℝ} (p : M) {R : ℝ}
    (hu : LocallyLipschitzOn (eball p (ENNReal.ofReal R)) u) {ρ : ℝ} (hρ : 0 < ρ)
    (hρR : ρ < R) :
    IntegrableOn (fun x ↦ |u x - ⨍ y in eball p (ENNReal.ofReal ρ), u y ∂μ| ^
        ((n : ℝ) / ((n : ℝ) - 1))) (eball p (ENNReal.ofReal ρ)) μ ∧
      (⨍ x in eball p (ENNReal.ofReal ρ),
          |u x - ⨍ y in eball p (ENNReal.ofReal ρ), u y ∂μ| ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ)
          ^ (((n : ℝ) - 1) / n) ≤
        sobPoincConst n (k * ρ ^ 2) * ρ *
          ⨍ x in eball p (ENNReal.ofReal ρ), ‖rgrad (E := 𝔼 n) u x‖ ∂μ := by
  have hcpt : IsCompact (closedEBall p (ENNReal.ofReal ρ)) :=
    isCompact_closedEBall_of_complete n p ENNReal.ofReal_ne_top
  have hKV : closedEBall p (ENNReal.ofReal ρ) ⊆ eball p (ENNReal.ofReal R) := fun x hx ↦
    lt_of_le_of_lt (mem_closedEBall.1 hx) ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hρR)
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ≥0, LipschitzOnWith K' u (closedEBall p (ENNReal.ofReal ρ)) := by
    let _ : MetricSpace M := EMetricSpace.toMetricSpace (fun a b ↦ edist_ne_top_of_connected a b)
    exact (hu.mono hKV).exists_lipschitzOnWith_of_compact hcpt
  obtain ⟨f, hf, hfu⟩ := exists_lipschitzWith_extension
    (fun a b ↦ edist_ne_top_of_connected a b) hK'
  have hEq : EqOn f u (eball p (ENNReal.ofReal ρ)) := fun x hx ↦
    (hfu (eball_subset_closedEBall hx)).symm
  have hgEq : EqOn (fun x ↦ ‖rgrad (E := 𝔼 n) f x‖) (fun x ↦ ‖rgrad (E := 𝔼 n) u x‖)
      (eball p (ENNReal.ofReal ρ)) := fun x hx ↦ by
    simp only [rgrad_congr (Filter.eventuallyEq_of_mem (isOpen_eball.mem_nhds hx) hEq)]
  obtain ⟨hI, hA, hG⟩ := ball_ineq_of_eqOn (μ := μ) (q := (n : ℝ) / ((n : ℝ) - 1))
    isOpen_eball.measurableSet hEq hgEq
  have h3 := sobolev_poincare_of_lipschitzWith hn hk hRic hμ p hρ hf
  refine ⟨hI h3.1, ?_⟩
  rw [← hA, ← hG]
  exact h3.2

/-- **Theorem 14.5 for `u` locally Lipschitz on `B_R(p)`** (supporting, not
printed). `u` and `|∇u|` are integrable on `B_R(p)`; `rgrad` is the Rademacher a.e. gradient. -/
theorem sobolev_poincare_of_locallyLipschitzOn [CompleteSpace M] [ConnectedSpace M] (hn : 2 ≤ n)
    {k : ℝ} (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) {R : ℝ} (hR : 0 < R) {u : M → ℝ}
    (hu : LocallyLipschitzOn (eball p (ENNReal.ofReal R)) u)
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
    ball_ineq_of_locallyLipschitzOn hn hk hRic hμ p hu hρ hρR

end RicciGeometry
