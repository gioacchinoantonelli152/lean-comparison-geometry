module

public import RicciGeometry.Hodge.GardingBound
public import RicciGeometry.HodgeAnalysis.HarmonicPart

/-!
# The polarized Hodge Dirichlet form

`solveDirichlet μ p β φ = ∫ ⟨dβ, dφ⟩` for `p = 0` and `∫ (⟨dβ, dφ⟩ + ⟨δβ, δφ⟩)` for `p ≥ 1`; on the
diagonal it is `hodgeDirichlet`.  Bilinearity, symmetry and positivity on smooth forms of a closed
manifold, and the Cauchy–Schwarz consequence: a smooth `φ` with `hodgeDirichlet μ p φ = 0` has
`solveDirichlet μ p β φ = 0` for every smooth `β`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

open IntermediateCurvature (IsRiemannianVolume)

universe u

set_option linter.unusedSectionVars false

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- The pointwise integrand of the polarized Hodge Dirichlet form. -/
def solveIntegrand : (p : ℕ) → Form (𝔼 n) M p → Form (𝔼 n) M p → M → ℝ
  | 0, β, φ, x => formInner (formD β x) (formD φ x)
  | _ + 1, β, φ, x => formInner (formD β x) (formD φ x) + formInner (codiff β x) (codiff φ x)

/-- The **polarized Hodge Dirichlet form** `D(β, φ) = ∫ ⟨dβ, dφ⟩ (+ ∫ ⟨δβ, δφ⟩ in degree ≥ 1)`. -/
def solveDirichlet (μ : Measure M) (p : ℕ) (β φ : Form (𝔼 n) M p) : ℝ :=
  ∫ x, solveIntegrand p β φ x ∂μ

theorem solveDirichlet_self (p : ℕ) (β : Form (𝔼 n) M p) :
    solveDirichlet μ p β β = hodgeDirichlet μ p β := by
  cases p <;> rfl

theorem solveIntegrand_comm (p : ℕ) (β φ : Form (𝔼 n) M p) (x : M) :
    solveIntegrand p β φ x = solveIntegrand p φ β x := by
  cases p with
  | zero => simp only [solveIntegrand, formInner_comm (formD β x)]
  | succ p => simp only [solveIntegrand, formInner_comm (formD β x), formInner_comm (codiff β x)]

theorem solveDirichlet_comm (p : ℕ) (β φ : Form (𝔼 n) M p) :
    solveDirichlet μ p β φ = solveDirichlet μ p φ β :=
  integral_congr_ae (Eventually.of_forall fun x ↦ solveIntegrand_comm p β φ x)

theorem solveIntegrand_self_nonneg (p : ℕ) (β : Form (𝔼 n) M p) (x : M) :
    0 ≤ solveIntegrand p β β x := by
  cases p
  · exact formInner_self_nonneg _
  · exact add_nonneg (formInner_self_nonneg _) (formInner_self_nonneg _)

theorem solveDirichlet_self_nonneg (p : ℕ) (β : Form (𝔼 n) M p) :
    0 ≤ solveDirichlet μ p β β :=
  integral_nonneg fun x ↦ solveIntegrand_self_nonneg p β x

theorem solveIntegrand_add_left (p : ℕ) {a b : Form (𝔼 n) M p} (ha : IsSmoothForm a)
    (hb : IsSmoothForm b) (c : Form (𝔼 n) M p) (x : M) :
    solveIntegrand p (a + b) c x = solveIntegrand p a c x + solveIntegrand p b c x := by
  cases p with
  | zero => simp only [solveIntegrand, formD_add ha hb, Pi.add_apply, formInner_add_left]
  | succ p =>
    simp only [solveIntegrand, formD_add ha hb, codiff_add ha hb, Pi.add_apply, formInner_add_left]
    ring

theorem solveIntegrand_smul_left (p : ℕ) {a : Form (𝔼 n) M p} (ha : IsSmoothForm a) (t : ℝ)
    (c : Form (𝔼 n) M p) (x : M) :
    solveIntegrand p (t • a) c x = t * solveIntegrand p a c x := by
  cases p with
  | zero => simp only [solveIntegrand, formD_smul, Pi.smul_apply, formInner_smul_left]
  | succ p =>
    simp only [solveIntegrand, formD_smul, codiff_smul t ha, Pi.smul_apply, formInner_smul_left]
    ring

section Closed

variable [CompactSpace M]

theorem integrable_solveIntegrand (hμ : IsRiemannianVolume n M μ) (p : ℕ) {a b : Form (𝔼 n) M p}
    (ha : IsSmoothForm a) (hb : IsSmoothForm b) : Integrable (solveIntegrand p a b) μ := by
  cases p with
  | zero => exact integrable_formInner_closed hμ (isSmoothForm_formD ha) (isSmoothForm_formD hb)
  | succ p =>
    exact (integrable_formInner_closed hμ (isSmoothForm_formD ha) (isSmoothForm_formD hb)).add
      (integrable_formInner_closed hμ (isSmoothForm_codiff ha) (isSmoothForm_codiff hb))

theorem solveDirichlet_add_left (hμ : IsRiemannianVolume n M μ) (p : ℕ) {a b : Form (𝔼 n) M p}
    (ha : IsSmoothForm a) (hb : IsSmoothForm b) {c : Form (𝔼 n) M p} (hc : IsSmoothForm c) :
    solveDirichlet μ p (a + b) c = solveDirichlet μ p a c + solveDirichlet μ p b c := by
  unfold solveDirichlet
  rw [← integral_add (integrable_solveIntegrand hμ p ha hc) (integrable_solveIntegrand hμ p hb hc)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ solveIntegrand_add_left p ha hb c x)

theorem solveDirichlet_smul_left (p : ℕ) {a : Form (𝔼 n) M p} (ha : IsSmoothForm a) (t : ℝ)
    (c : Form (𝔼 n) M p) :
    solveDirichlet μ p (t • a) c = t * solveDirichlet μ p a c := by
  unfold solveDirichlet
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ solveIntegrand_smul_left p ha t c x)

theorem solveDirichlet_add_right (hμ : IsRiemannianVolume n M μ) (p : ℕ) {a : Form (𝔼 n) M p}
    (ha : IsSmoothForm a) {b c : Form (𝔼 n) M p} (hb : IsSmoothForm b) (hc : IsSmoothForm c) :
    solveDirichlet μ p a (b + c) = solveDirichlet μ p a b + solveDirichlet μ p a c := by
  rw [solveDirichlet_comm, solveDirichlet_add_left hμ p hb hc ha, solveDirichlet_comm p b,
    solveDirichlet_comm p c]

theorem solveDirichlet_smul_right (p : ℕ) (a : Form (𝔼 n) M p) {c : Form (𝔼 n) M p}
    (hc : IsSmoothForm c) (t : ℝ) :
    solveDirichlet μ p a (t • c) = t * solveDirichlet μ p a c := by
  rw [solveDirichlet_comm, solveDirichlet_smul_left p hc, solveDirichlet_comm]

/-- Cauchy–Schwarz (the degenerate case): if `D(φ, φ) = 0` then `D(β, φ) = 0`. -/
theorem solveDirichlet_eq_zero_of_self_eq_zero (hμ : IsRiemannianVolume n M μ) (p : ℕ)
    {β φ : Form (𝔼 n) M p} (hβ : IsSmoothForm β) (hφ : IsSmoothForm φ)
    (h0 : hodgeDirichlet μ p φ = 0) : solveDirichlet μ p β φ = 0 := by
  rw [← solveDirichlet_self] at h0
  by_contra hne
  set s := solveDirichlet μ p β φ with hs
  set t : ℝ := -(solveDirichlet μ p β β + 1) / (2 * s) with ht
  have h1 := solveDirichlet_self_nonneg (μ := μ) p (β + t • φ)
  have hsm := hφ.smul t
  have e1 := solveDirichlet_add_left hμ p hβ hsm (hβ.add hsm)
  have e2 := solveDirichlet_add_right hμ p hβ hβ hsm
  have e3 := solveDirichlet_add_right hμ p hsm hβ hsm
  have e4 := solveDirichlet_smul_right (μ := μ) p β hφ t
  have e5 := solveDirichlet_smul_left (μ := μ) p hφ t β
  have e6 := solveDirichlet_smul_left (μ := μ) p hφ t (t • φ)
  have e7 := solveDirichlet_smul_right (μ := μ) p φ hφ t
  have e8 := solveDirichlet_comm (μ := μ) p φ β
  rw [e1, e2, e3, e4, e5, e6, e7, h0, e8] at h1
  have e : solveDirichlet μ p β β + t * s + (t * s + t * (t * 0)) = -1 := by
    rw [ht]; field_simp; ring
  linarith

end Closed

end RicciGeometry
