module

public import RicciGeometry.HodgeAnalysis.SolveSeq
public import RicciGeometry.HodgeAnalysis.HarmonicFiniteMain
public import RicciGeometry.HodgeAnalysis.HarmonicFiniteNorm
public import RicciGeometry.Forms.AdjointAux

/-!
# Assembly of the Hodge representative input: helpers

The analytic hypothesis `HodgeRegularity n μ` (theorem-shaped, used only by the assembly) and the
algebra of the polarized Hodge Dirichlet form: Cauchy–Schwarz, scaling, the bound
`D(a - b) ≤ 2 D(a) + 2 D(b)`, and `D(γ) = 0 → γ` harmonic.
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
  [MeasurableSpace M] [BorelSpace M]

variable (n) in
/-- **Regularity hypothesis** (theorem-shaped, conditional): smooth forms `γ_k` that are Cauchy in
`L²` and in the Hodge Dirichlet form, with `D(γ_k, φ) → ∫ ⟨ζ, φ⟩` for every smooth `φ` (`ζ` smooth),
converge in `L²` to a smooth form `γlim` with `D(γlim, φ) = ∫ ⟨ζ, φ⟩` for every smooth `φ`. -/
def HodgeRegularity (μ : Measure M) : Prop :=
  ∀ (q : ℕ) (γ : ℕ → Form (𝔼 n) M q) (ζ : Form (𝔼 n) M q), (∀ k, IsSmoothForm (γ k)) →
    IsSmoothForm ζ →
    (∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N,
      ∫ x, formInner ((γ k - γ l) x) ((γ k - γ l) x) ∂μ < ε) →
    (∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N, hodgeDirichlet μ q (γ k - γ l) < ε) →
    (∀ φ : Form (𝔼 n) M q, IsSmoothForm φ →
      Tendsto (fun k ↦ solveDirichlet μ q (γ k) φ - ∫ x, formInner (ζ x) (φ x) ∂μ) atTop
        (𝓝 0)) →
    ∃ γlim : Form (𝔼 n) M q, IsSmoothForm γlim ∧
      Tendsto (fun k ↦ ∫ x, formInner ((γ k - γlim) x) ((γ k - γlim) x) ∂μ) atTop (𝓝 0) ∧
      ∀ φ : Form (𝔼 n) M q, IsSmoothForm φ →
        solveDirichlet μ q γlim φ = ∫ x, formInner (ζ x) (φ x) ∂μ

section Closed

variable [CompactSpace M] {μ : Measure M}

theorem asm_solve_quad (hμ : IsRiemannianVolume n M μ) (p : ℕ) {a b : Form (𝔼 n) M p}
    (ha : IsSmoothForm a) (hb : IsSmoothForm b) (t : ℝ) :
    solveDirichlet μ p (a + t • b) (a + t • b) =
      hodgeDirichlet μ p a + 2 * t * solveDirichlet μ p a b + t ^ 2 * hodgeDirichlet μ p b := by
  have hs := hb.smul t
  rw [solveDirichlet_add_left hμ p ha hs (ha.add hs), solveDirichlet_add_right hμ p ha ha hs,
    solveDirichlet_add_right hμ p hs ha hs, solveDirichlet_smul_right p a hb t,
    solveDirichlet_smul_left p hb t a, solveDirichlet_smul_left p hb t (t • b),
    solveDirichlet_smul_right p b hb t, solveDirichlet_comm p b a]
  simp only [solveDirichlet_self]
  ring

/-- Cauchy–Schwarz for the polarized Hodge Dirichlet form. -/
theorem asm_solve_sq_le (hμ : IsRiemannianVolume n M μ) (p : ℕ) {a b : Form (𝔼 n) M p}
    (ha : IsSmoothForm a) (hb : IsSmoothForm b) :
    solveDirichlet μ p a b ^ 2 ≤ hodgeDirichlet μ p a * hodgeDirichlet μ p b := by
  have h : ∀ t : ℝ, 0 ≤ hodgeDirichlet μ p b * (t * t) + (-2 * solveDirichlet μ p a b) * t +
      hodgeDirichlet μ p a := fun t ↦ by
    have := solveDirichlet_self_nonneg (μ := μ) p (a + (-t) • b)
    rw [asm_solve_quad hμ p ha hb (-t)] at this
    nlinarith [this]
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith [this]

theorem asm_hodgeDirichlet_smul (p : ℕ) (c : ℝ) {β : Form (𝔼 n) M p} (hβ : IsSmoothForm β) :
    hodgeDirichlet μ p (c • β) = c ^ 2 * hodgeDirichlet μ p β := by
  rw [← solveDirichlet_self, ← solveDirichlet_self, solveDirichlet_smul_left p hβ c,
    solveDirichlet_smul_right p β hβ c]
  ring

theorem asm_hodgeDirichlet_nonneg (p : ℕ) (β : Form (𝔼 n) M p) : 0 ≤ hodgeDirichlet μ p β := by
  rw [← solveDirichlet_self]; exact solveDirichlet_self_nonneg p β

theorem asm_hodgeDirichlet_sub_le (hμ : IsRiemannianVolume n M μ) (p : ℕ)
    {a b : Form (𝔼 n) M p} (ha : IsSmoothForm a) (hb : IsSmoothForm b) :
    hodgeDirichlet μ p (a - b) ≤ 2 * hodgeDirichlet μ p a + 2 * hodgeDirichlet μ p b := by
  have h1 := solveDirichlet_self_nonneg (μ := μ) p (a + (1 : ℝ) • b)
  rw [asm_solve_quad hμ p ha hb 1] at h1
  have e : a - b = a + (-1 : ℝ) • b := by funext x; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; module
  rw [← solveDirichlet_self, e, asm_solve_quad hμ p ha hb (-1)]
  nlinarith [h1]

theorem asm_integral_smul_self (p : ℕ) (c : ℝ) (β : Form (𝔼 n) M p) :
    ∫ x, formInner ((c • β) x) ((c • β) x) ∂μ = c ^ 2 * ∫ x, formInner (β x) (β x) ∂μ := by
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    simp only [Pi.smul_apply, formInner_smul_left, formInner_smul_right]; ring)

theorem asm_integral_smul_left (p : ℕ) (c : ℝ) (β h : Form (𝔼 n) M p) :
    ∫ x, formInner ((c • β) x) (h x) ∂μ = c * ∫ x, formInner (β x) (h x) ∂μ := by
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    simp only [Pi.smul_apply, formInner_smul_left])

/-- A smooth form with vanishing Hodge Dirichlet integral is harmonic (no connectedness needed). -/
theorem asm_mem_harmonic_of_hodgeDirichlet_eq_zero (hμ : IsRiemannianVolume n M μ) (p : ℕ)
    {γ : Form (𝔼 n) M p} (hγ : IsSmoothForm γ) (h0 : hodgeDirichlet μ p γ = 0) :
    γ ∈ harmonicForms (𝔼 n) M p := by
  refine ⟨hγ, ?_⟩
  have hd := isSmoothForm_formD hγ
  cases p with
  | zero =>
    have hz := eq_zero_of_integral_eq_zero_aux hμ (continuous_formInner hd hd)
      (fun z ↦ formInner_self_nonneg _) h0
    have hd0 : formD γ = 0 := funext fun x ↦ formInner_self_eq_zero.1 (hz x)
    show codiff (formD γ) = 0
    rw [hd0]; exact codiff_zero_form
  | succ q =>
    have hc := isSmoothForm_codiff hγ
    have hz := eq_zero_of_integral_eq_zero_aux hμ
      ((continuous_formInner hd hd).add (continuous_formInner hc hc))
      (fun z ↦ add_nonneg (formInner_self_nonneg _) (formInner_self_nonneg _)) h0
    have h1 : formD γ = 0 := funext fun x ↦ formInner_self_eq_zero.1 (by
      have := hz x; rw [Pi.add_apply] at this; have a := formInner_self_nonneg (formD γ x)
      have b := formInner_self_nonneg (codiff γ x); linarith)
    have h2 : codiff γ = 0 := funext fun x ↦ formInner_self_eq_zero.1 (by
      have := hz x; rw [Pi.add_apply] at this; have a := formInner_self_nonneg (formD γ x)
      have b := formInner_self_nonneg (codiff γ x); linarith)
    show formD (codiff γ) + codiff (formD γ) = 0
    rw [h1, h2, codiff_zero_form, formD_zero_form, add_zero]

end Closed

end RicciGeometry
