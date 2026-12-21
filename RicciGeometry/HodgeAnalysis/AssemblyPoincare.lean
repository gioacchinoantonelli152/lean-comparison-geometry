module

public import RicciGeometry.HodgeAnalysis.AssemblyAux

/-!
# The Poincaré inequality for forms orthogonal to harmonic forms, from `HodgeRegularity`

By contradiction: a normalized sequence `β_k ⊥ ℋ` with `D(β_k) → 0` has, by Gårding and Rellich, an
`L²`-Cauchy subsequence, which is `D`-Cauchy; `HodgeRegularity` (with `ζ = 0`) gives a smooth
harmonic limit `γ`, and `‖β_k - γ‖² = 1 + ‖γ‖² ≥ 1` contradicts `L²` convergence.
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
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {μ : Measure M}

/-- One step of the contradiction: a smooth form orthogonal to `ℋ` violating the Poincaré inequality
with constant `k + 1` can be normalized to `∫ |g|² = 1`, `D(g) < 1/(k+1)`. -/
theorem asm_normalize (p : ℕ) (k : ℕ) {β : Form (𝔼 n) M p} (hβ : IsSmoothForm β)
    (ho : ∀ h ∈ harmonicForms (𝔼 n) M p, ∫ x, formInner (β x) (h x) ∂μ = 0)
    (hlt : ((k : ℝ) + 1) * hodgeDirichlet μ p β < ∫ x, formInner (β x) (β x) ∂μ) :
    ∃ g : Form (𝔼 n) M p, IsSmoothForm g ∧
      (∀ h ∈ harmonicForms (𝔼 n) M p, ∫ x, formInner (g x) (h x) ∂μ = 0) ∧
      ∫ x, formInner (g x) (g x) ∂μ = 1 ∧ hodgeDirichlet μ p g < 1 / ((k : ℝ) + 1) := by
  set a := ∫ x, formInner (β x) (β x) ∂μ with ha
  have hD := asm_hodgeDirichlet_nonneg (μ := μ) p β
  have hapos : 0 < a := lt_of_le_of_lt (by positivity) hlt
  have hc : (1 / Real.sqrt a) ^ 2 = 1 / a := by
    rw [div_pow, one_pow, Real.sq_sqrt hapos.le]
  refine ⟨(1 / Real.sqrt a) • β, hβ.smul _, fun h hh ↦ ?_, ?_, ?_⟩
  · rw [asm_integral_smul_left, ho h hh, mul_zero]
  · rw [asm_integral_smul_self, hc, ← ha]; field_simp
  · rw [asm_hodgeDirichlet_smul p _ hβ, hc, div_mul_eq_mul_div, one_mul,
      div_lt_div_iff₀ hapos (by positivity)]
    linarith

theorem poincare_forms_of_regularity (hμ : IsRiemannianVolume n M μ)
    (hREG : HodgeRegularity n μ) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β : Form (𝔼 n) M p, IsSmoothForm β →
      (∀ h ∈ harmonicForms (𝔼 n) M p, ∫ x, formInner (β x) (h x) ∂μ = 0) →
      ∫ x, formInner (β x) (β x) ∂μ ≤ C * hodgeDirichlet μ p β := by
  by_contra hcon
  push Not at hcon
  choose β hβs hβo hβlt using fun k : ℕ ↦ hcon ((k : ℝ) + 1) (by positivity)
  choose g hgs hgo hg1 hgD using fun k : ℕ ↦ asm_normalize p k (hβs k) (hβo k) (hβlt k)
  obtain ⟨K, hK0, hK⟩ := exists_garding hμ p
  have hD1 : ∀ k : ℕ, hodgeDirichlet μ p (g k) ≤ 1 / ((k : ℝ) + 1) := fun k ↦ (hgD k).le
  have hb1 : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k ↦
    (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) k])
  obtain ⟨P⟩ := exists_chartPOU (n := n) (M := M)
  obtain ⟨φ, hφ, hC⟩ := harmFin_cauchy_subseq hμ P (B := 1 + K) g hgs
    (fun k ↦ by rw [hg1 k]; linarith)
    (fun k ↦ by
      have := hK (g k) (hgs k)
      rw [hg1 k] at this
      linarith [hD1 k, hb1 k])
  -- smallness of `D` along the subsequence
  have hDφ : ∀ k : ℕ, hodgeDirichlet μ p (g (φ k)) ≤ 1 / ((k : ℝ) + 1) := fun k ↦
    (hD1 (φ k)).trans (one_div_le_one_div_of_le (by positivity)
      (by have := hφ.id_le k; exact_mod_cast Nat.succ_le_succ this))
  have hDt : Tendsto (fun k ↦ hodgeDirichlet μ p (g (φ k))) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ asm_hodgeDirichlet_nonneg p _) hDφ tendsto_one_div_add_atTop_nhds_zero_nat
  have hDC : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N, hodgeDirichlet μ p (g (φ k) - g (φ l)) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by positivity)
    refine ⟨N, fun k hk l hl ↦ ?_⟩
    have hk' : hodgeDirichlet μ p (g (φ k)) ≤ 1 / ((N : ℝ) + 1) :=
      (hDφ k).trans (one_div_le_one_div_of_le (by positivity) (by
        have : (N : ℝ) ≤ k := by exact_mod_cast hk
        linarith))
    have hl' : hodgeDirichlet μ p (g (φ l)) ≤ 1 / ((N : ℝ) + 1) :=
      (hDφ l).trans (one_div_le_one_div_of_le (by positivity) (by
        have : (N : ℝ) ≤ l := by exact_mod_cast hl
        linarith))
    have := asm_hodgeDirichlet_sub_le hμ p (hgs (φ k)) (hgs (φ l))
    linarith
  have hsol : ∀ ψ : Form (𝔼 n) M p, IsSmoothForm ψ →
      Tendsto (fun k ↦ solveDirichlet μ p (g (φ k)) ψ -
        ∫ x, formInner ((0 : Form (𝔼 n) M p) x) (ψ x) ∂μ) atTop (𝓝 0) := by
    intro ψ hψ
    have h0 : ∀ x, formInner ((0 : Form (𝔼 n) M p) x) (ψ x) = 0 := fun x ↦
      formInner_zero_left' _
    simp only [h0, integral_zero, sub_zero]
    have hT : Tendsto (fun k ↦ Real.sqrt (hodgeDirichlet μ p (g (φ k)) *
        hodgeDirichlet μ p ψ)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto _).comp (hDt.mul_const (hodgeDirichlet μ p ψ))
      simpa [Function.comp_def] using this
    refine squeeze_zero_norm (fun k ↦ ?_) hT
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (asm_solve_sq_le hμ p (hgs (φ k)) hψ)
  obtain ⟨γ, hγs, hconv, hγsol⟩ := hREG p (fun k ↦ g (φ k)) 0 (fun k ↦ hgs _) isSmoothForm_zero hC
    hDC hsol
  have hD0 : hodgeDirichlet μ p γ = 0 := by
    rw [← solveDirichlet_self, hγsol γ hγs]
    have h0 : ∀ x, formInner ((0 : Form (𝔼 n) M p) x) (γ x) = 0 := fun x ↦ formInner_zero_left' _
    simp only [h0, integral_zero]
  have hγh := asm_mem_harmonic_of_hodgeDirichlet_eq_zero hμ p hγs hD0
  have hlow : ∀ k : ℕ, 1 ≤ ∫ x, formInner ((g (φ k) - γ) x) ((g (φ k) - γ) x) ∂μ := fun k ↦ by
    have hint := fun {a b : Form (𝔼 n) M p} (ha : IsSmoothForm a) (hb : IsSmoothForm b) ↦
      integrable_formInner_closed hμ ha hb
    have hA := hint (hgs (φ k)) (hgs (φ k))
    have hB := (hint (hgs (φ k)) hγs).const_mul 2
    have hC' := hint hγs hγs
    have hAB : Integrable (fun x ↦ formInner (g (φ k) x) (g (φ k) x) -
        2 * formInner (g (φ k) x) (γ x)) μ := hA.sub hB
    have hpt : ∀ x, formInner ((g (φ k) - γ) x) ((g (φ k) - γ) x) =
        formInner (g (φ k) x) (g (φ k) x) - 2 * formInner (g (φ k) x) (γ x) +
          formInner (γ x) (γ x) := fun x ↦ by
      simp only [Pi.sub_apply, formInner_sub_left, formInner_sub_right]
      rw [formInner_comm (γ x) (g (φ k) x)]; ring
    rw [integral_congr_ae (Eventually.of_forall hpt), integral_add hAB hC',
      integral_sub hA hB, integral_const_mul, hgo (φ k) γ hγh, hg1 (φ k)]
    have : 0 ≤ ∫ x, formInner (γ x) (γ x) ∂μ :=
      integral_nonneg fun x ↦ formInner_self_nonneg (γ x)
    linarith
  have := ge_of_tendsto' hconv hlow
  linarith

end RicciGeometry
