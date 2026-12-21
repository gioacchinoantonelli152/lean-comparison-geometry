module

public import RicciGeometry.HodgeAnalysis.AssemblyPoincare
public import RicciGeometry.Forms.AdjointAux

/-!
# Assembly of `HodgeRepresentativeInput` from `HodgeRegularity`

On a closed connected manifold with Riemannian volume `μ`:

* `solve_of_regularity`: for a smooth `ξ ⊥ ℋ` there is a smooth `β` with `D(β, φ) = ∫ ⟨ξ, φ⟩` for
  all smooth `φ` (solve sequence + `HodgeRegularity`);
* `hodgeRepresentativeInput_of_regularity`: `HodgeRepresentativeInput n M`, conditional on
  `HodgeRegularity n μ` (theorem-shaped hypothesis).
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

theorem asm_exists_pow_small (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ N : ℕ, C * (1 / 4 : ℝ) ^ N < ε ∧ (1 / 4 : ℝ) ^ N < ε := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (C + 1) by positivity)
    (by norm_num : (1 / 4 : ℝ) < 1)
  have h1 : (1 / 4 : ℝ) ^ N * (C + 1) < ε := by rwa [lt_div_iff₀ (by positivity)] at hN
  have h2 : 0 < (1 / 4 : ℝ) ^ N := by positivity
  refine ⟨N, by nlinarith, by nlinarith⟩

/-- **Solving `Δ_H β = ξ` weakly**, from `HodgeRegularity`: for a smooth `ξ ⊥ ℋ` there is a smooth
`β` with `D(β, φ) = ∫ ⟨ξ, φ⟩` for every smooth `φ`. -/
theorem solve_of_regularity (hμ : IsRiemannianVolume n M μ) (hREG : HodgeRegularity n μ) {p : ℕ}
    {ξ : Form (𝔼 n) M p} (hξ : IsSmoothForm ξ)
    (hξh : ∀ h ∈ harmonicForms (𝔼 n) M p, ∫ x, formInner (ξ x) (h x) ∂μ = 0) :
    ∃ β : Form (𝔼 n) M p, IsSmoothForm β ∧ ∀ φ : Form (𝔼 n) M p, IsSmoothForm φ →
      solveDirichlet μ p β φ = ∫ x, formInner (ξ x) (φ x) ∂μ := by
  obtain ⟨C, hC0, hP⟩ := poincare_forms_of_regularity hμ hREG p
  obtain ⟨β, hβs, -, hL2, hDq, hT⟩ := exists_isSolveSeq hμ hC0 hP hξ hξh
  obtain ⟨γ, hγs, -, hγ⟩ := hREG p β ξ hβs hξ
    (fun ε hε ↦ by
      obtain ⟨N, hN, -⟩ := asm_exists_pow_small C ε hC0 hε
      exact ⟨N, fun k hk l hl ↦ lt_of_le_of_lt (hL2 N k l hk hl) hN⟩)
    (fun ε hε ↦ by
      obtain ⟨N, -, hN⟩ := asm_exists_pow_small C ε hC0 hε
      exact ⟨N, fun k hk l hl ↦ lt_of_le_of_lt (hDq N k l hk hl) hN⟩)
    hT
  exact ⟨γ, hγs, hγ⟩

theorem asm_solve_eq_lap (hμ : IsRiemannianVolume n M μ) {p : ℕ} {β η : Form (𝔼 n) M (p + 1)}
    (hβ : IsSmoothForm β) (hη : IsSmoothForm η) :
    solveDirichlet μ (p + 1) β η = ∫ x, formInner (η x) (hodgeLap (p + 1) β x) ∂μ := by
  have hint := fun {q : ℕ} {a b : Form (𝔼 n) M q} (ha : IsSmoothForm a) (hb : IsSmoothForm b) ↦
    integrable_formInner_closed hμ ha hb
  have hc := hasCompactSupportForm_of_compactSpace η
  have A1 := integral_formInner_formD hμ (formD β) η (isSmoothForm_formD hβ) hη hc
  have A2 := integral_formInner_formD hμ η (codiff β) hη (isSmoothForm_codiff hβ)
    (hasCompactSupportForm_of_compactSpace _)
  have i1 : Integrable (fun x ↦ formInner (η x) (codiff (formD β) x)) μ :=
    hint hη (isSmoothForm_codiff (isSmoothForm_formD hβ))
  have i2 : Integrable (fun x ↦ formInner (η x) (formD (codiff β) x)) μ :=
    hint hη (isSmoothForm_formD (isSmoothForm_codiff hβ))
  have e1 : ∫ x, formInner (formD β x) (formD η x) ∂μ =
      ∫ x, formInner (η x) (codiff (formD β) x) ∂μ := by
    rw [← A1]; exact integral_congr_ae (Eventually.of_forall fun x ↦ formInner_comm _ _)
  have e2 : ∫ x, formInner (codiff β x) (codiff η x) ∂μ =
      ∫ x, formInner (η x) (formD (codiff β) x) ∂μ := by
    rw [← A2]; exact integral_congr_ae (Eventually.of_forall fun x ↦ formInner_comm _ _)
  show ∫ x, (formInner (formD β x) (formD η x) + formInner (codiff β x) (codiff η x)) ∂μ = _
  rw [integral_add (hint (isSmoothForm_formD hβ) (isSmoothForm_formD hη))
    (hint (isSmoothForm_codiff hβ) (isSmoothForm_codiff hη)), e1, e2, add_comm,
    ← integral_add i2 i1]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    simp only [hodgeLap, Pi.add_apply, formInner_add_right])

omit [CompactSpace M] in
theorem asm_isSmoothForm_hodgeLap_succ {p : ℕ} {β : Form (𝔼 n) M (p + 1)} (hβ : IsSmoothForm β) :
    IsSmoothForm (hodgeLap (p + 1) β) :=
  (isSmoothForm_formD (isSmoothForm_codiff hβ)).add (isSmoothForm_codiff (isSmoothForm_formD hβ))

/-- **The Hodge representative input from `HodgeRegularity`.**  On a closed connected manifold with
Riemannian volume `μ`, every closed smooth `(p+1)`-form is a harmonic form plus an exact form,
assuming the theorem-shaped regularity hypothesis `HodgeRegularity n μ` for this `μ`. -/
theorem hodgeRepresentativeInput_of_regularity [ConnectedSpace M] (hμ : IsRiemannianVolume n M μ)
    (hREG : HodgeRegularity n μ) : HodgeRepresentativeInput n M := by
  intro p om hs hd
  have hint := fun {q : ℕ} {a b : Form (𝔼 n) M q} (ha : IsSmoothForm a) (hb : IsSmoothForm b) ↦
    integrable_formInner_closed hμ ha hb
  obtain ⟨h, hh, hproj⟩ := harmFin_exists_orthogonalProjection hμ om hs
  have hξs : IsSmoothForm (om - h) := hs.sub hh.1
  have hξd : formD (om - h) = 0 := by
    rw [formD_sub_aux hs hh.1, hd, (mem_closedForms.1 (harmonicForms_le_closedForms p hh)).2,
      sub_zero]
  obtain ⟨β, hβs, hβ⟩ := solve_of_regularity hμ hREG hξs hproj
  -- `Δ_H β = ξ`
  have hLap : hodgeLap (p + 1) β = om - h := by
    have hg : IsSmoothForm (hodgeLap (p + 1) β - (om - h)) :=
      (asm_isSmoothForm_hodgeLap_succ hβs).sub hξs
    rw [← sub_eq_zero]
    refine eq_zero_of_integral_formInner_eq_zero hμ _ hg fun η hη _ ↦ ?_
    have h1 := hβ η hη
    rw [asm_solve_eq_lap hμ hβs hη] at h1
    have e : ∫ x, formInner (η x) ((hodgeLap (p + 1) β - (om - h)) x) ∂μ =
        ∫ x, formInner (η x) (hodgeLap (p + 1) β x) ∂μ -
          ∫ x, formInner (η x) ((om - h) x) ∂μ := by
      rw [← integral_sub (hint hη (asm_isSmoothForm_hodgeLap_succ hβs)) (hint hη hξs)]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        simp only [Pi.sub_apply, formInner_sub_right])
    have e' : ∫ x, formInner (η x) ((om - h) x) ∂μ = ∫ x, formInner ((om - h) x) (η x) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x ↦ formInner_comm _ _)
    rw [e, e', h1, sub_self]
  -- `δ d β = 0`
  have hcβ := isSmoothForm_codiff hβs
  have hdβ := isSmoothForm_formD hβs
  have hA := isSmoothForm_codiff hdβ
  have hLap' : om - h = formD (codiff β) + codiff (formD β) := hLap.symm
  have hz1 : ∫ x, formInner ((om - h) x) (codiff (formD β) x) ∂μ = 0 := by
    have := integral_formInner_formD hμ (formD β) (om - h) hdβ hξs
      (hasCompactSupportForm_of_compactSpace _)
    rw [hξd] at this
    have h0 : ∀ x, formInner ((0 : Form (𝔼 n) M (p + 1 + 1)) x) (formD β x) = 0 := fun x ↦
      formInner_zero_left' _
    simp only [h0, integral_zero] at this
    exact this.symm
  have hz2 : ∫ x, formInner (formD (codiff β) x) (codiff (formD β) x) ∂μ = 0 := by
    have := integral_formInner_formD hμ (formD β) (formD (codiff β)) hdβ
      (isSmoothForm_formD hcβ) (hasCompactSupportForm_of_compactSpace _)
    rw [formD_formD hcβ] at this
    have h0 : ∀ x, formInner ((0 : Form (𝔼 n) M (p + 1 + 1)) x) (formD β x) = 0 := fun x ↦
      formInner_zero_left' _
    simp only [h0, integral_zero] at this
    exact this.symm
  have hz : ∫ x, formInner (codiff (formD β) x) (codiff (formD β) x) ∂μ = 0 := by
    have hpt : ∀ x, formInner (codiff (formD β) x) (codiff (formD β) x) =
        formInner ((om - h) x) (codiff (formD β) x) -
          formInner (formD (codiff β) x) (codiff (formD β) x) := fun x ↦ by
      have : codiff (formD β) x = (om - h) x - formD (codiff β) x := by
        have := congrFun hLap' x
        simp only [Pi.add_apply] at this
        rw [this]; abel
      conv_lhs => rw [this]
      rw [formInner_sub_left, ← this]
    rw [integral_congr_ae (Eventually.of_forall hpt),
      integral_sub (hint hξs hA) (hint (isSmoothForm_formD hcβ) hA), hz1, hz2, sub_zero]
  have hzero := eq_zero_of_integral_eq_zero_aux hμ (continuous_formInner hA hA)
    (fun z ↦ formInner_self_nonneg _) hz
  have hA0 : codiff (formD β) = 0 :=
    funext fun x ↦ formInner_self_eq_zero.1 (hzero x)
  have hξeq : om - h = formD (codiff β) := by rw [hLap', hA0, add_zero]
  exact ⟨h, codiff β, hh.1, hh.2, hcβ, by rw [← hξeq]; abel⟩

end RicciGeometry
