module

public import RicciGeometry.HodgeAnalysis.SolveSeqDirichlet
public import RicciGeometry.HodgeAnalysis.HarmonicFiniteMain
public import RicciGeometry.HodgeAnalysis.HarmonicFiniteNorm

/-!
# The variational solve sequence for `Δ_H β = ξ`

On a closed manifold `M` with Riemannian volume `μ`, assume the Poincaré inequality for forms
orthogonal to the harmonic forms (hypothesis `hP`, with constant `C`), and let `ξ` be a smooth
`p`-form `L²`-orthogonal to the harmonic forms.  Minimizing
`J(β) = D(β, β) - 2 ∫ ⟨ξ, β⟩` over the smooth `p`-forms `L²`-orthogonal to `harmonicForms` gives
`IsSolveSeq μ ξ C β`: smooth `β_k ⊥ ℋ`, fast Cauchy in `L²` (constant `C`) and in
`hodgeDirichlet`, with `D(β_k, φ) - ∫ ⟨ξ, φ⟩ → 0` for **every** smooth `p`-form `φ` (test forms are
split as `(φ - h) + h`, `h` the harmonic projection, `D(β_k, h) = 0`, `∫ ⟨ξ, h⟩ = 0`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

open IntermediateCurvature (IsRiemannianVolume)
open IntermediateCurvature.PDE (exists_minimizing_seq)

universe u

set_option linter.unusedSectionVars false

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- `β` is a **solve sequence** for `Δ_H β = ξ` (`L²` constant `C`): smooth `p`-forms `β_k`,
`L²`-orthogonal to the harmonic forms, fast Cauchy in `L²(μ)` (constant `C`) and in
`hodgeDirichlet`, such that `D(β_k, φ) - ∫ ⟨ξ, φ⟩ → 0` for every smooth `p`-form `φ`. -/
def IsSolveSeq {p : ℕ} (μ : Measure M) (ξ : Form (𝔼 n) M p) (C : ℝ)
    (β : ℕ → Form (𝔼 n) M p) : Prop :=
  (∀ k, IsSmoothForm (β k)) ∧
    (∀ k, ∀ h ∈ harmonicForms (𝔼 n) M p, ∫ x, formInner (β k x) (h x) ∂μ = 0) ∧
    (∀ N k l, N ≤ k → N ≤ l →
      ∫ x, formInner ((β k - β l) x) ((β k - β l) x) ∂μ ≤ C * (1 / 4 : ℝ) ^ N) ∧
    (∀ N k l, N ≤ k → N ≤ l → hodgeDirichlet μ p (β k - β l) ≤ (1 / 4 : ℝ) ^ N) ∧
    ∀ φ : Form (𝔼 n) M p, IsSmoothForm φ →
      Tendsto (fun k ↦ solveDirichlet μ p (β k) φ - ∫ x, formInner (ξ x) (φ x) ∂μ) atTop (𝓝 0)

section Closed

variable [CompactSpace M]

theorem solveSeq_two_mul_le (C' : ℝ) (hC' : 0 < C') {q : ℕ} (x : M)
    (a ξ : TangentSpace 𝓘(ℝ, 𝔼 n) x [⋀^Fin q]→L[ℝ] ℝ) :
    2 * formInner ξ a ≤ formInner a a / C' + C' * formInner ξ ξ := by
  have h := formInner_self_nonneg (a - C' • ξ)
  simp only [formInner_sub_left, formInner_sub_right, formInner_smul_left, formInner_smul_right,
    formInner_comm ξ a] at h
  rw [← sub_nonneg]
  have e : formInner a a / C' + C' * formInner ξ ξ - 2 * formInner ξ a =
      (formInner a a - C' * formInner a ξ - C' * (formInner a ξ - C' * formInner ξ ξ)) / C' := by
    rw [formInner_comm ξ a]; field_simp; ring
  rw [e]
  exact div_nonneg h hC'.le

/-- **Variational solve sequence for `Δ_H β = ξ` on a closed manifold**, given the Poincaré
inequality `hP` for forms orthogonal to the harmonic forms and a smooth right-hand side `ξ`
orthogonal to the harmonic forms. -/
theorem exists_isSolveSeq (hμ : IsRiemannianVolume n M μ) {p : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ β : Form (𝔼 n) M p, IsSmoothForm β →
      (∀ h ∈ harmonicForms (𝔼 n) M p, ∫ x, formInner (β x) (h x) ∂μ = 0) →
      ∫ x, formInner (β x) (β x) ∂μ ≤ C * hodgeDirichlet μ p β)
    {ξ : Form (𝔼 n) M p} (hξ : IsSmoothForm ξ)
    (hξh : ∀ h ∈ harmonicForms (𝔼 n) M p, ∫ x, formInner (ξ x) (h x) ∂μ = 0) :
    ∃ β : ℕ → Form (𝔼 n) M p, IsSolveSeq μ ξ C β := by
  have hint := fun {q : ℕ} {a b : Form (𝔼 n) M q} (ha : IsSmoothForm a) (hb : IsSmoothForm b) ↦
    integrable_formInner_closed hμ ha hb
  let V : Submodule ℝ (Form (𝔼 n) M p) :=
    { carrier := {a | IsSmoothForm a ∧
        ∀ h ∈ harmonicForms (𝔼 n) M p, ∫ x, formInner (a x) (h x) ∂μ = 0}
      add_mem' := fun {a b} ha hb ↦ ⟨ha.1.add hb.1, fun h hh ↦ by
        have e : ∫ x, formInner ((a + b) x) (h x) ∂μ =
            ∫ x, formInner (a x) (h x) ∂μ + ∫ x, formInner (b x) (h x) ∂μ := by
          rw [← integral_add (hint ha.1 hh.1) (hint hb.1 hh.1)]
          exact integral_congr_ae (Eventually.of_forall fun x ↦ by
            simp only [Pi.add_apply, formInner_add_left])
        rw [e, ha.2 h hh, hb.2 h hh, add_zero]⟩
      zero_mem' := ⟨isSmoothForm_zero, fun h hh ↦ by
        simp [formInner_zero_left']⟩
      smul_mem' := fun c {a} ha ↦ ⟨ha.1.smul c, fun h hh ↦ by
        have e : ∫ x, formInner ((c • a) x) (h x) ∂μ = c * ∫ x, formInner (a x) (h x) ∂μ := by
          rw [← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun x ↦ by
            simp only [Pi.smul_apply, formInner_smul_left])
        rw [e, ha.2 h hh, mul_zero]⟩ }
  have hV : ∀ a : V, IsSmoothForm (a : Form (𝔼 n) M p) := fun a ↦ a.2.1
  set B : V → V → ℝ := fun a b ↦
    solveDirichlet μ p (a : Form (𝔼 n) M p) (b : Form (𝔼 n) M p) with hB
  set ℓ : V → ℝ := fun b ↦ -∫ x, formInner (ξ x) ((b : Form (𝔼 n) M p) x) ∂μ with hℓ
  have hBadd : ∀ a b c : V, B (a + b) c = B a c + B b c := fun a b c ↦ by
    simp only [hB, Submodule.coe_add]
    exact solveDirichlet_add_left hμ p (hV a) (hV b) (hV c)
  have hBsmul : ∀ (t : ℝ) (a b : V), B (t • a) b = t * B a b := fun t a b ↦ by
    simp only [hB, Submodule.coe_smul]
    exact solveDirichlet_smul_left p (hV a) t _
  have hBsymm : ∀ a b : V, B a b = B b a := fun a b ↦ solveDirichlet_comm p _ _
  have hBnn : ∀ a : V, 0 ≤ B a a := fun a ↦ solveDirichlet_self_nonneg p _
  have hℓadd : ∀ a b : V, ℓ (a + b) = ℓ a + ℓ b := fun a b ↦ by
    simp only [hℓ, Submodule.coe_add]
    rw [← neg_add, ← integral_add (hint hξ (hV a)) (hint hξ (hV b))]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [Pi.add_apply, formInner_add_right])
  have hℓsmul : ∀ (t : ℝ) (a : V), ℓ (t • a) = t * ℓ a := fun t a ↦ by
    simp only [hℓ, Submodule.coe_smul]
    rw [mul_neg, ← integral_const_mul]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [Pi.smul_apply, formInner_smul_right])
  set C' := C + 1 with hC'
  have hC'0 : 0 < C' := by linarith
  have hbd : ∀ a : V, -(C' * ∫ x, formInner (ξ x) (ξ x) ∂μ) ≤ B a a + 2 * ℓ a := fun a ↦ by
    have hmono : ∫ x, 2 * formInner (ξ x) ((a : Form (𝔼 n) M p) x) ∂μ ≤
        ∫ x, (formInner ((a : Form (𝔼 n) M p) x) ((a : Form (𝔼 n) M p) x) / C' +
          C' * formInner (ξ x) (ξ x)) ∂μ :=
      integral_mono ((hint hξ (hV a)).const_mul 2)
        (((hint (hV a) (hV a)).div_const C').add ((hint hξ hξ).const_mul C'))
        (fun x ↦ solveSeq_two_mul_le C' hC'0 x _ _)
    rw [integral_add ((hint (hV a) (hV a)).div_const C') ((hint hξ hξ).const_mul C'),
      integral_const_mul, integral_const_mul, integral_div] at hmono
    have hPa := hP _ (hV a) a.2.2
    have hBa : B a a = hodgeDirichlet μ p (a : Form (𝔼 n) M p) := solveDirichlet_self p _
    have hB0 : 0 ≤ B a a := hBnn a
    have h1 : (∫ x, formInner ((a : Form (𝔼 n) M p) x) ((a : Form (𝔼 n) M p) x) ∂μ) / C' ≤
        B a a := by
      rw [div_le_iff₀ hC'0]
      rw [hBa] at hB0 ⊢
      nlinarith
    simp only [hℓ]
    linarith
  have key := exists_minimizing_seq (V := ↥V) B ℓ hBadd
  have key := key hBsmul hBsymm hBnn hℓadd hℓsmul hbd
  obtain ⟨φ, hφ1, hφ2⟩ := key
  have hE : ∀ N k l, N ≤ k → N ≤ l →
      hodgeDirichlet μ p ((φ k : Form (𝔼 n) M p) - (φ l : Form (𝔼 n) M p)) ≤ (1 / 4 : ℝ) ^ N :=
    fun N k l hk hl ↦ by
      have h : solveDirichlet μ p ((φ k - φ l : V) : Form (𝔼 n) M p)
          ((φ k - φ l : V) : Form (𝔼 n) M p) ≤ (1 / 4 : ℝ) ^ N := hφ1 N k l hk hl
      rw [Submodule.coe_sub, solveDirichlet_self] at h
      exact h
  refine ⟨fun k ↦ (φ k : Form (𝔼 n) M p), fun k ↦ hV (φ k), fun k ↦ (φ k).2.2,
    fun N k l hk hl ↦ ?_, hE, fun φ0 hφ0 ↦ ?_⟩
  · have hm : ((φ k : Form (𝔼 n) M p) - (φ l : Form (𝔼 n) M p)) ∈ V := V.sub_mem (φ k).2 (φ l).2
    have h1 := hP _ hm.1 hm.2
    exact h1.trans (mul_le_mul_of_nonneg_left (hE N k l hk hl) hC)
  · obtain ⟨h, hh, hproj⟩ := harmFin_exists_orthogonalProjection hμ φ0 hφ0
    have hψ : (φ0 - h) ∈ V := ⟨hφ0.sub hh.1, hproj⟩
    have hv := hφ2 ⟨_, hψ⟩
    have hD0 := harmFin_hodgeDirichlet_eq_zero hμ hh
    refine hv.congr fun k ↦ ?_
    have e1 : solveDirichlet μ p (φ k : Form (𝔼 n) M p) φ0 =
        solveDirichlet μ p (φ k : Form (𝔼 n) M p) (φ0 - h) + 0 := by
      rw [← solveDirichlet_eq_zero_of_self_eq_zero hμ p (hV (φ k)) hh.1 hD0,
        ← solveDirichlet_add_right hμ p (hV (φ k)) (hφ0.sub hh.1) hh.1, sub_add_cancel]
    have e2 : ∫ x, formInner (ξ x) (φ0 x) ∂μ =
        ∫ x, formInner (ξ x) ((φ0 - h) x) ∂μ + 0 := by
      rw [← hξh h hh, ← integral_add (hint hξ (hφ0.sub hh.1)) (hint hξ hh.1)]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        simp only [Pi.sub_apply, formInner_sub_right]; ring)
    rw [e1, e2]
    simp only [hℓ, hB]
    ring

end Closed

end RicciGeometry
