module

public import RicciGeometry.HodgeAnalysis.Assembly

/-!
# The weak equation passes to `L²` limits

* `gr_formInner_sum_sq_le`: `⟪∑ a_i, ∑ a_i⟫ ≤ N ∑ ⟪a_i, a_i⟫` pointwise;
* `gr_integral_inner_sq_le`: Cauchy-Schwarz `(∫ ⟪a, b⟫)² ≤ ∫ ⟪a, a⟫ ∫ ⟪b, b⟫` for smooth forms;
* `gr_solveDirichlet_eq_lap`: `D(β, η) = ∫ ⟪η, Δ_H β⟫` in every degree;
* `gr_weak_of_tendsto`: if smooth `γ_k → γlim` in `L²` and `D(γ_k, φ) → ∫ ⟪ζ, φ⟫` for all smooth
  `φ`, then `D(γlim, φ) = ∫ ⟪ζ, φ⟫`.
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

/-- Pointwise: `⟪∑ a_i, ∑ a_i⟫ ≤ N ∑ ⟪a_i, a_i⟫`. -/
theorem gr_formInner_sum_sq_le {p : ℕ} {x : M} (N : ℕ)
    (a : Fin N → TangentSpace 𝓘(ℝ, 𝔼 n) x [⋀^Fin p]→L[ℝ] ℝ) :
    formInner (∑ i, a i) (∑ i, a i) ≤ (N : ℝ) * ∑ i, formInner (a i) (a i) := by
  have e : ∀ α : TangentSpace 𝓘(ℝ, 𝔼 n) x [⋀^Fin p]→L[ℝ] ℝ,
      formInner α α = ‖formToVec α‖ ^ 2 := fun α ↦ real_inner_self_eq_norm_sq _
  rw [e, formToVec_sum]
  simp_rw [e]
  have h1 := norm_sum_le (Finset.univ : Finset (Fin N)) (fun i ↦ formToVec (a i))
  have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
    (f := fun i ↦ ‖formToVec (a i)‖)
  simp only [Finset.card_univ, Fintype.card_fin] at h2
  calc ‖∑ i, formToVec (a i)‖ ^ 2 ≤ (∑ i, ‖formToVec (a i)‖) ^ 2 := by
        gcongr
    _ ≤ _ := h2

theorem gr_integral_inner_sq_le [CompactSpace M] {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {p : ℕ} {a b : Form (𝔼 n) M p} (ha : IsSmoothForm a) (hb : IsSmoothForm b) :
    (∫ x, formInner (a x) (b x) ∂μ) ^ 2 ≤
      (∫ x, formInner (a x) (a x) ∂μ) * ∫ x, formInner (b x) (b x) ∂μ := by
  have hab := integrable_formInner_closed hμ ha hb
  have haa := integrable_formInner_closed hμ ha ha
  have hbb := integrable_formInner_closed hμ hb hb
  have hexp : ∀ t : ℝ, ∫ x, formInner (a x + t • b x) (a x + t • b x) ∂μ =
      (∫ x, formInner (a x) (a x) ∂μ) + 2 * t * (∫ x, formInner (a x) (b x) ∂μ) +
        t ^ 2 * ∫ x, formInner (b x) (b x) ∂μ := by
    intro t
    have hp : ∀ x, formInner (a x + t • b x) (a x + t • b x) =
        formInner (a x) (a x) + (2 * t) * formInner (a x) (b x) +
          t ^ 2 * formInner (b x) (b x) := by
      intro x
      simp only [formInner_add_left, formInner_add_right, formInner_smul_left,
        formInner_smul_right, formInner_comm (b x) (a x)]
      ring
    simp_rw [hp]
    have i1 : Integrable (fun x ↦ formInner (a x) (a x) + (2 * t) * formInner (a x) (b x)) μ :=
      haa.add (hab.const_mul _)
    rw [integral_add i1 (hbb.const_mul _),
      integral_add haa (hab.const_mul _), integral_const_mul, integral_const_mul]
  have h : ∀ t : ℝ, 0 ≤ (∫ x, formInner (b x) (b x) ∂μ) * (t * t) +
      (2 * ∫ x, formInner (a x) (b x) ∂μ) * t + ∫ x, formInner (a x) (a x) ∂μ := fun t ↦ by
    have := integral_nonneg (μ := μ) (f := fun x ↦ formInner (a x + t • b x) (a x + t • b x))
      fun x ↦ formInner_self_nonneg _
    rw [hexp t] at this
    nlinarith [this]
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith [this]

theorem gr_isSmoothForm_hodgeLap (q : ℕ) {β : Form (𝔼 n) M q} (hβ : IsSmoothForm β) :
    IsSmoothForm (hodgeLap q β) := by
  cases q with
  | zero => exact isSmoothForm_codiff (isSmoothForm_formD hβ)
  | succ p => exact asm_isSmoothForm_hodgeLap_succ hβ

/-- `D(β, η) = ∫ ⟪η, Δ_H β⟫` in every degree. -/
theorem gr_solveDirichlet_eq_lap [CompactSpace M] {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    (q : ℕ) {β η : Form (𝔼 n) M q} (hβ : IsSmoothForm β) (hη : IsSmoothForm η) :
    solveDirichlet μ q β η = ∫ x, formInner (η x) (hodgeLap q β x) ∂μ := by
  cases q with
  | zero =>
    have h := integral_formInner_formD hμ (formD β) η (isSmoothForm_formD hβ) hη
      (hasCompactSupportForm_of_compactSpace η)
    show ∫ x, formInner (formD β x) (formD η x) ∂μ =
      ∫ x, formInner (η x) (codiff (formD β) x) ∂μ
    rw [← h]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ formInner_comm _ _)
  | succ p => exact asm_solve_eq_lap hμ hβ hη

/-- **The weak equation passes to `L²` limits.** -/
theorem gr_weak_of_tendsto [CompactSpace M] {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    (q : ℕ) {γ : ℕ → Form (𝔼 n) M q} {γlim ζ : Form (𝔼 n) M q} (hγ : ∀ k, IsSmoothForm (γ k))
    (hlim : IsSmoothForm γlim)
    (hconv : Tendsto (fun k ↦ ∫ x, formInner ((γ k - γlim) x) ((γ k - γlim) x) ∂μ) atTop (𝓝 0))
    (hweak : ∀ φ : Form (𝔼 n) M q, IsSmoothForm φ →
      Tendsto (fun k ↦ solveDirichlet μ q (γ k) φ - ∫ x, formInner (ζ x) (φ x) ∂μ) atTop (𝓝 0))
    (φ : Form (𝔼 n) M q) (hφ : IsSmoothForm φ) :
    solveDirichlet μ q γlim φ = ∫ x, formInner (ζ x) (φ x) ∂μ := by
  have hL := gr_isSmoothForm_hodgeLap q hφ
  set C := ∫ x, formInner (hodgeLap q φ x) (hodgeLap q φ x) ∂μ with hC
  have hdiff : ∀ k, solveDirichlet μ q (γ k) φ - solveDirichlet μ q γlim φ =
      ∫ x, formInner ((γ k - γlim) x) (hodgeLap q φ x) ∂μ := by
    intro k
    rw [solveDirichlet_comm q (γ k) φ, solveDirichlet_comm q γlim φ,
      gr_solveDirichlet_eq_lap hμ q hφ (hγ k), gr_solveDirichlet_eq_lap hμ q hφ hlim,
      ← integral_sub (integrable_formInner_closed hμ (hγ k) hL)
        (integrable_formInner_closed hμ hlim hL)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [Pi.sub_apply, formInner_sub_left])
  have hsq : ∀ k, (solveDirichlet μ q (γ k) φ - solveDirichlet μ q γlim φ) ^ 2 ≤
      (∫ x, formInner ((γ k - γlim) x) ((γ k - γlim) x) ∂μ) * C := fun k ↦ by
    rw [hdiff k]
    exact gr_integral_inner_sq_le hμ ((hγ k).sub hlim) hL
  have hlim0 : Tendsto (fun k ↦ (solveDirichlet μ q (γ k) φ - solveDirichlet μ q γlim φ) ^ 2)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ sq_nonneg _) hsq ?_
    simpa using hconv.mul_const C
  have hlim1 : Tendsto (fun k ↦ solveDirichlet μ q (γ k) φ - solveDirichlet μ q γlim φ)
      atTop (𝓝 0) := by
    have := hlim0.sqrt
    simp only [Real.sqrt_zero] at this
    refine (tendsto_zero_iff_abs_tendsto_zero _).2 ?_
    refine this.congr fun k ↦ ?_
    simp [Real.sqrt_sq_eq_abs]
  have h2 : Tendsto (fun _ : ℕ ↦ solveDirichlet μ q γlim φ - ∫ x, formInner (ζ x) (φ x) ∂μ)
      atTop (𝓝 0) := by
    have := (hweak φ hφ).sub hlim1
    simp only [sub_zero] at this
    refine Tendsto.congr (fun k ↦ ?_) this
    ring
  have h3 : Tendsto (fun _ : ℕ ↦ solveDirichlet μ q γlim φ - ∫ x, formInner (ζ x) (φ x) ∂μ)
      atTop (𝓝 (solveDirichlet μ q γlim φ - ∫ x, formInner (ζ x) (φ x) ∂μ)) :=
    tendsto_const_nhds
  exact sub_eq_zero.1 (tendsto_nhds_unique h3 h2)

end RicciGeometry
