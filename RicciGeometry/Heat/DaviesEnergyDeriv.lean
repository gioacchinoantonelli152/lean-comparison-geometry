module

public import RicciGeometry.Heat.DaviesDerivHeat
public import RicciGeometry.Heat.DaviesWeight
public import RicciGeometry.Heat.SpaceTimeLap

/-!
# The localized weighted energy and its time derivative

For `A` nonempty with compact closure, `ρ ≥ 0`, `s₀ > 0`, a center `p` and a radius `R > 0`:

`daviesEnergy μ H A ρ s₀ p R τ = ∫ v(τ, x)² e^{ξ(τ, x)} ψ_R(x)² dμ(x)`

(`ξ = daviesWeight`, `ψ_R = daviesCutoff`).  The integrand is jointly continuous with compact support in
`x`, so the derivative in `τ` passes under the integral (`hasDerivAt_daviesEnergy`):

`E_R'(τ) = ∫ (2 v Δv + v² ∂_τ ξ) e^ξ ψ_R² dμ`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

section Energy

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M] [CompleteSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {H : M → M → ℝ → ℝ} {A : Set M}
  {ρ s₀ : ℝ} {p : M} {R : ℝ}

/-- The localized weighted energy `∫ v² e^ξ ψ_R² dμ`. -/
def daviesEnergy (μ : Measure M) (H : M → M → ℝ → ℝ) (A : Set M) (ρ s₀ : ℝ) (p : M) (R τ : ℝ) : ℝ :=
  ∫ x, daviesV μ H A τ x ^ 2 * Real.exp (daviesWeight A ρ s₀ τ x) * daviesCutoff p R x ^ 2 ∂μ

/-- The `τ`-derivative of the integrand of `daviesEnergy`, with `∂_τ v` replaced by `Δ v`. -/
def daviesEnergyDeriv (μ : Measure M) (H : M → M → ℝ → ℝ) (A : Set M) (ρ s₀ : ℝ) (p : M)
    (R τ : ℝ) (x : M) : ℝ :=
  (2 * daviesV μ H A τ x * rlap (𝔼 n) (daviesV μ H A τ) x +
      daviesV μ H A τ x ^ 2 * (-(daviesTrunc A ρ x ^ 2) / (2 * (s₀ + τ) ^ 2))) *
    Real.exp (daviesWeight A ρ s₀ τ x) * daviesCutoff p R x ^ 2

theorem daviesCutoff_eq_zero_of_notMem {R : ℝ} (hR : 0 < R) {x : M}
    (hx : x ∉ closedEBall p (ENNReal.ofReal (2 * R))) : daviesCutoff p R x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_daviesCutoff_subset p hR h)

theorem continuous_daviesCutoff {R : ℝ} (hR : 0 < R) : Continuous (daviesCutoff p R) :=
  (lipschitzWith_daviesCutoff p hR).continuous

theorem continuousOn_daviesWeight (hA : A.Nonempty) :
    ContinuousOn (fun q : ℝ × M ↦ daviesWeight A ρ s₀ q.1 q.2) {q : ℝ × M | 0 < s₀ + q.1} := by
  have hT : Continuous fun q : ℝ × M ↦ daviesTrunc A ρ q.2 :=
    (lipschitzWith_daviesTrunc hA ρ).continuous.comp continuous_snd
  unfold daviesWeight
  refine (hT.pow 2).continuousOn.div (by fun_prop) fun q hq ↦ ?_
  have : 0 < s₀ + q.1 := hq
  positivity

/-- Joint continuity of the derivative integrand on `(0, ∞) × M`. -/
theorem continuousOn_daviesEnergyDeriv (hH : IsHeatKernel n μ H) (hμ : IsRiemannianVolume n M μ)
    (hA : IsCompact (closure A)) (hAne : A.Nonempty) (hs₀ : 0 < s₀) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun q : ℝ × M ↦ daviesEnergyDeriv (n := n) μ H A ρ s₀ p R q.1 q.2)
      (Ioi 0 ×ˢ univ) := by
  have hv := daviesV_contMDiffOn hH hμ hA
  have h1 : ContinuousOn (fun q : ℝ × M ↦ daviesV μ H A q.1 q.2) (Ioi 0 ×ˢ univ) :=
    hv.continuousOn
  have h2 : ContinuousOn (fun q : ℝ × M ↦ rlap (𝔼 n) (daviesV μ H A q.1) q.2) (Ioi 0 ×ˢ univ) :=
    continuousOn_rlap hv
  have hT : Continuous fun q : ℝ × M ↦ daviesTrunc A ρ q.2 :=
    (lipschitzWith_daviesTrunc hAne ρ).continuous.comp continuous_snd
  have hmem : ∀ q ∈ (Ioi (0 : ℝ) ×ˢ (univ : Set M)), 0 < s₀ + q.1 := fun q hq ↦
    add_pos_of_pos_of_nonneg hs₀ (le_of_lt hq.1)
  have h3 : ContinuousOn (fun q : ℝ × M ↦ daviesWeight A ρ s₀ q.1 q.2) (Ioi 0 ×ˢ univ) :=
    (continuousOn_daviesWeight (ρ := ρ) (s₀ := s₀) hAne).mono hmem
  have h4 : ContinuousOn (fun q : ℝ × M ↦
      -(daviesTrunc A ρ q.2 ^ 2) / (2 * (s₀ + q.1) ^ 2)) (Ioi 0 ×ˢ univ) := by
    refine (hT.pow 2).neg.continuousOn.div (by fun_prop) fun q hq ↦ ?_
    have := hmem q hq
    positivity
  have h5 : Continuous fun q : ℝ × M ↦ daviesCutoff p R q.2 ^ 2 :=
    ((continuous_daviesCutoff hR).comp continuous_snd).pow 2
  unfold daviesEnergyDeriv
  exact (((continuousOn_const.mul h1 |>.mul h2).add ((h1.pow 2).mul h4)).mul
    (Real.continuous_exp.comp_continuousOn h3)).mul h5.continuousOn

/-- **Differentiation of the energy under the integral sign.** -/
theorem hasDerivAt_daviesEnergy (hH : IsHeatKernel n μ H) (hμ : IsRiemannianVolume n M μ)
    (hAm : MeasurableSet A) (hA : IsCompact (closure A)) (hAne : A.Nonempty)
    (hs₀ : 0 < s₀) {R : ℝ} (hR : 0 < R) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (daviesEnergy μ H A ρ s₀ p R)
      (∫ x, daviesEnergyDeriv (n := n) μ H A ρ s₀ p R τ x ∂μ) τ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hK : IsCompact (closedEBall p (ENNReal.ofReal (2 * R))) :=
    isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) p ENNReal.ofReal_ne_top
  set K := closedEBall p (ENNReal.ofReal (2 * R)) with hKdef
  have hKm : MeasurableSet K := hK.measurableSet
  have hv := daviesV_contMDiffOn hH hμ hA
  -- the integrand and its continuity
  set F : ℝ → M → ℝ := fun τ x ↦
    daviesV μ H A τ x ^ 2 * Real.exp (daviesWeight A ρ s₀ τ x) * daviesCutoff p R x ^ 2 with hF
  set F' : ℝ → M → ℝ := fun τ x ↦ daviesEnergyDeriv (n := n) μ H A ρ s₀ p R τ x with hF'
  have hFcont : ∀ τ' : ℝ, 0 < τ' → Continuous (F τ') := by
    intro τ' hτ'
    have h1 : Continuous (daviesV μ H A τ') :=
      (contMDiff_spaceSlice hv hτ').continuous
    have h3 : Continuous (daviesWeight A ρ s₀ τ') := by
      unfold daviesWeight
      exact ((lipschitzWith_daviesTrunc hAne ρ).continuous.pow 2).div_const _
    exact ((h1.pow 2).mul (Real.continuous_exp.comp h3)).mul
      ((continuous_daviesCutoff hR).pow 2)
  have hF'cont : ∀ τ' : ℝ, 0 < τ' → Continuous (F' τ') := fun τ' hτ' ↦ by
    have := (continuousOn_daviesEnergyDeriv hH hμ hA hAne hs₀ hR (ρ := ρ) (p := p)).comp_continuous
      (f := fun x : M ↦ ((τ', x) : ℝ × M)) (by fun_prop) (fun x ↦ ⟨hτ', trivial⟩)
    exact this
  have hF'zero : ∀ τ' x, x ∉ K → F' τ' x = 0 := fun τ' x hx ↦ by
    simp [hF', daviesEnergyDeriv, daviesCutoff_eq_zero_of_notMem hR hx]
  have hFzero : ∀ τ' x, x ∉ K → F τ' x = 0 := fun τ' x hx ↦ by
    simp [hF, daviesCutoff_eq_zero_of_notMem hR hx]
  -- the bound
  set ε : ℝ := τ / 2 with hε
  have hεpos : 0 < ε := by positivity
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := τ / 2) (b := 3 * τ / 2) |>.prod hK).exists_bound_of_continuousOn
    ((continuousOn_daviesEnergyDeriv hH hμ hA hAne hs₀ hR (ρ := ρ) (p := p)).mono
      (fun q hq ↦ ⟨by simp only [mem_Ioi]; linarith [hq.1.1], trivial⟩))
  have hbi : Integrable (K.indicator fun _ ↦ C) μ :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hKm
  have hfi : Integrable (F' τ) μ := by
    refine (hF'cont τ hτ).integrable_of_hasCompactSupport (HasCompactSupport.intro hK ?_)
    exact fun x hx ↦ hF'zero τ x hx
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F')
    (x₀ := τ) (bound := K.indicator fun _ ↦ C) (ball_mem_nhds τ hεpos)
    (Filter.eventually_of_mem (Ioi_mem_nhds hτ) fun τ' hτ' ↦ (hFcont τ' hτ').aestronglyMeasurable)
    ((hFcont τ hτ).integrable_of_hasCompactSupport (HasCompactSupport.intro hK
      fun x hx ↦ hFzero τ x hx))
    (hF'cont τ hτ).aestronglyMeasurable ?_ hbi ?_
  · exact hmain.2
  · refine Eventually.of_forall fun a τ' hτ' ↦ ?_
    have hτ'1 : τ / 2 < τ' ∧ τ' < τ + τ / 2 := by
      have := mem_ball.1 hτ'
      rw [Real.dist_eq, abs_lt] at this
      constructor <;> linarith [this.1, this.2]
    by_cases ha : a ∈ K
    · rw [indicator_of_mem ha]
      exact hC (τ', a) ⟨⟨hτ'1.1.le, by linarith [hτ'1.2]⟩, ha⟩
    · rw [indicator_of_notMem ha, hF'zero τ' a ha, norm_zero]
  · refine Eventually.of_forall fun a τ' hτ' ↦ ?_
    have hτ'1 : τ / 2 < τ' := by
      have := mem_ball.1 hτ'
      rw [Real.dist_eq, abs_lt] at this
      linarith [this.1]
    have hτ'0 : 0 < τ' := by linarith
    have hs' : 0 < s₀ + τ' := by linarith
    have h1 := daviesV_heat hH hμ hAm hA hτ'0 a
    have h2 := (hasDerivAt_daviesWeight (A := A) (ρ := ρ) hs' a).exp
    have h3 := ((h1.pow 2).mul h2).mul_const (daviesCutoff p R a ^ 2)
    refine h3.congr_deriv ?_
    simp only [hF', daviesEnergyDeriv, Pi.pow_apply]
    ring

end Energy

end RicciGeometry
