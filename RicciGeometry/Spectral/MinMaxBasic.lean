module

public import RicciGeometry.Spectral.MinMax
public import RicciGeometry.Analysis.SobolevPoincare
public import IntermediateCurvature.PDE.Dirichlet2
public import IntermediateCurvature.Analysis.ChengYauEstimate

/-!
# Basic API of the min–max values `λ_j`

On a closed Riemannian `n`-manifold with Riemannian volume `μ` (`IsRiemannianVolume n M μ`):

* `integral_sq_pos_of_ne_zero`: `∫ f² > 0` for a continuous `f ≠ 0`;
* `nonneg_of_mem_minMaxSet`, `minMaxEigenvalue_nonneg`: `0 ≤ λ_j`;
* `minMaxEigenvalue_zero`: `λ₀ = 0` (constants);
* `minMaxSet_succ_subset`, `monotone_minMaxEigenvalue`: `λ₀ ≤ λ₁ ≤ λ₂ ≤ ⋯`;
* `le_minMaxEigenvalue_of_forall`: the `le_csInf` wrapper giving lower bounds on `λ_j`;
* the Bochner/lower-integral conversions `ofReal_integral_eq_lintegral_of_continuous`,
  `ofReal_integral_sq_eq_lintegral`, `ofReal_integral_inner_rgrad_eq_lintegral`, used to pass from
  the Rayleigh quotient (`∫`) to the `lintegral` form of the Poincaré inequalities.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Conversion

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [CompactSpace X] {ν : Measure X} [IsFiniteMeasure ν]

/-- Bochner/lower-integral conversion: for a continuous nonnegative function on a compact space
with finite measure, `ofReal ∫ g = ∫⁻ ofReal g`. -/
theorem ofReal_integral_eq_lintegral_of_continuous {g : X → ℝ} (hg : Continuous g)
    (h0 : ∀ z, 0 ≤ g z) :
    ENNReal.ofReal (∫ z, g z ∂ν) = ∫⁻ z, ENNReal.ofReal (g z) ∂ν :=
  ofReal_integral_eq_lintegral_ofReal
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (Filter.Eventually.of_forall h0)

/-- `ofReal ∫ f² = ∫⁻ ofReal (f²)` for a continuous function on a compact space. -/
theorem ofReal_integral_sq_eq_lintegral {f : X → ℝ} (hf : Continuous f) :
    ENNReal.ofReal (∫ z, f z ^ 2 ∂ν) = ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂ν :=
  ofReal_integral_eq_lintegral_of_continuous (hf.pow 2) fun _ ↦ sq_nonneg _

end Conversion

section Basic

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- `ofReal ∫ ⟨∇u, ∇u⟩ = ∫⁻ ofReal ‖∇u‖²` for `u` of class `C²` on a closed manifold with its
Riemannian volume. -/
theorem ofReal_integral_inner_rgrad_eq_lintegral [CompactSpace M] (hμ : IsRiemannianVolume n M μ)
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) 2 u) :
    ENNReal.ofReal (∫ z, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _ (rgrad (E := 𝔼 n) u z)
      (rgrad (E := 𝔼 n) u z) ∂μ) = ∫⁻ z, ENNReal.ofReal (‖rgrad (E := 𝔼 n) u z‖ ^ 2) ∂μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have : IsFiniteMeasure μ := inferInstance
  have e1 : ∀ z, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _ (rgrad (E := 𝔼 n) u z)
      (rgrad (E := 𝔼 n) u z) = ‖rgrad (E := 𝔼 n) u z‖ ^ 2 :=
    fun z ↦ real_inner_self_eq_norm_sq _
  simp only [e1]
  exact ofReal_integral_sq_eq_lintegral (continuous_norm_rgrad_of_two hu)

variable [CompactSpace M]

/-- `∫ f² > 0` for a continuous `f ≠ 0` on a closed manifold with its Riemannian volume. -/
theorem integral_sq_pos_of_ne_zero (hμ : IsRiemannianVolume n M μ) {f : M → ℝ}
    (hf : Continuous f) (hne : f ≠ 0) : 0 < ∫ z, f z ^ 2 ∂μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have := PDE.isOpenPosMeasure_of_isRiemannianVolume hμ
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
  exact (hf.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _) (fun z ↦ sq_nonneg (f z)) (x := x)
    (pow_ne_zero 2 hx)

/-- Every admissible Rayleigh bound is nonnegative. -/
theorem nonneg_of_mem_minMaxSet (hμ : IsRiemannianVolume n M μ) {j : ℕ} {Λ : ℝ}
    (hΛ : Λ ∈ minMaxSet n M μ j) : 0 ≤ Λ := by
  obtain ⟨V, hV, hsm, hray⟩ := hΛ
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hV]; omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hf0 : (v : M → ℝ) ≠ 0 := fun h ↦ hv (Subtype.ext h)
  have hpos := integral_sq_pos_of_ne_zero hμ (hsm _ v.2).continuous hf0
  have h1 := hray _ v.2
  have h2 : 0 ≤ ∫ z, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _ (rgrad (E := 𝔼 n) (v : M → ℝ) z)
      (rgrad (E := 𝔼 n) (v : M → ℝ) z) ∂μ :=
    integral_nonneg fun z ↦ real_inner_self_nonneg
  exact (mul_nonneg_iff_of_pos_right hpos).1 (h2.trans h1)

/-- `0 ≤ λ_j`. -/
theorem minMaxEigenvalue_nonneg (hμ : IsRiemannianVolume n M μ) (j : ℕ) :
    0 ≤ minMaxEigenvalue n M μ j :=
  Real.sInf_nonneg fun _ hΛ ↦ nonneg_of_mem_minMaxSet hμ hΛ

/-- `λ₀ = 0`: the constants have Rayleigh quotient `0`. -/
theorem minMaxEigenvalue_zero [Nonempty M] (hμ : IsRiemannianVolume n M μ) :
    minMaxEigenvalue n M μ 0 = 0 := by
  refine le_antisymm ?_ (minMaxEigenvalue_nonneg hμ 0)
  refine csInf_le ⟨0, fun Λ hΛ ↦ nonneg_of_mem_minMaxSet hμ hΛ⟩ ?_
  have h1ne : (fun _ : M ↦ (1 : ℝ)) ≠ 0 := fun h ↦ by
    have := congr_fun h (Classical.arbitrary M)
    simp at this
  refine ⟨Submodule.span ℝ {fun _ : M ↦ (1 : ℝ)}, by simpa using finrank_span_singleton h1ne,
    ?_, ?_⟩
  · intro f hf
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
    have : (a • fun _ : M ↦ (1 : ℝ)) = fun _ ↦ a := by ext; simp
    rw [this]
    exact contMDiff_const
  · intro f hf
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
    have : (a • fun _ : M ↦ (1 : ℝ)) = fun _ ↦ a := by ext; simp
    rw [this]
    simp [rgrad_const]

/-- A `(j+2)`-dimensional space contains a `(j+1)`-dimensional subspace, so the defining sets are
decreasing in `j`. -/
theorem minMaxSet_succ_subset (n : ℕ) (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M]
    [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [MeasurableSpace M] (μ : Measure M) (j : ℕ) :
    minMaxSet n M μ (j + 1) ⊆ minMaxSet n M μ j := by
  rintro Λ ⟨V, hV, hsm, hray⟩
  have : Module.Finite ℝ V := Module.finite_of_finrank_pos (by rw [hV]; omega)
  let b := Module.finBasisOfFinrankEq ℝ V hV
  have hli : LinearIndependent ℝ (fun i : Fin (j + 1) ↦ ((b (Fin.castSucc i) : V) : M → ℝ)) := by
    have h1 := b.linearIndependent.comp Fin.castSucc (Fin.castSucc_injective _)
    exact h1.map' V.subtype (Submodule.ker_subtype V)
  refine ⟨Submodule.span ℝ (Set.range fun i : Fin (j + 1) ↦ ((b (Fin.castSucc i) : V) : M → ℝ)),
    by rw [finrank_span_eq_card hli, Fintype.card_fin], ?_, ?_⟩
  all_goals
    have hle : Submodule.span ℝ (Set.range fun i : Fin (j + 1) ↦ ((b (Fin.castSucc i) : V) :
        M → ℝ)) ≤ V := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (b (Fin.castSucc i)).2
  · exact fun f hf ↦ hsm f (hle hf)
  · exact fun f hf ↦ hray f (hle hf)

end Basic

section Chain

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [CompactSpace M] [ConnectedSpace M] [Nonempty M]

/-- `λ₀ ≤ λ₁ ≤ λ₂ ≤ ⋯` (the printed chain, apart from the strict step `λ₀ < λ₁`). -/
theorem monotone_minMaxEigenvalue (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) :
    Monotone (minMaxEigenvalue n M μ) :=
  monotone_nat_of_le_succ fun j ↦
    csInf_le_csInf ⟨0, fun _ hΛ ↦ nonneg_of_mem_minMaxSet hμ hΛ⟩
      (minMaxSet_nonempty hn hμ (j + 1)) (minMaxSet_succ_subset n M μ j)

/-- Lower bounds for `λ_j`: if `L ≤ Λ` for every admissible `(Λ, V)` (and the defining set is
nonempty, which holds by `minMaxSet_nonempty`), then `L ≤ λ_j`. -/
theorem le_minMaxEigenvalue_of_forall (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {j : ℕ}
    {L : ℝ} (h : ∀ (Λ : ℝ) (V : Submodule ℝ (M → ℝ)), Module.finrank ℝ V = j + 1 →
      (∀ f ∈ V, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ f) →
      (∀ f ∈ V, ∫ z, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _ (rgrad (E := 𝔼 n) f z)
        (rgrad (E := 𝔼 n) f z) ∂μ ≤ Λ * ∫ z, f z ^ 2 ∂μ) → L ≤ Λ) :
    L ≤ minMaxEigenvalue n M μ j :=
  le_csInf (minMaxSet_nonempty hn hμ j) fun Λ ⟨V, h1, h2, h3⟩ ↦ h Λ V h1 h2 h3

end Chain

end RicciGeometry
