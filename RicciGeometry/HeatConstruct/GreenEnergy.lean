module

public import RicciGeometry.HeatConstruct.GreenFn
public import RicciGeometry.HeatConstruct.L2Zero
public import RicciGeometry.Poisson.GlobalPoincare

/-!
# Energy identity, symmetry, `L²` bound and positivity of the Green operator

For smooth mean-zero `f`, `g` on a closed connected manifold, with `G = heatGreenFn`:

* `heatGreen_inner_grad`: `∫ ⟨∇Gf, ∇Gg⟩ = ∫ (Gf) g` (Green's identity);
* `heatGreen_energy`: `∫ |∇Gf|² = ∫ (Gf) f`;
* `heatGreen_symm`: `∫ (Gf) g = ∫ f (Gg)`;
* `heatGreen_bound`: `∫ (Gf)² ≤ C² ∫ f²` and `∫ |∇Gf|² ≤ C ∫ f²` (`C` the Poincaré constant);
* `heatGreen_pos`: `∫ f (Gf) ≥ 0`, and `= 0` only if `f = 0`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [ConnectedSpace M] {μ : Measure M}

/-- **Green's identity for `G`**: `∫ ⟨∇Gf, ∇Gg⟩ = ∫ (Gf) g`. -/
theorem heatGreen_inner_grad (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {f g : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f) (hf0 : ∫ x, f x ∂μ = 0)
    (hg : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ g) (hg0 : ∫ x, g x ∂μ = 0) :
    ∫ z, ⟪rgrad (E := 𝔼 n) (heatGreenFn hn hμ f) z, rgrad (E := 𝔼 n) (heatGreenFn hn hμ g) z⟫ ∂μ
      = ∫ z, heatGreenFn hn hμ f z * g z ∂μ := by
  obtain ⟨f1, f2, f3⟩ := heatGreenFn_spec hn hμ hf hf0
  obtain ⟨g1, g2, g3⟩ := heatGreenFn_spec hn hμ hg hg0
  have h := integral_mul_rlap hμ (f := heatGreenFn hn hμ f) (h := heatGreenFn hn hμ g)
    (f1.of_le (by simp)) (g1.of_le (by simp)) isCompact_univ (K := univ)
    (fun z hz ↦ absurd (mem_univ z) hz)
  have e : (fun z ↦ heatGreenFn hn hμ f z * rlap (𝔼 n) (heatGreenFn hn hμ g) z) =
      fun z ↦ -(heatGreenFn hn hμ f z * g z) := funext fun z ↦ by rw [g2 z]; ring
  rw [e, integral_neg] at h
  linarith

/-- **Energy identity**: `∫ |∇Gf|² = ∫ (Gf) f`. -/
theorem heatGreen_energy (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f) (hf0 : ∫ x, f x ∂μ = 0) :
    ∫ z, ‖rgrad (E := 𝔼 n) (heatGreenFn hn hμ f) z‖ ^ 2 ∂μ = ∫ z, heatGreenFn hn hμ f z * f z ∂μ := by
  rw [← heatGreen_inner_grad hn hμ hf hf0 hf hf0]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ (real_inner_self_eq_norm_sq _).symm)

/-- **Symmetry of `G`**: `∫ (Gf) g = ∫ f (Gg)`. -/
theorem heatGreen_symm (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {f g : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f) (hf0 : ∫ x, f x ∂μ = 0)
    (hg : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ g) (hg0 : ∫ x, g x ∂μ = 0) :
    ∫ z, heatGreenFn hn hμ f z * g z ∂μ = ∫ z, f z * heatGreenFn hn hμ g z ∂μ := by
  rw [← heatGreen_inner_grad hn hμ hf hf0 hg hg0]
  have h := heatGreen_inner_grad hn hμ hg hg0 hf hf0
  have e : (fun z ↦ f z * heatGreenFn hn hμ g z) = fun z ↦ heatGreenFn hn hμ g z * f z :=
    funext fun z ↦ mul_comm _ _
  rw [e, ← h]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ real_inner_comm _ _)

/-- The squared `L²` norm of a continuous function. -/
theorem heatGreen_norm_sq (hμ : IsRiemannianVolume n M μ) (f : C(M, ℝ)) :
    ‖heatL2ToL2 hμ f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, heatL2_inner_toL2]
  simp [sq]

/-- Cauchy–Schwarz for continuous functions on a closed manifold. -/
theorem heatGreen_cs (hμ : IsRiemannianVolume n M μ) {f g : M → ℝ} (hf : Continuous f)
    (hg : Continuous g) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have h := real_inner_mul_inner_self_le (heatL2ToL2 hμ ⟨f, hf⟩) (heatL2ToL2 hμ ⟨g, hg⟩)
  rw [heatL2_inner_toL2, heatL2_inner_toL2, heatL2_inner_toL2] at h
  simpa [sq] using h

/-- **Energy and `L²` bounds for `G`** with the global Poincaré constant `C`:
`∫ (Gf)² ≤ C² ∫ f²` and `∫ |∇Gf|² ≤ C ∫ f²`. -/
theorem heatGreen_bound (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f → ∫ x, f x ∂μ = 0 →
      (∫ x, heatGreenFn hn hμ f x ^ 2 ∂μ ≤ C ^ 2 * ∫ x, f x ^ 2 ∂μ) ∧
      ∫ z, ‖rgrad (E := 𝔼 n) (heatGreenFn hn hμ f) z‖ ^ 2 ∂μ ≤ C * ∫ x, f x ^ 2 ∂μ := by
  obtain ⟨C, hC, hP⟩ := exists_global_poincare (n := n) (M := M) (μ := μ) hn hμ
  refine ⟨C, hC, fun f hf hf0 ↦ ?_⟩
  obtain ⟨f1, f2, f3⟩ := heatGreenFn_spec hn hμ hf hf0
  set u := heatGreenFn hn hμ f with hu
  have hE := heatGreen_energy hn hμ hf hf0
  have hP' := hP u f1 f3
  have hcs := heatGreen_cs hμ f1.continuous hf.continuous
  have hF : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hA : 0 ≤ ∫ x, u x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hE0 : 0 ≤ ∫ z, u z * f z ∂μ := by
    rw [← hE]; exact integral_nonneg fun _ ↦ sq_nonneg _
  set A := ∫ x, u x ^ 2 ∂μ
  set F := ∫ x, f x ^ 2 ∂μ
  set E := ∫ z, u z * f z ∂μ
  rw [hE] at hP'
  have hAle : A ≤ C ^ 2 * F := by
    rcases hA.eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · have h1 : A ^ 2 ≤ C ^ 2 * (F * A) := by nlinarith [mul_le_mul_of_nonneg_left hP' hA]
      nlinarith
  refine ⟨hAle, ?_⟩
  rw [hE]
  by_contra hlt
  push_neg at hlt
  nlinarith [mul_nonneg hC hF, mul_nonneg (mul_nonneg hC hF) (mul_nonneg hC hF)]

/-- A smooth function with vanishing energy has vanishing gradient. -/
theorem heatGreen_rgrad_eq_zero (hμ : IsRiemannianVolume n M μ) {w : M → ℝ}
    (hw : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ w) (h0 : ∫ z, ‖rgrad (E := 𝔼 n) w z‖ ^ 2 ∂μ = 0)
    (z : M) : rgrad (E := 𝔼 n) w z = 0 := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have := heatL2_isOpenPosMeasure hμ
  by_contra hne
  have hcont := (continuous_norm_rgrad (n := n) (M := M) hw).pow 2
  have hpos : 0 < ∫ z, ‖rgrad (E := 𝔼 n) w z‖ ^ 2 ∂μ :=
    hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero (HasCompactSupport.of_compactSpace _)
      (fun _ ↦ sq_nonneg _) (x := z) (pow_ne_zero 2 (norm_ne_zero_iff.2 hne))
  linarith

/-- **Positivity of `G`**: `∫ f (Gf) ≥ 0`, with equality only for `f = 0`. -/
theorem heatGreen_pos (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f) (hf0 : ∫ x, f x ∂μ = 0) :
    0 ≤ ∫ z, f z * heatGreenFn hn hμ f z ∂μ ∧
      (∫ z, f z * heatGreenFn hn hμ f z ∂μ = 0 → f = 0) := by
  obtain ⟨f1, f2, f3⟩ := heatGreenFn_spec hn hμ hf hf0
  have hE := heatGreen_energy hn hμ hf hf0
  have e : (fun z ↦ f z * heatGreenFn hn hμ f z) = fun z ↦ heatGreenFn hn hμ f z * f z :=
    funext fun z ↦ mul_comm _ _
  rw [e, ← hE]
  refine ⟨integral_nonneg fun _ ↦ sq_nonneg _, fun h0 ↦ ?_⟩
  have hg := heatGreen_rgrad_eq_zero hμ f1 h0
  obtain ⟨c, hc⟩ := eq_const_of_rgrad_eq_zero (n := n) (u := heatGreenFn hn hμ f)
    (fun z ↦ (f1 z).mdifferentiableAt (by simp)) hg
  funext x
  have h1 : rlap (𝔼 n) (heatGreenFn hn hμ f) x = 0 := by
    have : heatGreenFn hn hμ f = fun _ ↦ c := funext hc
    rw [this, rlap_const]
  have := f2 x
  rw [h1] at this
  simpa using this.symm

end RicciGeometry
