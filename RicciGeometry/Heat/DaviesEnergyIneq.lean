module

public import RicciGeometry.Heat.DaviesEnergyBound

/-!
# The energy inequality with cutoff

* `ae_energy_integrand_le`: almost everywhere,
  `-2 ⟨∇Φ, ∇v⟩ + v² ∂_τ ξ e^ξ ψ_R² ≤ err · v²` (Rademacher for `ψ_R`, `e^ξ`; the Hamilton-Jacobi
  cancellation; `davies_square_ineq`);
* `integral_daviesEnergyDeriv_le`: `E_R'(τ) ≤ err · μ(A)` (Green for the Lipschitz test function `Φ`,
  `∫ v² ≤ ∫ v ≤ μ(A)`);
* `daviesEnergy_le`: `E_R(t) ≤ E_R(σ) + err · μ(A) · (t - σ)` for `0 < σ ≤ t` (mean value inequality).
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

section Ineq

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M] [CompleteSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {H : M → M → ℝ → ℝ} {A : Set M}
  {ρ s₀ : ℝ} {p : M} {R : ℝ}

/-- **The pointwise energy estimate** (a.e.). -/
theorem ae_energy_integrand_le (hH : IsHeatKernel n μ H) (hμ : IsRiemannianVolume n M μ)
    (hA : IsCompact (closure A)) (hAne : A.Nonempty) (hρ : 0 ≤ ρ) (hs₀ : 0 < s₀) (hR : 0 < R)
    {τ : ℝ} (hτ : 0 < τ) :
    ∀ᵐ x ∂μ, -2 * ⟪rgrad (E := 𝔼 n) (daviesTest μ H A ρ s₀ p R τ) x,
        rgrad (E := 𝔼 n) (daviesV μ H A τ) x⟫ +
      daviesV μ H A τ x ^ 2 * (-(daviesTrunc A ρ x ^ 2) / (2 * (s₀ + τ) ^ 2)) *
        Real.exp (daviesWeight A ρ s₀ τ x) * daviesCutoff p R x ^ 2 ≤
      daviesErr ρ s₀ R * daviesV μ H A τ x ^ 2 := by
  have hs : 0 < s₀ + τ := by linarith
  have hvs : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (daviesV μ H A τ) :=
    contMDiff_spaceSlice (daviesV_contMDiffOn hH hμ hA) hτ
  filter_upwards [ae_mdifferentiableAt_of_lipschitzWith hμ (lipschitzWith_daviesCutoff p hR),
    ae_mdifferentiableAt_of_lipschitzWith hμ (lipschitzWith_exp_daviesWeight hAne hρ hs),
    ae_norm_rgrad_exp_daviesWeight_le (n := n) hμ hAne hρ hs] with x hψ hW hG
  have hv : MDiffAt (daviesV μ H A τ) x := (hvs x).mdifferentiableAt (by simp)
  have e : daviesTest μ H A ρ s₀ p R τ = fun z ↦ daviesV μ H A τ z *
      Real.exp (daviesWeight A ρ s₀ τ z) * daviesCutoff p R z ^ 2 := rfl
  rw [e, inner_rgrad_triple (n := n) hv hW hψ]
  have hψ0 := (daviesCutoff_mem_Icc p R x).1
  have hψ1 := (daviesCutoff_mem_Icc p R x).2
  have hW0 := Real.exp_pos (daviesWeight A ρ s₀ τ x)
  have hT0 := daviesTrunc_nonneg (A := A) hρ x
  have ha := abs_real_inner_le_norm (rgrad (E := 𝔼 n) (daviesCutoff p R) x)
    (rgrad (E := 𝔼 n) (daviesV μ H A τ) x)
  have hb := abs_real_inner_le_norm
    (rgrad (E := 𝔼 n) (fun z ↦ Real.exp (daviesWeight A ρ s₀ τ z)) x)
    (rgrad (E := 𝔼 n) (daviesV μ H A τ) x)
  have hg := norm_rgrad_daviesCutoff_le (n := n) p hR x
  have hθ0 : 0 ≤ daviesTrunc A ρ x / (s₀ + τ) := by positivity
  have hθθ : daviesTrunc A ρ x / (s₀ + τ) ≤ ρ / s₀ :=
    div_le_div₀ hρ (daviesTrunc_le A ρ x) hs₀ (by linarith)
  have hWle : Real.exp (daviesWeight A ρ s₀ τ x) ≤ Real.exp (ρ ^ 2 / (2 * s₀)) := by
    refine Real.exp_le_exp.mpr ((daviesWeight_le hρ hs x).trans ?_)
    exact div_le_div_of_nonneg_left (sq_nonneg ρ) (by positivity) (by linarith)
  set a := ⟪rgrad (E := 𝔼 n) (daviesCutoff p R) x, rgrad (E := 𝔼 n) (daviesV μ H A τ) x⟫
  set b := ⟪rgrad (E := 𝔼 n) (fun z ↦ Real.exp (daviesWeight A ρ s₀ τ z)) x,
    rgrad (E := 𝔼 n) (daviesV μ H A τ) x⟫
  set N := ‖rgrad (E := 𝔼 n) (daviesV μ H A τ) x‖
  set G := ‖rgrad (E := 𝔼 n) (fun z ↦ Real.exp (daviesWeight A ρ s₀ τ z)) x‖
  set g := ‖rgrad (E := 𝔼 n) (daviesCutoff p R) x‖
  set vv := daviesV μ H A τ x
  set W := Real.exp (daviesWeight A ρ s₀ τ x)
  set ψx := daviesCutoff p R x
  set T := daviesTrunc A ρ x
  have hsq := davies_square_ineq W ψx N G g vv (T / (s₀ + τ)) (ρ / s₀) (1 / R) hW0 hψ0 hψ1
    (norm_nonneg _) (norm_nonneg _) hG hθ0 (norm_nonneg _) hg hθθ
  have f1 : -(vv * a) ≤ |vv| * (g * N) := by
    calc -(vv * a) ≤ |vv * a| := neg_le_abs _
      _ = |vv| * |a| := abs_mul _ _
      _ ≤ |vv| * (g * N) := mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  have f2 : -(vv * b) ≤ |vv| * (G * N) := by
    calc -(vv * b) ≤ |vv * b| := neg_le_abs _
      _ = |vv| * |b| := abs_mul _ _
      _ ≤ |vv| * (G * N) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left f1 (by positivity : 0 ≤ 4 * W * ψx)
  have h2 := mul_le_mul_of_nonneg_left f2 (by positivity : 0 ≤ 2 * ψx ^ 2)
  have h3 : vv ^ 2 * (-(T ^ 2) / (2 * (s₀ + τ) ^ 2)) * W * ψx ^ 2 =
      -(vv ^ 2 * ψx ^ 2 * W * (T / (s₀ + τ)) ^ 2 / 2) := by
    field_simp
  have h4 : W * vv ^ 2 * (2 * (ρ / s₀) * (1 / R) + 2 * (1 / R) ^ 2) ≤
      daviesErr ρ s₀ R * vv ^ 2 := by
    unfold daviesErr
    have hQ : 0 ≤ 2 * (ρ / s₀) * (1 / R) + 2 * (1 / R) ^ 2 := by positivity
    calc W * vv ^ 2 * (2 * (ρ / s₀) * (1 / R) + 2 * (1 / R) ^ 2)
        = (W * (2 * (ρ / s₀) * (1 / R) + 2 * (1 / R) ^ 2)) * vv ^ 2 := by ring
      _ ≤ (Real.exp (ρ ^ 2 / (2 * s₀)) * (2 * (ρ / s₀) * (1 / R) + 2 * (1 / R) ^ 2)) * vv ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWle hQ) (sq_nonneg _)
  nlinarith [hsq, h1, h2, h3, h4]

end Ineq

end RicciGeometry
