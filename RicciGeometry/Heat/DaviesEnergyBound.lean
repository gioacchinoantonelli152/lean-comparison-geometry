module

public import RicciGeometry.Heat.DaviesEnergyDeriv
public import RicciGeometry.Heat.DaviesEnergyAlg

/-!
# The energy inequality with cutoff

With the test function `Φ = v e^ξ ψ_R²` (Lipschitz with compact support), Green's identity for Lipschitz test
functions gives `∫ 2 Φ Δv = -2 ∫ ⟨∇Φ, ∇v⟩`, so
`E_R'(τ) = ∫ (-2 ⟨∇Φ, ∇v⟩ + v² ∂_τ ξ e^ξ ψ_R²) dμ`.  The pointwise algebra `davies_square_ineq`
(with the exact Hamilton-Jacobi cancellation for the truncated weight and the a.e. gradient bounds of
`DaviesWeight.lean`) bounds the integrand by `err(ρ, s₀, R) v²`, with `err = e^{ρ²/(2 s₀)} (2ρ/(s₀ R) + 2/R²)`,
and `∫ v² ≤ ∫ v ≤ μ(A)`.  Hence `E_R' ≤ err · μ(A)`, and
`daviesEnergy_le`: `E_R(t) ≤ E_R(σ) + err · μ(A) (t - σ)` for `0 < σ ≤ t`.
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

section Bound

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M] [CompleteSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {H : M → M → ℝ → ℝ} {A : Set M}
  {ρ s₀ : ℝ} {p : M} {R : ℝ}

/-- The test function `Φ = v e^ξ ψ_R²`. -/
def daviesTest (μ : Measure M) (H : M → M → ℝ → ℝ) (A : Set M) (ρ s₀ : ℝ) (p : M) (R τ : ℝ)
    (x : M) : ℝ :=
  daviesV μ H A τ x * Real.exp (daviesWeight A ρ s₀ τ x) * daviesCutoff p R x ^ 2

/-- The cutoff error constant `e^{ρ²/(2 s₀)} (2 (ρ/s₀)(1/R) + 2 (1/R)²)`. -/
def daviesErr (ρ s₀ R : ℝ) : ℝ :=
  Real.exp (ρ ^ 2 / (2 * s₀)) * (2 * (ρ / s₀) * (1 / R) + 2 * (1 / R) ^ 2)

theorem daviesErr_nonneg (hρ : 0 ≤ ρ) (hs₀ : 0 < s₀) (hR : 0 < R) : 0 ≤ daviesErr ρ s₀ R := by
  unfold daviesErr; positivity

theorem daviesTest_eq_zero_of_notMem (hR : 0 < R) {τ : ℝ} {x : M}
    (hx : x ∉ closedEBall p (ENNReal.ofReal (2 * R))) :
    daviesTest μ H A ρ s₀ p R τ x = 0 := by
  simp [daviesTest, daviesCutoff_eq_zero_of_notMem hR hx]

theorem tsupport_daviesTest_subset (hR : 0 < R) (τ : ℝ) :
    tsupport (daviesTest μ H A ρ s₀ p R τ) ⊆ closedEBall p (ENNReal.ofReal (2 * R)) := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedEBall
  by_contra h
  exact hx (daviesTest_eq_zero_of_notMem hR h)

theorem hasCompactSupport_daviesTest (hK : IsCompact (closedEBall p (ENNReal.ofReal (2 * R))))
    (hR : 0 < R) (τ : ℝ) : HasCompactSupport (daviesTest μ H A ρ s₀ p R τ) :=
  hK.of_isClosed_subset (isClosed_tsupport _) (tsupport_daviesTest_subset hR τ)

/-- A bounded Lipschitz constant, from a real bound. -/
theorem exists_nnreal_abs_le {X : Type*} {f : X → ℝ} {b : ℝ} (h : ∀ x, |f x| ≤ b) :
    ∃ B : ℝ≥0, ∀ x, |f x| ≤ B := ⟨b.toNNReal, fun x ↦ (h x).trans (Real.le_coe_toNNReal b)⟩

/-- **The test function is Lipschitz**, and there is a smooth compactly supported `v_c` agreeing with `v`
near the support. -/
theorem exists_lipschitz_daviesTest (hH : IsHeatKernel n μ H) (hμ : IsRiemannianVolume n M μ)
    (hA : IsCompact (closure A)) (hAne : A.Nonempty) (hρ : 0 ≤ ρ) (hs₀ : 0 < s₀) (hR : 0 < R)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ (vc : M → ℝ) (K₁ K₂ : ℝ≥0), ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ vc ∧ HasCompactSupport vc ∧
      (∀ x ∈ closedEBall p (ENNReal.ofReal (2 * R)), vc =ᶠ[𝓝 x] daviesV μ H A τ) ∧
      LipschitzWith K₁ vc ∧ LipschitzWith K₂ (daviesTest μ H A ρ s₀ p R τ) := by
  have hs : 0 < s₀ + τ := by linarith
  have hK : IsCompact (closedEBall p (ENNReal.ofReal (2 * R))) :=
    isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) p ENNReal.ofReal_ne_top
  have hvs : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (daviesV μ H A τ) :=
    contMDiff_spaceSlice (daviesV_contMDiffOn hH hμ hA) hτ
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  obtain ⟨vc, hvc, hvcc, -, hvceq⟩ := exists_global_eq_near (n := n) isOpen_univ hK
    (subset_univ _) hvs.contMDiffOn
  obtain ⟨K₁, hK₁⟩ := exists_lipschitzWith_of_contMDiff (n := n) hvc hvcc
  obtain ⟨Cv, hCv⟩ := hvc.continuous.bounded_above_of_compact_support hvcc
  obtain ⟨Bv, hBv⟩ := exists_nnreal_abs_le (f := vc) (b := Cv) fun x ↦ by
    simpa [Real.norm_eq_abs] using hCv x
  have hLE := lipschitzWith_exp_daviesWeight (A := A) (ρ := ρ) (s₀ := s₀) (τ := τ) hAne hρ hs
  have hBE : ∀ x, |Real.exp (daviesWeight A ρ s₀ τ x)| ≤ Real.exp (ρ ^ 2 / (2 * (s₀ + τ))) := by
    intro x
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (daviesWeight_le hρ hs x)
  obtain ⟨BE, hBE'⟩ := exists_nnreal_abs_le hBE
  have hLψ := lipschitzWith_daviesCutoff p hR
  have hBψ : ∀ x, |daviesCutoff p R x| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg (daviesCutoff_mem_Icc p R x).1]; exact (daviesCutoff_mem_Icc p R x).2
  have hL1 := lipschitzWith_mul_of_abs_le hK₁ hLE hBv hBE'
  have hL2 := lipschitzWith_mul_of_abs_le hLψ hLψ (A := 1) (B := 1)
    (by simpa using hBψ) (by simpa using hBψ)
  have hB1 : ∀ x, |vc x * Real.exp (daviesWeight A ρ s₀ τ x)| ≤ (Bv * BE : ℝ≥0) := fun x ↦ by
    rw [abs_mul, NNReal.coe_mul]
    exact mul_le_mul (hBv x) (hBE' x) (abs_nonneg _) (NNReal.coe_nonneg _)
  have hB2 : ∀ x, |daviesCutoff p R x * daviesCutoff p R x| ≤ ((1 : ℝ≥0) : ℝ) := fun x ↦ by
    rw [abs_mul]
    have := hBψ x
    simp only [NNReal.coe_one]
    nlinarith [abs_nonneg (daviesCutoff p R x)]
  have hL3 := lipschitzWith_mul_of_abs_le hL1 hL2 hB1 hB2
  have hfun : daviesTest μ H A ρ s₀ p R τ =
      fun x ↦ (vc x * Real.exp (daviesWeight A ρ s₀ τ x)) *
        (daviesCutoff p R x * daviesCutoff p R x) := by
    funext x
    simp only [daviesTest]
    by_cases hx : x ∈ closedEBall p (ENNReal.ofReal (2 * R))
    · rw [(hvceq x hx).eq_of_nhds, sq]
    · simp [daviesCutoff_eq_zero_of_notMem hR hx]
  exact ⟨vc, K₁, _, hvc, hvcc, hvceq, hK₁, by rw [hfun]; exact hL3⟩

/-- The product rule for the gradient of `v W ψ²` against `∇ v`. -/
theorem inner_rgrad_triple {v W ψ : M → ℝ} {x : M} (hv : MDiffAt v x) (hW : MDiffAt W x)
    (hψ : MDiffAt ψ x) :
    ⟪rgrad (E := 𝔼 n) (fun z ↦ v z * W z * ψ z ^ 2) x, rgrad (E := 𝔼 n) v x⟫ =
      2 * v x * W x * ψ x * ⟪rgrad (E := 𝔼 n) ψ x, rgrad (E := 𝔼 n) v x⟫ +
        v x * ψ x ^ 2 * ⟪rgrad (E := 𝔼 n) W x, rgrad (E := 𝔼 n) v x⟫ +
        W x * ψ x ^ 2 * ‖rgrad (E := 𝔼 n) v x‖ ^ 2 := by
  have hψ2 : rgrad (E := 𝔼 n) (fun z ↦ ψ z ^ 2) x = (2 * ψ x) • rgrad (E := 𝔼 n) ψ x := by
    have h := rgrad_comp (E := 𝔼 n) (h := fun s : ℝ ↦ s ^ 2) (g := ψ) (y := x)
      (differentiableAt_pow 2) hψ
    have hd : deriv (fun s : ℝ ↦ s ^ 2) (ψ x) = 2 * ψ x := by simp
    rw [hd] at h
    exact h
  have hψ2d : MDiffAt (fun z ↦ ψ z ^ 2) x :=
    (differentiableAt_pow 2).comp_mdifferentiableAt hψ
  have hvW : MDiffAt (fun z ↦ v z * W z) x := hv.mul hW
  have h1 := rgrad_mul (E := 𝔼 n) hvW hψ2d
  have h2 := rgrad_mul (E := 𝔼 n) hv hW
  simp only [h2, hψ2] at h1
  rw [h1]
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

end Bound

end RicciGeometry
