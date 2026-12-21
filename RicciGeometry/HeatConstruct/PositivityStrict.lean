module

public import RicciGeometry.HeatConstruct.PositivityNonneg
public import RicciGeometry.Heat.LiYauHarnack

/-!
# Positivity of the eigen-kernel, part 3: strict positivity under `Ric ≥ 0`

On a closed connected manifold with `Ric ≥ 0`, if `H ≥ 0` (part 2) and `H(·, y, ·)` is jointly smooth
for `t > 0` and solves the heat equation, then `H > 0`:

* `H(w, w, t) = ∫ H(w, z, t/2)² dμ(z) > 0` (semigroup, symmetry, mass one);
* the Li-Yau Harnack inequality (Theorem 11.6 (2)) for `H(·, w, ·) + ε > 0` gives
  `H(w, w, t/2) + ε ≤ (H(y, w, t) + ε) C` with `C` independent of `ε`; let `ε → 0`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [ConnectedSpace M]
  {μ : Measure M} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {ι : Type*} [Countable ι]
  {φ : ι → M → ℝ} {lam : ι → ℝ}

/-- On the diagonal the kernel is positive: `H(w, w, t) = ∫ H(w, z, t/2)² dμ(z) > 0`. -/
theorem heatPos_diag_pos (h : HeatKerEigenData μ φ lam) (w : M) {t : ℝ} (ht : 0 < t) :
    0 < heatKer μ φ lam w w t := by
  have ht2 : 0 < t / 2 := by positivity
  have hs := heatKer_semigroup h ht2 ht2 w w
  rw [add_halves] at hs
  have hsq : heatKer μ φ lam w w t =
      ∫ z, heatKer μ φ lam w z (t / 2) * heatKer μ φ lam w z (t / 2) ∂μ := by
    rw [hs]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by
      simp only [heatKer_symm (μ := μ) (φ := φ) (lam := lam) z w])
  have hc : Continuous (fun z ↦ heatKer μ φ lam w z (t / 2)) := heatKer_continuous_right h ht2 w
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, heatKer μ φ lam w z₀ (t / 2) ≠ 0 := by
    by_contra hall
    have hall' : ∀ z, heatKer μ φ lam w z (t / 2) = 0 := fun z ↦ by
      by_contra hz
      exact hall ⟨z, hz⟩
    have := heatKer_mass_right h ht2 w
    simp [hall'] at this
  rw [hsq]
  exact (hc.mul hc).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _) (fun z ↦ mul_self_nonneg _) (x := z₀)
    (mul_ne_zero hz₀ hz₀)

/-- **Strict positivity of the eigen-kernel** under `Ric ≥ 0`, given `H ≥ 0`, joint smoothness of
`H(·, y, ·)` for `t > 0` and the heat equation. -/
theorem heatPos_ker_pos (hRic : RicciGE n M 0) (h : HeatKerEigenData μ φ lam)
    (hnn : ∀ x y t, 0 < t → 0 ≤ heatKer μ φ lam x y t)
    (hS2 : ∀ y t, 0 < t → ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 (fun z ↦ heatKer μ φ lam z y t))
    (hS : ∀ y, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞
      (uncurry fun t x ↦ heatKer μ φ lam x y t) (Set.Ioi 0 ×ˢ Set.univ))
    (hHE : ∀ x y t, 0 < t → HasDerivAt (fun s ↦ heatKer μ φ lam x y s)
      (rlap (𝔼 n) (fun z ↦ heatKer μ φ lam z y t) x) t)
    (x y : M) {t : ℝ} (ht : 0 < t) : 0 < heatKer μ φ lam x y t := by
  by_contra hle
  rw [not_lt] at hle
  have hz : heatKer μ φ lam x y t = 0 := le_antisymm hle (hnn x y t ht)
  set s := t / 2 with hs
  have hs0 : 0 < s := by positivity
  have hst : s < t := by rw [hs]; linarith
  set a := heatKer μ φ lam y y s with ha
  have hapos : 0 < a := heatPos_diag_pos h y hs0
  set C : ℝ := (t / s) ^ ((n : ℝ) / 2) * Real.exp ((edist y x).toReal ^ 2 / (4 * (t - s))) with hC
  have hCpos : 0 < C := by positivity
  have key : ∀ ε : ℝ, 0 < ε → a + ε ≤ (heatKer μ φ lam x y t + ε) * C := by
    intro ε hε
    have := li_yau_harnack (n := n) hRic (u := fun t z ↦ heatKer μ φ lam z y t + ε)
      ((hS y).add contMDiffOn_const)
      (fun t z ht ↦ by have := hnn z y t ht; linarith)
      (fun t z ht ↦ by
        have e := rlap_add_const_of_contMDiffAt (n := n) ε (hS2 y t ht).contMDiffAt (z := z)
        have h2 := (hHE z y t ht).add_const ε
        rw [← e] at h2
        exact h2)
      hs0 hst y x
    rw [hC]
    linarith [this]
  simp only [hz] at key
  set ε : ℝ := a / (C + 1) with hε
  have hεpos : 0 < ε := by positivity
  have h1 := key ε hεpos
  have h2 : ε * (C + 1) = a := by rw [hε]; field_simp
  have h3 : ε * C = a - ε := by linarith [h2, show ε * (C + 1) = ε * C + ε by ring]
  linarith [h1, h3, show (0 + ε) * C = ε * C by ring]

/-- **Strict positivity, assembled** (`Ric ≥ 0`): the nonnegativity inputs of part 2 (`hψs`, `hsm`, `hheat`)
and the kernel inputs of part 3 (`hS2`, `hS`, `hHE`; all supplied by K6b) give `H > 0`. -/
theorem heatPos_ker_pos_of_regular (hRic : RicciGE n M 0) (h : HeatKerEigenData μ φ lam)
    (hψs : ∀ ψ : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ ψ → ∃ ψs : ℕ → M → ℝ, ψs 0 = ψ ∧
      (∀ m, Continuous (ψs m)) ∧
      ∀ m i, ∫ x, ψs (m + 1) x * φ i x ∂μ = -lam i * ∫ x, ψs m x * φ i x ∂μ)
    (hsm : ∀ ψ : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ ψ → ∀ t, 0 < t →
      ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 (fun z ↦ ∫ y, heatKer μ φ lam z y t * ψ y ∂μ))
    (hheat : ∀ ψ : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ ψ → ∀ x, ∀ t, 0 < t →
      HasDerivAt (fun s ↦ ∫ y, heatKer μ φ lam x y s * ψ y ∂μ)
        (rlap (𝔼 n) (fun z ↦ ∫ y, heatKer μ φ lam z y t * ψ y ∂μ) x) t)
    (hS2 : ∀ y t, 0 < t → ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 (fun z ↦ heatKer μ φ lam z y t))
    (hS : ∀ y, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞
      (uncurry fun t x ↦ heatKer μ φ lam x y t) (Set.Ioi 0 ×ˢ Set.univ))
    (hHE : ∀ x y t, 0 < t → HasDerivAt (fun s ↦ heatKer μ φ lam x y s)
      (rlap (𝔼 n) (fun z ↦ heatKer μ φ lam z y t) x) t)
    (x y : M) {t : ℝ} (ht : 0 < t) : 0 < heatKer μ φ lam x y t :=
  heatPos_ker_pos hRic h (fun x y _ ht ↦ heatPos_ker_nonneg h hψs hsm hheat x y ht) hS2 hS hHE x y ht

end RicciGeometry
