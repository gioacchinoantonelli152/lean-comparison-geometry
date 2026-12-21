module

public import RicciGeometry.Analysis.MoserAbstractTheta
public import RicciGeometry.Analysis.MoserThetaGlobal

/-!
# Moser iteration, abstract global step (Theorem 15.14, intermediate version, ess-sup form)

Abstract counterpart of the reduction from the normalized to the general case in
`le_moser_theta`, with no geometry:

* `essSup_restrict_iUnion`: the essential supremum over a countable union is the supremum of the
  essential suprema.
* `le_moser_theta_abstract_global`: let `ι` be countable, `S i s` increasing in `s` (balls
  `B_s(y_i)`), `r > 0` (`r = R / 2^N`), `G` (the ball `B_R(p)`), and `E ⊆ ⋃_i S i (r/2)` (the
  ball `B_{R/2}(p)`, covered by balls centred at a countable dense set).  If every `S i r ⊆ G`,
  `μ G ≤ D^{N+1} μ (S i r)` with `D = moserDoublingBound n A`, `N = moserScaleExp A B` (the
  doubling estimate), and each `S i` satisfies the Step 3/4 inequality with `V = μ (S i r)`, then
  `ess sup_E f ≤ moserThetaGlobalConst n θ A B · ((μ G)⁻¹ ∫⁻_G f^θ)^{1/θ}`,
  the constant of `le_moser_theta` unchanged.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace RicciGeometry

/-- The essential supremum over a countable union is the supremum of the essential suprema. -/
theorem essSup_restrict_iUnion {X ι : Type*} [MeasurableSpace X] [Countable ι] {μ : Measure X}
    (f : X → ℝ≥0∞) (s : ι → Set X) :
    essSup f (μ.restrict (⋃ i, s i)) = ⨆ i, essSup f (μ.restrict (s i)) := by
  refine le_antisymm ?_ (iSup_le fun i ↦
    essSup_mono_measure' (Measure.restrict_mono (subset_iUnion s i) le_rfl))
  refine essSup_le_of_ae_le _ ?_
  show ∀ᵐ x ∂μ.restrict (⋃ i, s i), f x ≤ ⨆ i, essSup f (μ.restrict (s i))
  rw [ae_restrict_iUnion_iff]
  intro i
  filter_upwards [ENNReal.ae_le_essSup f] with x hx
  exact hx.trans (le_iSup (fun i ↦ essSup f (μ.restrict (s i))) i)

/-- **Theorem 15.14 (intermediate version), abstract global step**: see the module docstring. -/
theorem le_moser_theta_abstract_global {X : Type*} [MeasurableSpace X] (n : ℕ) {μ : Measure X}
    {ι : Type*} [Countable ι] {S : ι → ℝ → Set X} (hS : ∀ i s t, s ≤ t → S i s ⊆ S i t)
    {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) {r : ℝ} (hr : 0 < r) {G E : Set X} {A B : ℝ}
    (hcover : E ⊆ ⋃ i, S i (r / 2)) (hsub : ∀ i, S i r ⊆ G) (hGT : μ G ≠ ⊤)
    (hV0 : ∀ i, μ (S i r) ≠ 0)
    (hdbl : ∀ i, μ G ≤
      ENNReal.ofReal (moserDoublingBound n A) ^ (moserScaleExp A B + 1) * μ (S i r))
    (hstep : ∀ i, ∀ ρ σ β : ℝ, r / 2 ≤ ρ → ρ < σ → σ < r → 2 ≤ β →
      ((μ (S i r))⁻¹ * ∫⁻ x in S i ρ, f x ^ (sobExp n * β) ∂μ) ^ (1 / sobExp n) ≤
        ENNReal.ofReal (moserA n * β * (r / (σ - ρ)) ^ 2) *
          ((μ (S i r))⁻¹ * ∫⁻ x in S i σ, f x ^ β ∂μ))
    {θ : ℝ} (hθ : 0 < θ) (hL2 : θ < 2 → ∫⁻ x in G, f x ^ (2 : ℝ) ∂μ ≠ ⊤) :
    essSup f (μ.restrict E) ≤ ENNReal.ofReal (moserThetaGlobalConst n θ A B) *
      ((μ G)⁻¹ * ∫⁻ x in G, f x ^ θ ∂μ) ^ (1 / θ) := by
  set N := moserScaleExp A B with hN
  set D := moserDoublingBound n A with hD
  have hD0 : 0 < D := by
    have := Real.cosh_pos √(4 * A)
    rw [hD]; unfold moserDoublingBound; positivity
  set Dp : ℝ≥0∞ := ENNReal.ofReal D ^ (N + 1) with hDp
  have hDp0 : Dp ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 hD0).ne'
  have hDpT : Dp ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hC0 := moserThetaConst_pos n hθ
  have hDe : Dp ^ (1 / θ) = ENNReal.ofReal ((D ^ (N + 1)) ^ (1 / θ)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hD0.le _) (by positivity),
      ENNReal.ofReal_pow hD0.le]
  refine le_trans (essSup_mono_measure' (Measure.restrict_mono hcover le_rfl)) ?_
  rw [essSup_restrict_iUnion]
  refine iSup_le fun i ↦ ?_
  have hViT : μ (S i r) ≠ ⊤ := ne_top_of_le_ne_top hGT (measure_mono (hsub i))
  have hloc := le_moser_theta_abstract_local n (hS i) hf hr (hV0 i) hViT (hstep i) hθ
    (fun h ↦ ne_top_of_le_ne_top (hL2 h) (lintegral_mono_set (hsub i)))
  refine hloc.trans ?_
  have hVi : (μ (S i r))⁻¹ ≤ Dp * (μ G)⁻¹ := by
    have h1 : (Dp * μ (S i r))⁻¹ ≤ (μ G)⁻¹ := ENNReal.inv_le_inv.2 (hdbl i)
    rw [ENNReal.mul_inv (Or.inl hDp0) (Or.inl hDpT)] at h1
    calc (μ (S i r))⁻¹ = Dp * (Dp⁻¹ * (μ (S i r))⁻¹) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hDp0 hDpT, one_mul]
      _ ≤ Dp * (μ G)⁻¹ := mul_le_mul' le_rfl h1
  have hI : ∫⁻ x in S i r, f x ^ θ ∂μ ≤ ∫⁻ x in G, f x ^ θ ∂μ := lintegral_mono_set (hsub i)
  have h2 : (μ (S i r))⁻¹ * ∫⁻ x in S i r, f x ^ θ ∂μ ≤
      Dp * ((μ G)⁻¹ * ∫⁻ x in G, f x ^ θ ∂μ) := by
    calc _ ≤ (Dp * (μ G)⁻¹) * ∫⁻ x in G, f x ^ θ ∂μ := mul_le_mul' hVi hI
      _ = _ := by ring
  have h3 := ENNReal.rpow_le_rpow h2 (by positivity : (0 : ℝ) ≤ 1 / θ)
  rw [ENNReal.mul_rpow_of_nonneg Dp _ (by positivity), hDe] at h3
  calc _ ≤ ENNReal.ofReal (moserThetaConst n θ) * (ENNReal.ofReal ((D ^ (N + 1)) ^ (1 / θ)) *
        ((μ G)⁻¹ * ∫⁻ x in G, f x ^ θ ∂μ) ^ (1 / θ)) := mul_le_mul' le_rfl h3
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hC0.le]
      simp only [moserThetaGlobalConst, hD, hN]

end RicciGeometry
