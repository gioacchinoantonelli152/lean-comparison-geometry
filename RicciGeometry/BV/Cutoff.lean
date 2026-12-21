module

public import RicciGeometry.BV.CoareaPointwise

/-!
# Products with a bounded Lipschitz cutoff

* `locallyLipschitzOn_mul_of_bounded`: the product of a bounded Lipschitz function and a bounded
  locally Lipschitz function is locally Lipschitz;
* `norm_rgrad_mul_le`: `‖∇(φ v)(x)‖ ≤ |φ x| ‖∇v(x)‖ + |v x| ‖∇φ(x)‖` where `φ` and `v` are
  differentiable at `x` (product rule, `IntermediateCurvature.rgrad_mul`);
* `ae_norm_rgrad_mul_le`: the same almost everywhere on an open set `A` when `φ` is Lipschitz and
  `v` is locally Lipschitz on `A` (Rademacher's theorem).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace RicciGeometry

section Lip

variable {M : Type u} [EMetricSpace M]

/-- The product of a bounded Lipschitz function and a bounded locally Lipschitz function on `A` is
locally Lipschitz on `A`. -/
theorem locallyLipschitzOn_mul_of_bounded {A : Set M} {φ v : M → ℝ} {K : ℝ≥0} {a b : ℝ}
    (hφ : LipschitzWith K φ) (hφb : ∀ x, |φ x| ≤ a) (hv : LocallyLipschitzOn A v)
    (hvb : ∀ x, |v x| ≤ b) : LocallyLipschitzOn A (fun x ↦ φ x * v x) := by
  intro x hx
  obtain ⟨L, t, ht, hL⟩ := hv hx
  refine ⟨Real.toNNReal a * L + Real.toNNReal b * K, t, ht, fun y hy z hz ↦ ?_⟩
  have h1 : edist (φ y * v y) (φ y * v z) ≤ (Real.toNNReal a * L : ℝ≥0) * edist y z := by
    rw [edist_eq_enorm_sub, ← mul_sub, enorm_mul, ENNReal.coe_mul]
    have e1 : ‖φ y‖ₑ ≤ (Real.toNNReal a : ℝ≥0∞) := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (by simpa using hφb y)
    have e2 : ‖v y - v z‖ₑ ≤ L * edist y z := by
      rw [← edist_eq_enorm_sub]; exact hL hy hz
    calc ‖φ y‖ₑ * ‖v y - v z‖ₑ ≤ (Real.toNNReal a : ℝ≥0∞) * (L * edist y z) := mul_le_mul' e1 e2
      _ = _ := by rw [mul_assoc]
  have h2 : edist (φ y * v z) (φ z * v z) ≤ (Real.toNNReal b * K : ℝ≥0) * edist y z := by
    rw [edist_eq_enorm_sub, ← sub_mul, enorm_mul, ENNReal.coe_mul, mul_comm]
    have e1 : ‖v z‖ₑ ≤ (Real.toNNReal b : ℝ≥0∞) := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (by simpa using hvb z)
    have e2 : ‖φ y - φ z‖ₑ ≤ K * edist y z := by
      rw [← edist_eq_enorm_sub]; exact hφ y z
    calc ‖v z‖ₑ * ‖φ y - φ z‖ₑ ≤ (Real.toNNReal b : ℝ≥0∞) * (K * edist y z) := mul_le_mul' e1 e2
      _ = _ := by rw [mul_assoc]
  calc edist (φ y * v y) (φ z * v z)
      ≤ edist (φ y * v y) (φ y * v z) + edist (φ y * v z) (φ z * v z) := edist_triangle _ _ _
    _ ≤ (Real.toNNReal a * L : ℝ≥0) * edist y z + (Real.toNNReal b * K : ℝ≥0) * edist y z :=
        add_le_add h1 h2
    _ = ((Real.toNNReal a * L + Real.toNNReal b * K : ℝ≥0) : ℝ≥0∞) * edist y z := by
        rw [← add_mul, ENNReal.coe_add]

end Lip

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- Pointwise product rule for the norm of the gradient. -/
theorem norm_rgrad_mul_le {φ v : M → ℝ} {x : M}
    (hφ : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) φ x) (hv : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) v x) :
    ‖rgrad (E := 𝔼 n) (fun z ↦ φ z * v z) x‖ ≤
      |φ x| * ‖rgrad (E := 𝔼 n) v x‖ + |v x| * ‖rgrad (E := 𝔼 n) φ x‖ := by
  rw [rgrad_mul hφ hv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {μ : Measure M}

/-- **A.e. product rule with a Lipschitz cutoff** on an open set `A`: for `φ` Lipschitz and `v`
locally Lipschitz on `A`, `‖∇(φ v)‖ ≤ |φ| ‖∇v‖ + |v| ‖∇φ‖` almost everywhere on `A`. -/
theorem ae_norm_rgrad_mul_le (hμ : IsRiemannianVolume n M μ) {A : Set M} (hA : IsOpen A)
    {φ v : M → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) (hv : LocallyLipschitzOn A v) :
    ∀ᵐ x ∂μ.restrict A, ‖rgrad (E := 𝔼 n) (fun z ↦ φ z * v z) x‖ ≤
      |φ x| * ‖rgrad (E := 𝔼 n) v x‖ + |v x| * ‖rgrad (E := 𝔼 n) φ x‖ := by
  filter_upwards [ae_mdifferentiableAt_of_locallyLipschitzOn hμ hA hv,
    ae_mdifferentiableAt_of_locallyLipschitzOn hμ hA (hφ.locallyLipschitz.locallyLipschitzOn (s := A))]
    with x hv' hφ'
  exact norm_rgrad_mul_le hφ' hv'

end RicciGeometry
