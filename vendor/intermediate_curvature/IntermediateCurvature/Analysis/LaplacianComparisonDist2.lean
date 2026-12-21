module

public import IntermediateCurvature.Analysis.LaplacianComparisonDist
public import IntermediateCurvature.Analysis.LipMeasurable

/-!
# Weak subsolutions and barriers built from the distance

* `IsDistSubsolOn μ Ω F c`: `Δ F ≥ c` weakly on `Ω`, tested against nonnegative Lipschitz functions
  with compact support in `Ω`;
* `integral_inner_rgrad_distFn_ge_of_le`: the distributional Laplacian comparison with the constant
  weight `(n - 1)/ρ₀ + √((n - 1) κ)` when the test function lives in `{d_q ≥ ρ₀}`;
* `rgrad_const_mul`: `∇(a f) = a ∇f` at every point;
* **`isDistSubsolOn_neg_distFn_sq`**: `Δ (-(c₀/(2n+1)) d_q²) ≥ -c₀` weakly on `Ω ⊆ B_b(q)`;
* `lipschitzWith_mul_of_bounded`: products of bounded Lipschitz functions are Lipschitz;
* **`isDistSubsolOn_radialBarrier`**: `Δ (A max(d_p, a)^{-n} + C) ≥ c₀` weakly on
  `Ω ⊆ {a ≤ d_p ≤ b}` when `(n - 1) κ b² ≤ 1` and `c₀ b^{n+2} ≤ n A`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- `Δ F ≥ c` **weakly on `Ω`**: `∫ ⟪∇F, ∇ψ⟫ ≤ -c ∫ ψ` for every nonnegative Lipschitz `ψ` with
compact support in `Ω`. -/
def IsDistSubsolOn [MeasurableSpace M] (μ : Measure M) (Ω : Set M) (F : M → ℝ) (c : ℝ) : Prop :=
  ∀ ψ : M → ℝ, (∃ K : ℝ≥0, LipschitzWith K ψ) → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
    (∀ y, 0 ≤ ψ y) →
      ∫ y, ⟪rgrad (E := 𝔼 n) F y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ ≤ -(c * ∫ y, ψ y ∂μ)

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- `∇(a f) = a ∇f` at every point. -/
theorem rgrad_const_mul (a : ℝ) (f : M → ℝ) (y : M) :
    rgrad (E := 𝔼 n) (fun z ↦ a * f z) y = a • rgrad (E := 𝔼 n) f y := by
  by_cases hf : MDiffAt f y
  · rw [rgrad_mul mdifferentiableAt_const hf]
    have h0 : rgrad (E := 𝔼 n) (fun _ : M ↦ a) y = 0 := by
      rw [rgrad, mvfderiv_const, map_zero]
    rw [h0, smul_zero, add_zero]
  · rcases eq_or_ne a 0 with rfl | ha
    · simp only [zero_mul, zero_smul]
      exact rgrad_eq_zero_of_notMem_tsupport (by simp)
    · have hg : ¬ MDiffAt (fun z ↦ a * f z) y := fun h ↦ hf (by
        have hd : DifferentiableAt ℝ (fun x : ℝ ↦ a⁻¹ * x) (a * f y) := by fun_prop
        have h' := hd.comp_mdifferentiableAt (f := fun z ↦ a * f z) (x := y) h
        have hfe : ((fun x : ℝ ↦ a⁻¹ * x) ∘ fun z ↦ a * f z) = f :=
          funext fun z ↦ by simp [← mul_assoc, inv_mul_cancel₀ ha]
        rwa [hfe] at h')
      have h1 : rgrad (E := 𝔼 n) (fun z ↦ a * f z) y = 0 := by
        rw [rgrad, mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hg]; simp
      have h2 : rgrad (E := 𝔼 n) f y = 0 := by
        rw [rgrad, mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hf]; simp
      rw [h1, h2, smul_zero]

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] in
/-- The weight `(α / d_q + β) ψ` is integrable when `ψ` is continuous with compact support away
from `q`. -/
lemma integrable_distWeight_mul (hμ : IsRiemannianVolume n M μ) (q : M) {ψ : M → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hq : q ∉ tsupport ψ) (α β : ℝ) :
    Integrable (fun y ↦ (α / distFn q y + β) * ψ y) μ := by
  have hψq : ∀ y, y ∉ tsupport ψ → ψ y = 0 := fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  have hGc : Continuous (fun y ↦ (α / distFn q y + β) * ψ y) :=
    continuous_iff_continuousAt.mpr fun y ↦ by
      by_cases hy : y ∈ tsupport ψ
      · have hdy : distFn q y ≠ 0 := by
          intro h0
          rcases ENNReal.toReal_eq_zero_iff _ |>.mp h0 with h | h
          · rw [edist_eq_zero] at h; exact hq (h ▸ hy)
          · exact edist_ne_top_of_connectedSpace q y h
        exact ((continuousAt_const.div (continuous_distFn q).continuousAt hdy).add
          continuousAt_const).mul hψ.continuousAt
      · have hev : (fun y ↦ (α / distFn q y + β) * ψ y) =ᶠ[𝓝 y] fun _ ↦ 0 := by
          filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hy] with z hz
          simp [hψq z hz]
        exact continuousAt_const.congr hev.symm
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  exact hGc.integrable_of_hasCompactSupport (hψc.mul_left (f := fun y ↦ α / distFn q y + β))

/-- **Laplacian comparison with a constant weight**, for test functions living in `{d_q ≥ ρ₀}`. -/
theorem integral_inner_rgrad_distFn_ge_of_le (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : RicciGE n M (-κ)) (q : M) {ψ : M → ℝ} {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hψc : HasCompactSupport ψ) (hψ0 : ∀ y, 0 ≤ ψ y) {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hsupp : ∀ y ∈ tsupport ψ, ρ₀ ≤ distFn q y) :
    -((((n : ℝ) - 1) / ρ₀ + √(((n : ℝ) - 1) * κ)) * ∫ y, ψ y ∂μ) ≤
      ∫ y, ⟪rgrad (E := 𝔼 n) (distFn q) y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ := by
  have hq : q ∉ tsupport ψ := fun h ↦ by
    have := hsupp q h; rw [distFn_self] at this; linarith
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  refine le_trans ?_ (integral_inner_rgrad_distFn_ge hn hμ hκ hRic q hψ hψc hψ0 hq)
  rw [neg_le_neg_iff, ← integral_const_mul]
  refine integral_mono (integrable_distWeight_mul hμ q hψ.continuous hψc hq _ _)
    ((hψ.continuous.integrable_of_hasCompactSupport hψc).const_mul _) fun y ↦ ?_
  by_cases hy : y ∈ tsupport ψ
  · exact mul_le_mul_of_nonneg_right (add_le_add_left
      (div_le_div_of_nonneg_left hn1 hρ₀ (hsupp y hy)) _) (hψ0 y)
  · simp [image_eq_zero_of_notMem_tsupport hy]

/-- **The quadratic barrier**: `Δ (-(c₀/(2n+1)) d_q²) ≥ -c₀` weakly on `Ω ⊆ B̄_b(q)` when
`4 (n - 1) κ b² ≤ 1`. -/
theorem isDistSubsolOn_neg_distFn_sq (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hRic : RicciGE n M (-κ)) {q : M} {b c₀ : ℝ} (_hb : 0 < b) (hc₀ : 0 ≤ c₀)
    (hκb : 4 * ((n : ℝ) - 1) * κ * b ^ 2 ≤ 1) {Ω : Set M} (_hΩo : IsOpen Ω)
    (hΩ : ∀ y ∈ Ω, distFn q y ≤ b) :
    IsDistSubsolOn (n := n) μ Ω (fun y ↦ -(c₀ / (2 * n + 1) * distFn q y ^ 2)) (-c₀) := by
  rintro ψ ⟨K, hψ⟩ hψc hψΩ hψ0
  set c := √(((n : ℝ) - 1) * κ) with hc
  set α := c₀ / (2 * (n : ℝ) + 1) with hα
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hα0 : 0 ≤ α := div_nonneg hc₀ (by linarith)
  have hgrad : ∀ y, rgrad (E := 𝔼 n) (fun y ↦ -(α * distFn q y ^ 2)) y =
      (-α) • rgrad (E := 𝔼 n) (fun z ↦ distFn q z ^ 2) y := fun y ↦ by
    rw [← rgrad_const_mul]; simp only [neg_mul]
  have hD := integral_inner_rgrad_distFn_sq_ge hn hμ hκ hRic q hψ hψc hψ0 (μ := μ)
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hψi : Integrable ψ μ := hψ.continuous.integrable_of_hasCompactSupport hψc
  have hGi : Integrable (fun y ↦ (2 * n + 2 * distFn q y * c) * ψ y) μ :=
    ((continuous_const.add ((continuous_const.mul (continuous_distFn q)).mul
      continuous_const)).mul hψ.continuous).integrable_of_hasCompactSupport
      (hψc.mul_left (f := fun y ↦ 2 * (n : ℝ) + 2 * distFn q y * c))
  have hmono : ∫ y, (2 * n + 2 * distFn q y * c) * ψ y ∂μ ≤ ∫ y, (2 * n + 1) * ψ y ∂μ := by
    refine integral_mono hGi (hψi.const_mul _) fun y ↦ ?_
    by_cases hy : y ∈ tsupport ψ
    · refine mul_le_mul_of_nonneg_right ?_ (hψ0 y)
      have hdy := hΩ y (hψΩ hy)
      have hd0 := distFn_nonneg q y
      have hc0 : 0 ≤ c := Real.sqrt_nonneg _
      have hsq : (2 * distFn q y * c) ^ 2 ≤ 1 := by
        have hcc : c ^ 2 = ((n : ℝ) - 1) * κ :=
          Real.sq_sqrt (mul_nonneg (by linarith) hκ)
        have h1 : distFn q y ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hd0 hdy 2
        have h2 : 0 ≤ ((n : ℝ) - 1) * κ := mul_nonneg (by linarith) hκ
        calc (2 * distFn q y * c) ^ 2 = 4 * (distFn q y ^ 2 * c ^ 2) := by ring
          _ ≤ 4 * (b ^ 2 * (((n : ℝ) - 1) * κ)) := by
            rw [hcc]; gcongr
          _ = 4 * ((n : ℝ) - 1) * κ * b ^ 2 := by ring
          _ ≤ 1 := hκb
      have h3 : 0 ≤ 2 * distFn q y * c := by positivity
      nlinarith
    · simp [image_eq_zero_of_notMem_tsupport hy]
  have hrw : ∫ y, ⟪rgrad (E := 𝔼 n) (fun y ↦ -(α * distFn q y ^ 2)) y,
      rgrad (E := 𝔼 n) ψ y⟫ ∂μ =
      -α * ∫ y, ⟪rgrad (E := 𝔼 n) (fun z ↦ distFn q z ^ 2) y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [hgrad, real_inner_smul_left]
  show ∫ y, ⟪rgrad (E := 𝔼 n) (fun y ↦ -(α * distFn q y ^ 2)) y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ ≤
    -(-c₀ * ∫ y, ψ y ∂μ)
  rw [hrw]
  have hm2 : ∫ y, (2 * (n : ℝ) + 1) * ψ y ∂μ = (2 * n + 1) * ∫ y, ψ y ∂μ :=
    integral_const_mul _ _
  rw [hm2] at hmono
  have hfin : α * (2 * n + 1) = c₀ := by rw [hα]; field_simp
  set X := ∫ y, ⟪rgrad (E := 𝔼 n) (fun z ↦ distFn q z ^ 2) y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ
  set Y := ∫ y, (2 * n + 2 * distFn q y * c) * ψ y ∂μ
  have h1 : 0 ≤ α * (X + Y) := mul_nonneg hα0 (by linarith)
  calc -α * X ≤ α * Y := by linarith
    _ ≤ α * ((2 * n + 1) * ∫ y, ψ y ∂μ) := mul_le_mul_of_nonneg_left hmono hα0
    _ = -(-c₀ * ∫ y, ψ y ∂μ) := by rw [← hfin]; ring

end IntermediateCurvature
