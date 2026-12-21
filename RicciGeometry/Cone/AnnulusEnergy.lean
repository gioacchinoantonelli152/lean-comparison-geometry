module

public import RicciGeometry.Cone.AnnulusDirichlet
public import IntermediateCurvature.PDE.H10Calculus2

/-!
# The energy estimate on the annulus (proof of Proposition 18.8, (I), (II), (β), (c))

Lecture notes, proof of Proposition 18.8, pp. 123–124: from (I) `Δ(h − d_p²) ≥ −C(n)δ` and (II)
(the total mass of `Δ(h − d_p²)` is `≤ Ψ` by the volume cone), "integration by parts and (α)–(β)
give `∫ |∇(h − d_p²)|² ≤ Ψ`".

Formal route (no measure-valued Laplacian, no boundary regularity):
* `T(ψ) = −2n ∫ψ − ∫ ⟪∇d_p², ∇ψ⟫` on Lipschitz test functions `ψ` with compact support in the
  open annulus `Ω`; by Green, `T(ψ) = ∫ ⟪∇h − ∇d_p², ∇ψ⟫` (`Δh = 2n`);
* (I): `T(ψ) ≤ c₁ ∫ψ` for `ψ ≥ 0`, `c₁ = 2b√((n − 1)κ)` (weak Laplacian comparison for `d_p²`);
* (II): a radial test function `R` with `0 ≤ R ≤ 1`, `R = 1` on a given compact `K ⊆ Ω`, and
  `−T(R) ≤ Q` (supplied by the volume cone, `RicciGeometry.abs_integral_radial_le`);
* for `w = h − g ∈ H¹₀(Ω)` with `|w| ≤ C₀`, approximants `φ_k → w` are split as
  `φ = φ⁺ − min(φ⁻, C) − (−φ − C)⁺` (`C = C₀ + 1`); the three pieces are controlled by (I),
  by (I)+(II), and by the vanishing of `∫ |∇(−φ_k − C)⁺|²` in the limit.

Main result: `annulus_energy_le`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter Function
open scoped ENNReal NNReal Manifold ContDiff Real Topology RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- Lipschitz test functions with compact support in `Ω`. -/
def IsLipTestOn {X : Type*} [EMetricSpace X] (Ω : Set X) (ψ : X → ℝ) : Prop :=
  (∃ K : ℝ≥0, LipschitzWith K ψ) ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ω

section LipTest

variable {X : Type*} [EMetricSpace X] {Ω : Set X} {ψ ψ' : X → ℝ}

theorem IsLipTestOn.sub (h : IsLipTestOn Ω ψ) (h' : IsLipTestOn Ω ψ') :
    IsLipTestOn Ω (fun y ↦ ψ y - ψ' y) := by
  obtain ⟨⟨K, hK⟩, hc, hs⟩ := h
  obtain ⟨⟨K', hK'⟩, hc', hs'⟩ := h'
  refine ⟨⟨_, hK.sub hK'⟩, hc.sub hc', (tsupport_sub _ _).trans (union_subset hs hs')⟩

theorem IsLipTestOn.const_mul (h : IsLipTestOn Ω ψ) (c : ℝ) :
    IsLipTestOn Ω (fun y ↦ c * ψ y) := by
  obtain ⟨⟨K, hK⟩, hc, hs⟩ := h
  refine ⟨⟨_, (lipschitzWith_smul c).comp hK⟩, hc.mul_left,
    (tsupport_mul_subset_right).trans hs⟩

/-- `max(f, 0)` of a Lipschitz test function. -/
theorem IsLipTestOn.posPart (h : IsLipTestOn Ω ψ) : IsLipTestOn Ω (fun y ↦ max (ψ y) 0) := by
  obtain ⟨⟨K, hK⟩, hc, hs⟩ := h
  have hsub : tsupport (fun y ↦ max (ψ y) 0) ⊆ tsupport ψ :=
    closure_mono fun y hy ↦ by
      by_contra h0
      exact hy (by simp only [show ψ y = 0 from not_not.1 h0, max_self])
  exact ⟨⟨K, hK.max_const 0⟩, hc.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hs⟩

/-- A Lipschitz function vanishing wherever a test function vanishes is a test function. -/
theorem IsLipTestOn.of_vanish (h : IsLipTestOn Ω ψ) {F : X → ℝ} (hF : ∃ K : ℝ≥0, LipschitzWith K F)
    (hv : ∀ y, ψ y = 0 → F y = 0) : IsLipTestOn Ω F := by
  obtain ⟨-, hc, hs⟩ := h
  have hsub : tsupport F ⊆ tsupport ψ :=
    closure_mono fun y hy ↦ by
      by_contra h0
      exact hy (hv y (not_not.1 h0))
  exact ⟨hF, hc.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hs⟩

theorem IsLipTestOn.continuous (h : IsLipTestOn Ω ψ) : Continuous ψ := by
  obtain ⟨⟨K, hK⟩, -, -⟩ := h
  exact hK.continuous

end LipTest

section Pairing

omit [CompleteSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Smooth test functions are Lipschitz test functions. -/
theorem isLipTestOn_of_isTestFnOn {Ω : Set M} {φ : M → ℝ} (hφ : PDE.IsTestFnOn (𝔼 n) Ω φ) :
    IsLipTestOn Ω φ :=
  ⟨exists_lipschitzWith_of_contMDiff hφ.1 hφ.2.1, hφ.2.1, hφ.2.2⟩

/-- `⟪∇d_p², ∇ψ⟫` is integrable for a Lipschitz test function `ψ` supported in `{d_p < c}`. -/
theorem integrable_inner_rgrad_distFn_sq (hμ : IsRiemannianVolume n M μ) (p : M) {c : ℝ}
    (hc : 0 ≤ c) {Ω : Set M} (hΩ : ∀ y ∈ Ω, distFn p y < c) {ψ : M → ℝ}
    (hψ : IsLipTestOn Ω ψ) :
    Integrable (fun y ↦ ⟪rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y,
      rgrad (E := 𝔼 n) ψ y⟫) μ := by
  obtain ⟨⟨K, hK⟩, hψc, hψΩ⟩ := hψ
  obtain ⟨K', hK'⟩ := lipschitzWith_clampSq p hc
  refine (integrable_inner_rgrad_of_lipschitzWith hμ hK' hK hψc).congr
    (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ tsupport ψ
  · simp only [rgrad_clampSq_eq (n := n) p (hΩ y (hψΩ hy))]
  · simp only [rgrad_eq_zero_of_notMem_tsupport hy, inner_zero_right]

/-- Green's identity for `Δh = c` on `Ω` against Lipschitz test functions. -/
theorem integral_inner_rgrad_poisson (hμ : IsRiemannianVolume n M μ) {Ω : Set M}
    (hΩ : IsOpen Ω) {h : M → ℝ} (hh : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h Ω) {c : ℝ}
    (hΔ : ∀ y ∈ Ω, rlap (𝔼 n) h y = c) {ψ : M → ℝ} (hψ : IsLipTestOn Ω ψ) :
    ∫ y, ⟪rgrad (E := 𝔼 n) h y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ = -(c * ∫ y, ψ y ∂μ) := by
  obtain ⟨⟨K, hK⟩, hψc, hψΩ⟩ := hψ
  have hG := integral_inner_rgrad_eq_neg_integral_mul_rlap_of_lipschitz hμ hK hψc hΩ hψΩ hh
  have h1 : ∫ y, ⟪rgrad (E := 𝔼 n) h y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ =
      ∫ y, ⟪rgrad (E := 𝔼 n) ψ y, rgrad (E := 𝔼 n) h y⟫ ∂μ := by
    congr 1; funext y; exact real_inner_comm _ _
  rw [h1, hG, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ tsupport ψ
  · simp only [hΔ y (hψΩ hy)]; ring
  · simp [image_eq_zero_of_notMem_tsupport hy]

variable (n) in
/-- The functional `T(ψ) = −2n ∫ψ − ∫ ⟪∇d_p², ∇ψ⟫` (formally `∫ ψ Δ(h − d_p²)` when
`Δh = 2n`). -/
def annulusT (μ : Measure M) (p : M) (ψ : M → ℝ) : ℝ :=
  -(2 * n * ∫ y, ψ y ∂μ) -
    ∫ y, ⟪rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ

/-- **(I)**: `T(ψ) ≤ c₁ ∫ψ` for nonnegative test functions on `Ω ⊆ B_b(p)`,
`c₁ = 2b √((n − 1)κ)` (weak Laplacian comparison for `d_p²`). -/
theorem annulusT_le (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : RicciGE n M (-κ)) (p : M) {b : ℝ} {Ω : Set M} (hΩ : ∀ y ∈ Ω, distFn p y < b)
    {ψ : M → ℝ} (hψ : IsLipTestOn Ω ψ) (hψ0 : ∀ y, 0 ≤ ψ y) :
    annulusT n μ p ψ ≤ 2 * b * √(((n : ℝ) - 1) * κ) * ∫ y, ψ y ∂μ := by
  obtain ⟨⟨K, hK⟩, hψc, hψΩ⟩ := hψ
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set c := √(((n : ℝ) - 1) * κ) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hD := integral_inner_rgrad_distFn_sq_ge hn hμ hκ hRic p hK hψc hψ0 (μ := μ)
  have hψi : Integrable ψ μ := hK.continuous.integrable_of_hasCompactSupport hψc
  have hGi : Integrable (fun y ↦ (2 * n + 2 * distFn p y * c) * ψ y) μ :=
    ((continuous_const.add ((continuous_const.mul (continuous_distFn p)).mul
      continuous_const)).mul hK.continuous).integrable_of_hasCompactSupport
      (hψc.mul_left (f := fun y ↦ 2 * (n : ℝ) + 2 * distFn p y * c))
  have hmono : ∫ y, (2 * n + 2 * distFn p y * c) * ψ y ∂μ ≤
      ∫ y, (2 * n + 2 * b * c) * ψ y ∂μ := by
    refine integral_mono hGi (hψi.const_mul _) fun y ↦ ?_
    by_cases hy : y ∈ tsupport ψ
    · have := hΩ y (hψΩ hy)
      exact mul_le_mul_of_nonneg_right (by nlinarith) (hψ0 y)
    · simp [image_eq_zero_of_notMem_tsupport hy]
  rw [integral_const_mul] at hmono
  unfold annulusT
  nlinarith

/-- Linearity of `T`: differences. -/
theorem annulusT_sub (hμ : IsRiemannianVolume n M μ) (p : M) {c : ℝ} (hc : 0 ≤ c) {Ω : Set M}
    (hΩ : ∀ y ∈ Ω, distFn p y < c) {ψ ψ' : M → ℝ} (hψ : IsLipTestOn Ω ψ)
    (hψ' : IsLipTestOn Ω ψ') :
    annulusT n μ p (fun y ↦ ψ y - ψ' y) = annulusT n μ p ψ - annulusT n μ p ψ' := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have h1 := integrable_inner_rgrad_distFn_sq hμ p hc hΩ hψ (μ := μ)
  have h2 := integrable_inner_rgrad_distFn_sq hμ p hc hΩ hψ' (μ := μ)
  obtain ⟨⟨K, hK⟩, hc1, -⟩ := hψ
  obtain ⟨⟨K', hK'⟩, hc2, -⟩ := hψ'
  have e1 : ∫ y, (ψ y - ψ' y) ∂μ = ∫ y, ψ y ∂μ - ∫ y, ψ' y ∂μ :=
    integral_sub (hK.continuous.integrable_of_hasCompactSupport hc1)
      (hK'.continuous.integrable_of_hasCompactSupport hc2)
  have e2 : ∫ y, ⟪rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y,
      rgrad (E := 𝔼 n) (fun y ↦ ψ y - ψ' y) y⟫ ∂μ =
      ∫ y, ⟪rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ -
        ∫ y, ⟪rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y, rgrad (E := 𝔼 n) ψ' y⟫ ∂μ := by
    rw [← integral_sub h1 h2]
    refine integral_congr_ae ?_
    filter_upwards [ae_mdifferentiableAt_of_lipschitzWith hμ hK,
      ae_mdifferentiableAt_of_lipschitzWith hμ hK'] with y hy hy'
    have := PDE.rgrad_sub (E := 𝔼 n) hy hy'
    simp only [Pi.sub_def] at this
    rw [this, inner_sub_right]
  unfold annulusT
  rw [e1, e2]
  ring

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] [BorelSpace M] in
/-- Linearity of `T`: constant multiples. -/
theorem annulusT_const_mul (p : M) (a : ℝ) (ψ : M → ℝ) :
    annulusT n μ p (fun y ↦ a * ψ y) = a * annulusT n μ p ψ := by
  unfold annulusT
  simp only [rgrad_const_mul, inner_smul_right, integral_const_mul]
  ring

/-- **`T` in Green form**: `T(ψ) = ∫ ⟪∇h − ∇d_p², ∇ψ⟫` when `Δh = 2n` on `Ω ⊆ B_c(p)`. -/
theorem annulusT_eq (hμ : IsRiemannianVolume n M μ) (p : M) {c : ℝ} (hc : 0 ≤ c) {Ω : Set M}
    (hΩo : IsOpen Ω) (hΩ : ∀ y ∈ Ω, distFn p y < c) {h : M → ℝ}
    (hh : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h Ω) (hΔ : ∀ y ∈ Ω, rlap (𝔼 n) h y = 2 * n)
    {ψ : M → ℝ} (hψ : IsLipTestOn Ω ψ) :
    annulusT n μ p ψ = ∫ y, ⟪rgrad (E := 𝔼 n) h y -
      rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ := by
  have h1 := integrable_inner_rgrad_distFn_sq hμ p hc hΩ hψ (μ := μ)
  have hG := integral_inner_rgrad_poisson hμ hΩo hh hΔ hψ (μ := μ)
  obtain ⟨⟨K, hK⟩, hψc, hψΩ⟩ := hψ
  have h2 := integrable_inner_rgrad_of_contMDiffOn hμ hΩo hh hK hψc hψΩ
  simp only [inner_sub_left]
  rw [integral_sub h2 h1, hG]
  rfl

end Pairing

section Energy

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [BorelSpace M] in
/-- Integrability of a pairing from square integrability of the two vector fields. -/
theorem integrableOn_inner_of_sq {S : Set M} {A B : (y : M) → TangentSpace 𝓘(ℝ, 𝔼 n) y}
    (hm : AEStronglyMeasurable (fun y ↦ ⟪A y, B y⟫) (μ.restrict S))
    (hA : IntegrableOn (fun y ↦ ‖A y‖ ^ 2) S μ) (hB : IntegrableOn (fun y ↦ ‖B y‖ ^ 2) S μ) :
    IntegrableOn (fun y ↦ ⟪A y, B y⟫) S μ := by
  refine (hA.add hB).mono' hm (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  have h1 := abs_real_inner_le_norm (A y) (B y)
  have h2 := sq_nonneg (‖A y‖ - ‖B y‖)
  simp only [Pi.add_apply]
  nlinarith [norm_nonneg (A y), norm_nonneg (B y)]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
/-- Young's inequality for the pairing, `|⟪A, B⟫| ≤ s‖A‖² + ‖B‖²/(4s)`. -/
theorem abs_inner_le_young {y : M} (A B : TangentSpace 𝓘(ℝ, 𝔼 n) y) {s : ℝ} (hs : 0 < s) :
    |⟪A, B⟫| ≤ s * ‖A‖ ^ 2 + ‖B‖ ^ 2 / (4 * s) := by
  have h1 := abs_real_inner_le_norm A B
  have h2 : ‖A‖ * ‖B‖ ≤ s * ‖A‖ ^ 2 + ‖B‖ ^ 2 / (4 * s) := by
    rw [div_eq_mul_inv]
    have h3 : 0 ≤ (2 * s * ‖A‖ - ‖B‖) ^ 2 / (4 * s) := by positivity
    have h4 : (2 * s * ‖A‖ - ‖B‖) ^ 2 / (4 * s) =
        s * ‖A‖ ^ 2 + ‖B‖ ^ 2 * (4 * s)⁻¹ - ‖A‖ * ‖B‖ := by
      field_simp
      ring
    linarith
  linarith

/-- The per-approximant step of the energy estimate. -/
theorem annulus_energy_step (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : RicciGE n M (-κ)) (p : M) {a b : ℝ} (ha : 0 < a) (hab : a < b) {g h : M → ℝ}
    (hg : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ g)
    (hh : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h (openAnnulus p a b))
    (hΔ : ∀ y ∈ openAnnulus p a b, rlap (𝔼 n) h y = 2 * n)
    (hV2 : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) h y -
      rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y‖ ^ 2) (openAnnulus p a b) μ)
    (hw2 : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) (h - g) y‖ ^ 2) (openAnnulus p a b) μ)
    {η : ℝ}
    (hgi : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) g y -
      rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y‖ ^ 2) (openAnnulus p a b) μ)
    (hgη : ∫ y in openAnnulus p a b, ‖rgrad (E := 𝔼 n) g y -
      rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y‖ ^ 2 ∂μ ≤ η)
    {φ : M → ℝ} (hφT : PDE.IsTestFnOn (𝔼 n) (openAnnulus p a b) φ)
    (hφw : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) φ y - rgrad (E := 𝔼 n) (h - g) y‖ ^ 2)
      (openAnnulus p a b) μ)
    {C Q : ℝ} (hC : 0 ≤ C) {R : M → ℝ} (hR : IsLipTestOn (openAnnulus p a b) R)
    (hR01 : ∀ y, 0 ≤ R y ∧ R y ≤ 1) (hR1 : ∀ y ∈ tsupport φ, R y = 1)
    (hRQ : -annulusT n μ p R ≤ Q) :
    (∫ y in openAnnulus p a b, ‖rgrad (E := 𝔼 n) h y -
        rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y‖ ^ 2 ∂μ) / 2 ≤
      2 * b * √(((n : ℝ) - 1) * κ) * ∫ y in openAnnulus p a b, |φ y| ∂μ +
        C * (2 * b * √(((n : ℝ) - 1) * κ) * μ.real (openAnnulus p a b) + Q) +
        2 * ∫ y in openAnnulus p a b,
          ‖rgrad (E := 𝔼 n) φ y - rgrad (E := 𝔼 n) (h - g) y‖ ^ 2 ∂μ +
        2 * ∫ y in openAnnulus p a b,
          ‖rgrad (E := 𝔼 n) (fun z ↦ max (-φ z - C) 0) y‖ ^ 2 ∂μ + η := by
  set Ω := openAnnulus p a b with hΩdef
  set D2 : M → ℝ := fun z ↦ distFn p z ^ 2 with hD2
  set c₁ := 2 * b * √(((n : ℝ) - 1) * κ) with hc₁
  set w : M → ℝ := h - g with hwdef
  set V : (y : M) → TangentSpace 𝓘(ℝ, 𝔼 n) y :=
    fun y ↦ rgrad (E := 𝔼 n) h y - rgrad (E := 𝔼 n) D2 y with hVdef
  set G : (y : M) → TangentSpace 𝓘(ℝ, 𝔼 n) y :=
    fun y ↦ rgrad (E := 𝔼 n) g y - rgrad (E := 𝔼 n) D2 y with hGdef
  set X := ∫ y in Ω, ‖V y‖ ^ 2 ∂μ with hXdef
  have hb : 0 ≤ b := ha.le.trans hab.le
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hΩo : IsOpen Ω := isOpen_openAnnulus p a b
  have hΩm : MeasurableSet Ω := hΩo.measurableSet
  have hΩc : IsCompact (closure Ω) := isCompact_closure_openAnnulus n p a hb
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hμΩ : μ Ω < ⊤ := (measure_mono subset_closure).trans_lt hΩc.measure_lt_top
  have hΩb : ∀ y ∈ Ω, distFn p y < b := fun y hy ↦ hy.2
  have hφL : IsLipTestOn Ω φ := isLipTestOn_of_isTestFnOn hφT
  have hφsub : ∀ y, y ∉ Ω → φ y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun h' ↦ hy (hφT.2.2 h')
  -- `V = ∇w + G` on `Ω`
  have hwgrad : ∀ y ∈ Ω, rgrad (E := 𝔼 n) w y = rgrad (E := 𝔼 n) h y - rgrad (E := 𝔼 n) g y :=
    fun y hy ↦ PDE.rgrad_sub ((hh.contMDiffAt (hΩo.mem_nhds hy)).mdifferentiableAt (by simp))
      ((hg y).mdifferentiableAt (by simp))
  have hVeq : ∀ y ∈ Ω, V y = rgrad (E := 𝔼 n) w y + G y := fun y hy ↦ by
    simp only [hVdef, hGdef, hwgrad y hy]; abel
  -- measurability of the pairings
  have hmV : ∀ (f : M → ℝ), AEStronglyMeasurable (fun y ↦ ⟪V y, rgrad (E := 𝔼 n) f y⟫)
      (μ.restrict Ω) := fun f ↦ by
    simp only [hVdef, inner_sub_left]
    exact ((aemeasurable_inner_rgrad (n := n) h f).sub
      (aemeasurable_inner_rgrad (n := n) D2 f)).aestronglyMeasurable
  have hmVG : AEStronglyMeasurable (fun y ↦ ⟪V y, G y⟫) (μ.restrict Ω) := by
    refine ((((aemeasurable_inner_rgrad (n := n) h g).sub
      (aemeasurable_inner_rgrad (n := n) h D2)).sub
      ((aemeasurable_inner_rgrad (n := n) D2 g).sub
      (aemeasurable_inner_rgrad (n := n) D2 D2)))).aestronglyMeasurable.congr
      (Eventually.of_forall fun y ↦ ?_)
    simp only [Pi.sub_apply, hVdef, hGdef, inner_sub_left, inner_sub_right]
    ring
  -- the pieces of `φ`
  set Φ₁ : M → ℝ := fun y ↦ max (φ y) 0 with hΦ₁
  set Φ₂ : M → ℝ := fun y ↦ min (max (-φ y) 0) C with hΦ₂
  set Φ₃ : M → ℝ := fun y ↦ max (-φ y - C) 0 with hΦ₃
  obtain ⟨⟨Kφ, hKφ⟩, -, -⟩ := (id hφL : IsLipTestOn Ω φ)
  have hΦ₁L : IsLipTestOn Ω Φ₁ := hφL.posPart
  have hΦ₂L : IsLipTestOn Ω Φ₂ := hφL.of_vanish ⟨_, (hKφ.neg.max_const 0).min_const C⟩
    fun y hy ↦ by simp [hΦ₂, hy, hC]
  have hΦ₃L : IsLipTestOn Ω Φ₃ := hφL.of_vanish
    ⟨_, ((hKφ.neg.sub (LipschitzWith.const C)).max_const 0)⟩ fun y hy ↦ by
      simp only [hΦ₃, hy, neg_zero, zero_sub]; exact max_eq_right (by linarith)
  have hdec : φ = fun y ↦ (Φ₁ y - Φ₂ y) - Φ₃ y := funext fun y ↦ by
    simp only [hΦ₁, hΦ₂, hΦ₃]
    rcases le_total 0 (φ y) with h1 | h1
    · rw [max_eq_left h1, max_eq_right (by linarith : -φ y ≤ 0), min_eq_left hC,
        max_eq_right (by linarith : -φ y - C ≤ 0)]; ring
    · rcases le_total (-φ y) C with h2 | h2
      · rw [max_eq_right h1, max_eq_left (by linarith : 0 ≤ -φ y), min_eq_left h2,
          max_eq_right (by linarith : -φ y - C ≤ 0)]; ring
      · rw [max_eq_right h1, max_eq_left (by linarith : 0 ≤ -φ y), min_eq_right h2,
          max_eq_left (by linarith : 0 ≤ -φ y - C)]; ring
  have hTdec : annulusT n μ p φ =
      annulusT n μ p Φ₁ - annulusT n μ p Φ₂ - annulusT n μ p Φ₃ := by
    conv_lhs => rw [hdec]
    rw [annulusT_sub hμ p hb hΩb (hΦ₁L.sub hΦ₂L) hΦ₃L, annulusT_sub hμ p hb hΩb hΦ₁L hΦ₂L]
  -- integrability helpers
  have hint : ∀ {ψ : M → ℝ}, IsLipTestOn Ω ψ → Integrable ψ μ := fun {ψ} hψ ↦
    hψ.continuous.integrable_of_hasCompactSupport hψ.2.1
  have hzero : ∀ {ψ : M → ℝ}, IsLipTestOn Ω ψ → ∀ y, y ∉ Ω → ψ y = 0 := fun {ψ} hψ y hy ↦
    image_eq_zero_of_notMem_tsupport fun h' ↦ hy (hψ.2.2 h')
  have hgrad2 : ∀ {ψ : M → ℝ}, IsLipTestOn Ω ψ →
      IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) ψ y‖ ^ 2) Ω μ := fun {ψ} hψ ↦ by
    obtain ⟨⟨K, hK⟩, hψc, -⟩ := hψ
    exact (integrable_norm_rgrad_sq_of_lipschitzWith hμ hK hψc).integrableOn
  have hTΩ : ∀ {ψ : M → ℝ}, IsLipTestOn Ω ψ →
      annulusT n μ p ψ = ∫ y in Ω, ⟪V y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ := fun {ψ} hψ ↦ by
    rw [annulusT_eq hμ p hb hΩo hΩb hh hΔ hψ]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
    rw [rgrad_eq_zero_of_notMem_tsupport (fun h' ↦ hy (hψ.2.2 h')), inner_zero_right]
  -- (f) the positive part
  have hf : annulusT n μ p Φ₁ ≤ c₁ * ∫ y in Ω, |φ y| ∂μ := by
    refine (annulusT_le hn hμ hκ hRic p hΩb hΦ₁L fun y ↦ le_max_right _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hc₁0
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (hzero hΦ₁L)]
    exact setIntegral_mono_on (hint hΦ₁L).integrableOn (hint hφL).abs.integrableOn hΩm
      fun y _ ↦ max_le (le_abs_self _) (abs_nonneg _)
  -- (g) the bounded part of the negative part, through the radial test function
  have hCR : IsLipTestOn Ω (fun y ↦ C * R y) := hR.const_mul C
  have hΨL : IsLipTestOn Ω (fun y ↦ C * R y - Φ₂ y) := hCR.sub hΦ₂L
  have hΦ₂0 : ∀ y, 0 ≤ Φ₂ y := fun y ↦ le_min (le_max_right _ _) hC
  have hΨ0 : ∀ y, 0 ≤ C * R y - Φ₂ y := fun y ↦ by
    by_cases hy : φ y = 0
    · simp only [hΦ₂, hy, neg_zero, max_self, min_eq_left hC, sub_zero]
      exact mul_nonneg hC (hR01 y).1
    · rw [hR1 y (subset_tsupport _ hy), mul_one]
      exact sub_nonneg.2 (min_le_right _ _)
  have hTΨ := annulusT_le hn hμ hκ hRic p hΩb hΨL hΨ0
  rw [annulusT_sub hμ p hb hΩb hCR hΦ₂L, annulusT_const_mul] at hTΨ
  have hRΩ : ∫ y, R y ∂μ ≤ μ.real Ω := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (hzero hR)]
    calc ∫ y in Ω, R y ∂μ ≤ ∫ y in Ω, (1 : ℝ) ∂μ :=
          setIntegral_mono_on (hint hR).integrableOn (integrableOn_const hμΩ.ne) hΩm
            fun y _ ↦ (hR01 y).2
      _ = μ.real Ω := by rw [setIntegral_const, smul_eq_mul, mul_one]
  have hintΨ : ∫ y, (C * R y - Φ₂ y) ∂μ ≤ C * μ.real Ω := by
    calc ∫ y, (C * R y - Φ₂ y) ∂μ ≤ ∫ y, C * R y ∂μ :=
          integral_mono (hint hΨL) (hint hCR) fun y ↦ by linarith [hΦ₂0 y]
      _ = C * ∫ y, R y ∂μ := integral_const_mul _ _
      _ ≤ C * μ.real Ω := mul_le_mul_of_nonneg_left hRΩ hC
  have hgΦ₂ : -annulusT n μ p Φ₂ ≤ C * (c₁ * μ.real Ω + Q) := by
    have h1 := mul_le_mul_of_nonneg_left hintΨ hc₁0
    have h2 := mul_le_mul_of_nonneg_left hRQ hC
    nlinarith
  -- (h) the unbounded part
  have hh3 : -annulusT n μ p Φ₃ ≤ X / 8 + 2 * ∫ y in Ω, ‖rgrad (E := 𝔼 n) Φ₃ y‖ ^ 2 ∂μ := by
    rw [hTΩ hΦ₃L]
    have hi := integrableOn_inner_of_sq (hmV Φ₃) hV2 (hgrad2 hΦ₃L)
    refine (neg_le_abs _).trans (abs_integral_le_integral_abs.trans ?_)
    calc ∫ y in Ω, |⟪V y, rgrad (E := 𝔼 n) Φ₃ y⟫| ∂μ ≤
          ∫ y in Ω, (‖V y‖ ^ 2 / 8 + 2 * ‖rgrad (E := 𝔼 n) Φ₃ y‖ ^ 2) ∂μ := by
          refine setIntegral_mono_on hi.abs ((hV2.div_const 8).add
            ((hgrad2 hΦ₃L).const_mul 2)) hΩm fun y _ ↦ ?_
          have := abs_inner_le_young (V y) (rgrad (E := 𝔼 n) Φ₃ y) (s := 1 / 8) (by norm_num)
          convert this using 1; ring
      _ = X / 8 + 2 * ∫ y in Ω, ‖rgrad (E := 𝔼 n) Φ₃ y‖ ^ 2 ∂μ := by
          rw [integral_add (hV2.div_const 8) ((hgrad2 hΦ₃L).const_mul 2), integral_div,
            integral_const_mul]
  -- (a)–(d): the pairing with `∇w`
  have hiVw := integrableOn_inner_of_sq (hmV w) hV2 hw2
  have hiVG := integrableOn_inner_of_sq hmVG hV2 hgi
  have hiVφ := integrableOn_inner_of_sq (hmV φ) hV2 (hgrad2 hφL)
  have hX : X = ∫ y in Ω, ⟪V y, rgrad (E := 𝔼 n) w y⟫ ∂μ + ∫ y in Ω, ⟪V y, G y⟫ ∂μ := by
    rw [← integral_add hiVw hiVG]
    refine setIntegral_congr_fun hΩm fun y hy ↦ ?_
    rw [← inner_add_right, ← hVeq y hy, real_inner_self_eq_norm_sq]
  have hb' : ∫ y in Ω, ⟪V y, G y⟫ ∂μ ≤ X / 4 + η := by
    calc ∫ y in Ω, ⟪V y, G y⟫ ∂μ ≤ ∫ y in Ω, (‖V y‖ ^ 2 / 4 + ‖G y‖ ^ 2) ∂μ := by
          refine setIntegral_mono_on hiVG ((hV2.div_const 4).add hgi) hΩm fun y _ ↦ ?_
          have := abs_inner_le_young (V y) (G y) (s := 1 / 4) (by norm_num)
          have h2 := le_abs_self ⟪V y, G y⟫
          have e : 1 / 4 * ‖V y‖ ^ 2 + ‖G y‖ ^ 2 / (4 * (1 / 4)) = ‖V y‖ ^ 2 / 4 + ‖G y‖ ^ 2 := by
            ring
          linarith
      _ = X / 4 + ∫ y in Ω, ‖G y‖ ^ 2 ∂μ := by
          rw [integral_add (hV2.div_const 4) hgi, integral_div]
      _ ≤ X / 4 + η := by linarith
  have hEi := hφw
  have hc' : ∫ y in Ω, ⟪V y, rgrad (E := 𝔼 n) w y⟫ ∂μ ≤ annulusT n μ p φ + X / 8 +
      2 * ∫ y in Ω, ‖rgrad (E := 𝔼 n) φ y - rgrad (E := 𝔼 n) w y‖ ^ 2 ∂μ := by
    rw [hTΩ hφL]
    calc ∫ y in Ω, ⟪V y, rgrad (E := 𝔼 n) w y⟫ ∂μ ≤ ∫ y in Ω, (⟪V y, rgrad (E := 𝔼 n) φ y⟫ +
          (‖V y‖ ^ 2 / 8 + 2 * ‖rgrad (E := 𝔼 n) φ y - rgrad (E := 𝔼 n) w y‖ ^ 2)) ∂μ := by
          refine setIntegral_mono_on hiVw (hiVφ.add ((hV2.div_const 8).add
            (hEi.const_mul 2))) hΩm fun y _ ↦ ?_
          have h1 := abs_inner_le_young (V y)
            (rgrad (E := 𝔼 n) φ y - rgrad (E := 𝔼 n) w y) (s := 1 / 8) (by norm_num)
          have h2 := neg_abs_le ⟪V y, rgrad (E := 𝔼 n) φ y - rgrad (E := 𝔼 n) w y⟫
          rw [inner_sub_right] at h1 h2
          have e : 1 / 8 * ‖V y‖ ^ 2 + ‖rgrad (E := 𝔼 n) φ y - rgrad (E := 𝔼 n) w y‖ ^ 2 /
              (4 * (1 / 8)) = ‖V y‖ ^ 2 / 8 +
                2 * ‖rgrad (E := 𝔼 n) φ y - rgrad (E := 𝔼 n) w y‖ ^ 2 := by ring
          linarith
      _ = ∫ y in Ω, ⟪V y, rgrad (E := 𝔼 n) φ y⟫ ∂μ + X / 8 +
          2 * ∫ y in Ω, ‖rgrad (E := 𝔼 n) φ y - rgrad (E := 𝔼 n) w y‖ ^ 2 ∂μ := by
          have hV2' : IntegrableOn (fun y ↦ ‖V y‖ ^ 2) Ω μ := hV2
          rw [integral_add (g := fun y ↦ ‖V y‖ ^ 2 / 8 +
              2 * ‖rgrad (E := 𝔼 n) φ y - rgrad (E := 𝔼 n) w y‖ ^ 2) hiVφ
              ((hV2'.div_const 8).add (hEi.const_mul 2)),
            integral_add (hV2'.div_const 8) (hEi.const_mul 2), integral_div, integral_const_mul]
          ring
  rw [hTdec] at hc'
  linarith

/-- **The energy estimate (c) in `L²`** (p. 124, "integration by parts and (α)–(β) give
`∫ |∇(h − d_p²)|² ≤ Ψ`"): with `w = h − g ∈ H¹₀(Ω)`, `|w| ≤ C₀` on `Ω`,
`∫_Ω |∇g − ∇d_p²|² ≤ η`, and radial test functions with `−T(R) ≤ Q` (II),
`∫_Ω |∇h − ∇d_p²|² ≤ 2((C₀ + 1)(2c₁|Ω| + Q) + η)`, `c₁ = 2b√((n − 1)κ)`. -/
theorem annulus_energy_le (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : RicciGE n M (-κ)) (p : M) {a b : ℝ} (ha : 0 < a) (hab : a < b) {g h : M → ℝ}
    (hg : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ g)
    (hh : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h (openAnnulus p a b))
    (hΔ : ∀ y ∈ openAnnulus p a b, rlap (𝔼 n) h y = 2 * n)
    (hH : PDE.IsH10Limit (n := n) μ (openAnnulus p a b) (h - g)) {C₀ η Q : ℝ} (hC₀ : 0 ≤ C₀)
    (hw : ∀ y ∈ openAnnulus p a b, |h y - g y| ≤ C₀)
    (hgi : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) g y -
      rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y‖ ^ 2) (openAnnulus p a b) μ)
    (hgη : ∫ y in openAnnulus p a b, ‖rgrad (E := 𝔼 n) g y -
      rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y‖ ^ 2 ∂μ ≤ η)
    (hrad : ∀ K : Set M, IsCompact K → K ⊆ openAnnulus p a b → ∃ R : M → ℝ,
      IsLipTestOn (openAnnulus p a b) R ∧ (∀ y, 0 ≤ R y ∧ R y ≤ 1) ∧ (∀ y ∈ K, R y = 1) ∧
        -annulusT n μ p R ≤ Q) :
    IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) h y -
      rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y‖ ^ 2) (openAnnulus p a b) μ ∧
    ∫ y in openAnnulus p a b, ‖rgrad (E := 𝔼 n) h y -
      rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y‖ ^ 2 ∂μ ≤
      2 * ((C₀ + 1) * (2 * (2 * b * √(((n : ℝ) - 1) * κ)) * μ.real (openAnnulus p a b) + Q) +
        η) := by
  set Ω := openAnnulus p a b with hΩdef
  set c₁ := 2 * b * √(((n : ℝ) - 1) * κ) with hc₁
  set C := C₀ + 1 with hC
  set w : M → ℝ := h - g with hwdef
  have hb : 0 ≤ b := ha.le.trans hab.le
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hΩo : IsOpen Ω := isOpen_openAnnulus p a b
  have hΩm : MeasurableSet Ω := hΩo.measurableSet
  have hΩc : IsCompact (closure Ω) := isCompact_closure_openAnnulus n p a hb
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hμΩ : μ Ω < ⊤ := (measure_mono subset_closure).trans_lt hΩc.measure_lt_top
  have hw2 : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) w y‖ ^ 2) Ω μ :=
    PDE.IsH10Limit.integrableOn_norm_rgrad_sq hμ hH
  have hwgrad : ∀ y ∈ Ω, rgrad (E := 𝔼 n) w y = rgrad (E := 𝔼 n) h y - rgrad (E := 𝔼 n) g y :=
    fun y hy ↦ PDE.rgrad_sub ((hh.contMDiffAt (hΩo.mem_nhds hy)).mdifferentiableAt (by simp))
      ((hg y).mdifferentiableAt (by simp))
  have hV2 : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) h y -
      rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y‖ ^ 2) Ω μ := by
    refine ((hw2.const_mul 2).add (hgi.const_mul 2)).mono'
      (aestronglyMeasurable_norm_rgrad_sub_sq _ _)
      ((ae_restrict_iff' hΩm).2 (Eventually.of_forall fun y hy ↦ ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have e : rgrad (E := 𝔼 n) h y - rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y =
        rgrad (E := 𝔼 n) w y + (rgrad (E := 𝔼 n) g y -
          rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y) := by rw [hwgrad y hy]; abel
    rw [e]
    have h1 := norm_add_le (rgrad (E := 𝔼 n) w y) (rgrad (E := 𝔼 n) g y -
      rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y)
    simp only [Pi.add_apply]
    nlinarith [norm_nonneg (rgrad (E := 𝔼 n) w y), norm_nonneg (rgrad (E := 𝔼 n) g y -
      rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y), norm_nonneg (rgrad (E := 𝔼 n) w y +
      (rgrad (E := 𝔼 n) g y - rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y)),
      sq_nonneg (‖rgrad (E := 𝔼 n) w y‖ - ‖rgrad (E := 𝔼 n) g y -
      rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y‖)]
  refine ⟨hV2, ?_⟩
  set X := ∫ y in Ω, ‖rgrad (E := 𝔼 n) h y -
      rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y‖ ^ 2 ∂μ with hXdef
  have hH' := hH
  obtain ⟨φ₀, hφt, hi1, hi2, hl1, hl2⟩ := hH'
  have hwm : AEStronglyMeasurable w (μ.restrict Ω) :=
    (hh.continuousOn.sub hg.continuous.continuousOn).aestronglyMeasurable hΩm
  obtain ⟨ns, hns, hae⟩ := exists_subseq_ae_tendsto_of_integral_sq (ν := μ.restrict Ω)
    (f := φ₀) (g := w) (fun k ↦ (hφt k).1.continuous.aestronglyMeasurable.sub hwm) hi1 hl1
  set φ : ℕ → M → ℝ := fun k ↦ φ₀ (ns k) with hφ
  set Ek : ℕ → ℝ := fun k ↦ ∫ y in Ω, ‖rgrad (E := 𝔼 n) (φ k) y - rgrad (E := 𝔼 n) w y‖ ^ 2 ∂μ
    with hEk
  set Lk : ℕ → ℝ := fun k ↦ ∫ y in Ω, (φ k y - w y) ^ 2 ∂μ with hLk
  set Zf : ℕ → M → ℝ := fun k ↦ {y | φ k y < -C}.indicator
    (fun y ↦ ‖rgrad (E := 𝔼 n) w y‖ ^ 2) with hZf
  set Zk : ℕ → ℝ := fun k ↦ ∫ y in Ω, Zf k y ∂μ with hZk
  have hE : Tendsto Ek atTop (𝓝 0) := hl2.comp hns.tendsto_atTop
  have hL : Tendsto Lk atTop (𝓝 0) := hl1.comp hns.tendsto_atTop
  have hZm : ∀ k, MeasurableSet {y | φ k y < -C} := fun k ↦
    measurableSet_lt (hφt (ns k)).1.continuous.measurable measurable_const
  have hZ : Tendsto Zk atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := μ.restrict Ω) (F := Zf)
      (f := fun _ ↦ (0 : ℝ)) (fun y ↦ ‖rgrad (E := 𝔼 n) w y‖ ^ 2)
      (fun k ↦ (aestronglyMeasurable_norm_rgrad_sq w).indicator (hZm k)) hw2
      (fun k ↦ Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
        exact indicator_le_self' (fun _ _ ↦ sq_nonneg _) y)
      (by
        filter_upwards [hae, ae_restrict_mem hΩm] with y hy hyΩ
        have hwy : -C < w y := by
          have := (abs_le.1 (hw y hyΩ)).1
          simp only [hC, hwdef, Pi.sub_apply]; linarith
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hy.eventually (lt_mem_nhds hwy)] with i hi
        exact (indicator_of_notMem (fun h' ↦ absurd (show φ i y < -C from h') (not_lt.2 hi.le))
          _).symm)
    simpa using this
  have hstep : ∀ k, X / 2 ≤ c₁ * ((C₀ + 1 / 2) * μ.real Ω + Lk k / 2) +
      C * (c₁ * μ.real Ω + Q) + 6 * Ek k + 4 * Zk k + η := by
    intro k
    have hφT := hφt (ns k)
    obtain ⟨R, hR, hR01, hR1, hRQ⟩ := hrad (tsupport (φ k)) hφT.2.1 hφT.2.2
    have hs := annulus_energy_step hn hμ hκ hRic p ha hab hg hh hΔ hV2 hw2 hgi hgη hφT
      (hi2 (ns k)) (C := C) (by positivity) hR hR01 hR1 hRQ
    have hφi : Integrable (φ k) μ := hφT.1.continuous.integrable_of_hasCompactSupport hφT.2.1
    have hA : ∫ y in Ω, |φ k y| ∂μ ≤ (C₀ + 1 / 2) * μ.real Ω + Lk k / 2 := by
      calc ∫ y in Ω, |φ k y| ∂μ ≤ ∫ y in Ω, ((C₀ + 1 / 2) + (φ k y - w y) ^ 2 / 2) ∂μ := by
            refine setIntegral_mono_on hφi.abs.integrableOn
              ((integrableOn_const hμΩ.ne).add ((hi1 (ns k)).div_const 2)) hΩm fun y hy ↦ ?_
            have h1 := hw y hy
            have h2 : |φ k y| ≤ |w y| + |φ k y - w y| := by
              have := abs_add_le (w y) (φ k y - w y)
              rwa [add_sub_cancel] at this
            have h3 := sq_nonneg (|φ k y - w y| - 1)
            simp only [hwdef, Pi.sub_apply] at h1 h2 h3 ⊢
            nlinarith [sq_abs (φ k y - (h y - g y))]
        _ = (C₀ + 1 / 2) * μ.real Ω + Lk k / 2 := by
            rw [integral_add (integrableOn_const hμΩ.ne) ((hi1 (ns k)).div_const 2),
              setIntegral_const, integral_div, smul_eq_mul]
            ring
    have hB : ∫ y in Ω, ‖rgrad (E := 𝔼 n) (fun z ↦ max (-φ k z - C) 0) y‖ ^ 2 ∂μ ≤
        2 * Ek k + 2 * Zk k := by
      obtain ⟨Kφ, hKφ⟩ := exists_lipschitzWith_of_contMDiff hφT.1 hφT.2.1
      have h3L : IsLipTestOn Ω (fun z ↦ max (-φ k z - C) 0) :=
        (isLipTestOn_of_isTestFnOn hφT).of_vanish
          ⟨_, ((hKφ.neg.sub (LipschitzWith.const C)).max_const 0)⟩ fun y hy ↦ by
            show max (-φ₀ (ns k) y - C) 0 = 0
            rw [hy, neg_zero, zero_sub]; exact max_eq_right (by linarith)
      obtain ⟨⟨K3, hK3⟩, h3c, -⟩ := h3L
      have hcont : Continuous fun z ↦ -φ k z - C := hφT.1.continuous.neg.sub continuous_const
      calc ∫ y in Ω, ‖rgrad (E := 𝔼 n) (fun z ↦ max (-φ k z - C) 0) y‖ ^ 2 ∂μ ≤
            ∫ y in Ω, (2 * ‖rgrad (E := 𝔼 n) (φ k) y - rgrad (E := 𝔼 n) w y‖ ^ 2 +
              2 * Zf k y) ∂μ := by
            refine integral_mono_ae (integrable_norm_rgrad_sq_of_lipschitzWith hμ hK3 h3c).integrableOn
              (((hi2 (ns k)).const_mul 2).add ((hw2.indicator (hZm k)).const_mul 2)) ?_
            filter_upwards [ae_restrict_of_ae (ae_rgrad_posPart hμ hcont)] with y hy
            have hZ0 : 0 ≤ Zf k y := indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
            rw [hy]
            split_ifs with hpos
            · have hd : MDiffAt (fun z ↦ -φ k z) y :=
                ((hφT.1 y).mdifferentiableAt (by simp)).neg
              rw [rgrad_sub_const C hd, rgrad_neg, norm_neg]
              have hlt : φ k y < -C := by linarith
              have hZe : Zf k y = ‖rgrad (E := 𝔼 n) w y‖ ^ 2 :=
                indicator_of_mem (show y ∈ {y | φ k y < -C} from hlt) _
              rw [hZe]
              have h1 := norm_add_le (rgrad (E := 𝔼 n) (φ k) y - rgrad (E := 𝔼 n) w y)
                (rgrad (E := 𝔼 n) w y)
              rw [sub_add_cancel] at h1
              nlinarith [norm_nonneg (rgrad (E := 𝔼 n) (φ k) y - rgrad (E := 𝔼 n) w y),
                norm_nonneg (rgrad (E := 𝔼 n) w y), norm_nonneg (rgrad (E := 𝔼 n) (φ k) y),
                sq_nonneg (‖rgrad (E := 𝔼 n) (φ k) y - rgrad (E := 𝔼 n) w y‖ -
                  ‖rgrad (E := 𝔼 n) w y‖)]
            · rw [norm_zero]
              have := sq_nonneg ‖rgrad (E := 𝔼 n) (φ k) y - rgrad (E := 𝔼 n) w y‖
              simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
              positivity
        _ = 2 * Ek k + 2 * Zk k := by
            rw [integral_add ((hi2 (ns k)).const_mul 2) ((hw2.indicator (hZm k)).const_mul 2),
              integral_const_mul, integral_const_mul]
    have := mul_le_mul_of_nonneg_left hA hc₁0
    linarith
  have hlim : Tendsto (fun k ↦ c₁ * ((C₀ + 1 / 2) * μ.real Ω + Lk k / 2) +
      C * (c₁ * μ.real Ω + Q) + 6 * Ek k + 4 * Zk k + η) atTop
      (𝓝 (c₁ * ((C₀ + 1 / 2) * μ.real Ω + 0 / 2) + C * (c₁ * μ.real Ω + Q) + 6 * 0 + 4 * 0 +
        η)) :=
    ((((tendsto_const_nhds.add (hL.div_const 2)).const_mul c₁).add tendsto_const_nhds).add
      (hE.const_mul 6)).add (hZ.const_mul 4) |>.add tendsto_const_nhds
  have hfin := ge_of_tendsto' hlim hstep
  have hμr : 0 ≤ μ.real Ω := measureReal_nonneg
  nlinarith

end Energy

end RicciGeometry
