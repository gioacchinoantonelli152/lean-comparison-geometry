module

public import RicciGeometry.Analysis.WeakSobolev

/-!
# `W^{1,2}` on an open subset: basic API

Weak gradients: monotonicity in the domain, smooth functions, constants, linearity, the product
rule with a smooth function (all under local integrability of `u`, which `HasWeakGradOn` does not
contain), and the gradient form of the distributional inequality.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
/-- A function integrable on a compact set `K` times a continuous function vanishing outside `K`
is integrable. -/
theorem integrable_mul_of_vanishing {μ : Measure M} {u g : M → ℝ} {K : Set M} (hK : IsCompact K)
    (hu : IntegrableOn u K μ) (hg : Continuous g) (hgK : ∀ x ∉ K, g x = 0) :
    Integrable (fun x ↦ u x * g x) μ := by
  have h : IntegrableOn (fun x ↦ u x * g x) K μ := hu.mul_continuousOn hg.continuousOn hK
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 h
  intro x hx
  by_contra hxK
  exact hx (by simp [hgK x hxK])

namespace HasWeakGradOn

variable {μ : Measure M} {Ω Ω' : Set M} {u v : M → ℝ} {V W : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x}

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
/-- A weak gradient on `Ω` is a weak gradient on every subset. -/
theorem mono (h : HasWeakGradOn μ Ω u V) (hΩ : Ω' ⊆ Ω) : HasWeakGradOn μ Ω' u V :=
  fun X hX ↦ h X (hX.mono hΩ)

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
/-- The zero field is a weak gradient of the zero function (convenience for the algebra below). -/
theorem const_smul (c : ℝ) (h : HasWeakGradOn μ Ω u V) :
    HasWeakGradOn μ Ω (fun x ↦ c * u x) (fun x ↦ c • V x) := by
  intro X hX
  obtain ⟨h1, h2⟩ := h X hX
  refine ⟨?_, ?_⟩
  · simpa [real_inner_smul_left] using h1.const_mul c
  · simp only [real_inner_smul_left, mul_assoc, integral_const_mul, h2, mul_neg]

/-- Local integrability of `u` on `Ω` in the form used by the algebra of weak gradients. -/
theorem integrable_mul_rdiv (hu : LocallyIntegrableOn u Ω μ) {X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x}
    (hX : IsTestFieldOn Ω X) : Integrable (fun x ↦ u x * rdiv X x) μ := by
  obtain ⟨K, hK, hKΩ, -, hdK⟩ := hX.rdiv_eq_zero
  exact integrable_mul_of_vanishing hK (hu.integrableOn_compact_subset hKΩ hK) hX.continuous_rdiv hdK

/-- A smooth function has its Riemannian gradient as weak gradient. -/
theorem of_smooth [SigmaCompactSpace M] (hμ : IsRiemannianVolume n M μ) {w : M → ℝ}
    (hw : CMDiff ∞ w) : HasWeakGradOn μ Ω w (rgrad (E := 𝔼 n) w) := by
  intro X hX
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  obtain ⟨hX1, K, hK, hKΩ, hXK⟩ := hX
  have hgr : CMDiff 1 (T% (rgrad (E := 𝔼 n) w)) := (cmdiff_infty_rgrad hw).of_le (by simp)
  refine ⟨?_, integral_mul_rdiv hμ hw (hX1.of_le (by simp)) hK hXK⟩
  exact (continuous_inner_sections hgr (hX1.of_le (by simp))).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hK fun z hz ↦ by simp [hXK z hz])

/-- Constants have weak gradient `0`. -/
theorem of_const [SigmaCompactSpace M] (hμ : IsRiemannianVolume n M μ) (c : ℝ) :
    HasWeakGradOn μ Ω (fun _ ↦ c) (0 : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x) := by
  have h := of_smooth (Ω := Ω) hμ (w := fun _ : M ↦ c) contMDiff_const
  have h0 : rgrad (E := 𝔼 n) (fun _ : M ↦ c) = 0 := funext fun y ↦ rgrad_const c y
  rwa [h0] at h

/-- Sums of weak gradients (for locally integrable functions). -/
theorem add (hu : LocallyIntegrableOn u Ω μ) (hv : LocallyIntegrableOn v Ω μ)
    (hU : HasWeakGradOn μ Ω u V) (hV : HasWeakGradOn μ Ω v W) :
    HasWeakGradOn μ Ω (fun x ↦ u x + v x) (V + W) := by
  intro X hX
  obtain ⟨h1, h2⟩ := hU X hX
  obtain ⟨h3, h4⟩ := hV X hX
  refine ⟨(h1.add h3).congr (Eventually.of_forall fun x ↦ by simp [inner_add_left]), ?_⟩
  simp only [add_mul, Pi.add_apply, inner_add_left]
  rw [integral_add (integrable_mul_rdiv hu hX) (integrable_mul_rdiv hv hX), integral_add h1 h3,
    h2, h4]
  ring

/-- Adding a constant does not change the weak gradient. -/
theorem add_const [SigmaCompactSpace M] (hμ : IsRiemannianVolume n M μ)
    (hu : LocallyIntegrableOn u Ω μ) (h : HasWeakGradOn μ Ω u V) (c : ℝ) :
    HasWeakGradOn μ Ω (fun x ↦ u x + c) V := by
  have hc : LocallyIntegrableOn (fun _ : M ↦ c) Ω μ := by
    have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
    exact (locallyIntegrable_const c).locallyIntegrableOn Ω
  simpa using h.add hu hc (of_const (Ω := Ω) hμ c)

/-- **Product rule** with a smooth function `ψ`: `∇(ψ u) = ψ ∇u + u ∇ψ`. -/
theorem smooth_mul (hu : LocallyIntegrableOn u Ω μ) (h : HasWeakGradOn μ Ω u V) {ψ : M → ℝ}
    (hψ : CMDiff ∞ ψ) :
    HasWeakGradOn μ Ω (fun x ↦ ψ x * u x) (fun x ↦ ψ x • V x + u x • rgrad (E := 𝔼 n) ψ x) := by
  intro X hX
  obtain ⟨hX1, K, hK, hKΩ, hXK⟩ := hX
  have hX' : IsTestFieldOn Ω X := ⟨hX1, K, hK, hKΩ, hXK⟩
  have hψX := hX'.smul hψ
  obtain ⟨h1, h2⟩ := h (ψ • X) hψX
  have hX1' : CMDiff 1 (T% X) := hX1.of_le (by simp)
  have hψ1 : CMDiff 1 ψ := hψ.of_le (by simp)
  have hgr : CMDiff 1 (T% (rgrad (E := 𝔼 n) ψ)) := (cmdiff_infty_rgrad hψ).of_le (by simp)
  have hg : Continuous fun x ↦ ⟪rgrad (E := 𝔼 n) ψ x, X x⟫ := continuous_inner_sections hgr hX1'
  have hgK : ∀ x ∉ K, ⟪rgrad (E := 𝔼 n) ψ x, X x⟫ = 0 := fun x hx ↦ by simp [hXK x hx]
  have hI2 : Integrable (fun x ↦ u x * ⟪rgrad (E := 𝔼 n) ψ x, X x⟫) μ :=
    integrable_mul_of_vanishing hK (hu.integrableOn_compact_subset hKΩ hK) hg hgK
  have hI1 : Integrable (fun x ↦ ψ x * ⟪V x, X x⟫) μ := by
    simpa [real_inner_smul_right] using h1
  have hpt : ∀ x, rdiv (ψ • X) x = ψ x * rdiv X x + ⟪rgrad (E := 𝔼 n) ψ x, X x⟫ := fun x ↦
    rdiv_smul' ((hX1' x).mdifferentiableAt one_ne_zero)
      ((hψ1 x).mdifferentiableAt one_ne_zero)
  have hJ : Integrable (fun x ↦ u x * rdiv (ψ • X) x) μ := integrable_mul_rdiv hu hψX
  have e2 : ∀ x, ⟪ψ x • V x + u x • rgrad (E := 𝔼 n) ψ x, X x⟫ =
      ψ x * ⟪V x, X x⟫ + u x * ⟪rgrad (E := 𝔼 n) ψ x, X x⟫ := fun x ↦ by
    simp [inner_add_left, real_inner_smul_left]
  have e3 : ∀ x, ⟪V x, (ψ • X) x⟫ = ψ x * ⟪V x, X x⟫ := fun x ↦ by
    simp [real_inner_smul_right]
  have e1 : ∀ x, ψ x * u x * rdiv X x =
      u x * rdiv (ψ • X) x - u x * ⟪rgrad (E := 𝔼 n) ψ x, X x⟫ := fun x ↦ by
    rw [hpt x]; ring
  refine ⟨(hI1.add hI2).congr (Eventually.of_forall fun x ↦ (e2 x).symm), ?_⟩
  simp only [e3] at h2
  show ∫ x, ψ x * u x * rdiv X x ∂μ = -∫ x, ⟪ψ x • V x + u x • rgrad (E := 𝔼 n) ψ x, X x⟫ ∂μ
  simp only [e1, e2]
  rw [integral_sub hJ hI2, h2, integral_add hI1 hI2]
  ring

/-- **Gradient form of the distributional inequality**: if `V` is a weak gradient of `u`
on `Ω` and `Δu ≥ -λu` weakly, then `∫ ⟪V, ∇φ⟫ ≤ λ ∫ u φ` for smooth `φ ≥ 0` compactly supported
in `Ω`. -/
theorem inner_rgrad_le_of_isWeakSubsolution {lam : ℝ} {μ : Measure M}
    (h : HasWeakGradOn μ Ω u V) (hs : IsWeakSubsolution (n := n) μ Ω u lam) {φ : M → ℝ}
    (hφ : CMDiff ∞ φ) (hc : HasCompactSupport φ) (hΩ : tsupport φ ⊆ Ω) (hφ0 : ∀ x, 0 ≤ φ x) :
    ∫ x, ⟪V x, rgrad (E := 𝔼 n) φ x⟫ ∂μ ≤ lam * ∫ x, u x * φ x ∂μ := by
  have h2 := (h _ (isTestFieldOn_rgrad hφ hc hΩ)).2
  have h3 := hs φ hφ hc hΩ hφ0
  simp only [rlap_eq] at h3
  linarith

end HasWeakGradOn

end RicciGeometry
