module

public import RicciGeometry.Analysis.WeylLemmaAux2

/-!
# Weyl's lemma on `M` for locally Lipschitz very weakly harmonic functions

Lecture notes, proof of Theorem 12.5 ("`b₊ ∈ C^∞` and `Δb₊ = 0`": Weyl's lemma).

* `contMDiffAt_of_integral_mul_rlap_eq_zero`: if `b` is locally Lipschitz on the open `Ω` and
  `∫ b Δφ = 0` for every smooth `φ` with compact support in `Ω`, then `b` is smooth at every point
  of `Ω`. In a chart, `b ∘ φ⁻¹` is a weak solution of `div (A ∇u) = 0`
  (`exists_isWeakSolutionOn_chart`); the interior regularity theorem
  `exists_contDiffOn_ae_eq_of_isWeakSolutionOn` gives a smooth representative, which equals the
  continuous function a.e. hence everywhere.
* `weyl_lemma`: moreover `Δb = 0` pointwise on `Ω` (Green twice and the fundamental lemma).
* `weyl_lemma_of_lipschitzWith`: the global version for `b` Lipschitz on `M`, `Ω = univ`.

The hypothesis is the very weak form of `Δb = 0`; connectedness of `M` is only used to have
Lipschitz test machinery on `M` (Green identities).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **Weyl's lemma, regularity part.** A function locally Lipschitz on the open `Ω` with
`∫ b Δφ = 0` for all smooth `φ` with compact support in `Ω` is smooth on `Ω`. -/
theorem contMDiffAt_of_integral_mul_rlap_eq_zero (hμ : IsRiemannianVolume n M μ) {Ω : Set M}
    (hΩ : IsOpen Ω) {b : M → ℝ} (hb : LocallyLipschitzOn Ω b)
    (h : ∀ φ : M → ℝ, CMDiff ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ y, b y * rlap (𝔼 n) φ y ∂μ = 0) {p : M} (hp : p ∈ Ω) :
    ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ b p := by
  obtain ⟨ρ, hρ, H, ⟨L, hH⟩, hsub, hbH, hws⟩ := exists_isWeakSolutionOn_chart hμ hΩ hb h hp
  set Ψ := extChartAt 𝓘(ℝ, 𝔼 n) p with hΨ
  obtain ⟨ũ, hũ, hae⟩ := exists_contDiffOn_ae_eq_of_isWeakSolutionOn (Ω := ball (Ψ p) ρ)
    isOpen_ball ((contDiffOn_chartA p).mono hsub)
    (fun y hy ξ η ↦ inner_chartA_comm (hsub hy) ξ η)
    (fun K hKB hK ↦ exists_elliptic_chartA p hK (hKB.trans hsub)) hws
  have hae' : ũ =ᵐ[volume.restrict (ball (Ψ p) ρ)] H :=
    (ae_restrict_iff' isOpen_ball.measurableSet).2 hae
  have heq : EqOn ũ H (ball (Ψ p) ρ) :=
    Measure.eqOn_open_of_ae_eq hae' isOpen_ball hũ.continuousOn hH.continuous.continuousOn
  have hcd : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (ũ ∘ Ψ) p :=
    ((hũ.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).contMDiffAt).comp p
      contMDiffAt_extChartAt
  refine hcd.congr_of_eventuallyEq ?_
  have hp' : p ∈ Ψ.source := mem_extChartAt_source p
  filter_upwards [extChartAt_source_mem_nhds' hp',
    (continuousAt_extChartAt' (I := 𝓘(ℝ, 𝔼 n)) hp').preimage_mem_nhds
      (isOpen_ball.mem_nhds (mem_ball_self hρ))] with x hx hxB
  have := hbH _ hxB
  rw [Ψ.left_inv hx] at this
  simp only [comp_apply]
  rw [heq hxB, this]

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] in
/-- **Fundamental lemma (positive case).** A continuous `g` with `∫ φ g = 0` for all nonnegative
test functions supported in an open `W ∋ x₁` cannot be positive at `x₁`. -/
theorem not_pos_of_integral_mul_eq_zero (hμ : IsRiemannianVolume n M μ) {g : M → ℝ}
    (hg : Continuous g) {W : Set M} (hW : IsOpen W) {x₁ : M} (hx₁ : x₁ ∈ W)
    (h : ∀ φ : M → ℝ, CMDiff ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W → (∀ y, 0 ≤ φ y) →
      ∫ y, φ y * g y ∂μ = 0) : ¬ 0 < g x₁ := by
  intro hpos
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have := isOpenPosMeasure_of_isRiemannianVolume hμ
  have hVo : IsOpen {y | 0 < g y} := isOpen_lt continuous_const hg
  obtain ⟨η, hη, hηc, hηW, hη01, V, hVo', hxV, hV1⟩ := PDE.exists_cutoff_manifold (E := 𝔼 n)
    (isCompact_singleton (x := x₁)) (hW.inter hVo) (singleton_subset_iff.2 ⟨hx₁, hpos⟩)
  have h0 := h η hη hηc (hηW.trans inter_subset_left) fun y ↦ (hη01 y).1
  have hnn : ∀ y, 0 ≤ η y * g y := fun y ↦ by
    by_cases hy : η y = 0
    · simp [hy]
    · exact mul_nonneg (hη01 y).1 (le_of_lt (hηW (subset_tsupport _ hy)).2)
  have hcont : Continuous fun y ↦ η y * g y := hη.continuous.mul hg
  have hint : Integrable (fun y ↦ η y * g y) μ :=
    hcont.integrable_of_hasCompactSupport hηc.mul_right
  have hae := (integral_eq_zero_iff_of_nonneg hnn hint).1 h0
  have hz : (fun y ↦ η y * g y) = 0 :=
    (Continuous.ae_eq_iff_eq μ hcont continuous_const).1 hae
  have := congrFun hz x₁
  simp only [hV1 x₁ (hxV rfl), one_mul, Pi.zero_apply] at this
  exact absurd this (ne_of_gt hpos)

/-- **Weyl's lemma.** A function `b` locally Lipschitz on the open `Ω` with `∫ b Δφ = 0` for every
smooth `φ` with compact support in `Ω` is smooth on `Ω` and satisfies `Δ b = 0` pointwise on `Ω`. -/
theorem weyl_lemma (hμ : IsRiemannianVolume n M μ) {Ω : Set M} (hΩ : IsOpen Ω) {b : M → ℝ}
    (hb : LocallyLipschitzOn Ω b)
    (h : ∀ φ : M → ℝ, CMDiff ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ y, b y * rlap (𝔼 n) φ y ∂μ = 0) :
    ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ b Ω ∧ ∀ x ∈ Ω, rlap (𝔼 n) b x = 0 := by
  have hsm : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ b Ω := fun p hp ↦
    (contMDiffAt_of_integral_mul_rlap_eq_zero hμ hΩ hb h hp).contMDiffWithinAt
  refine ⟨hsm, fun x₁ hx₁ ↦ ?_⟩
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  obtain ⟨b', hb'sm, hb'c, hb'Ω, hb'eq⟩ := exists_global_eq_near (n := n) hΩ
    (isCompact_singleton (x := x₁)) (singleton_subset_iff.2 hx₁) hsm
  obtain ⟨W₀, hW₀, hxW₀⟩ := (hb'eq x₁ rfl).exists_mem
  obtain ⟨W₁, hW₁s, hW₁o, hxW₁⟩ := mem_nhds_iff.1 hW₀
  set W := W₁ ∩ Ω with hWdef
  have hWo : IsOpen W := hW₁o.inter hΩ
  have hxW : x₁ ∈ W := ⟨hxW₁, hx₁⟩
  have hWeq : ∀ y ∈ W, b' y = b y := fun y hy ↦ hxW₀ (hW₁s hy.1)
  obtain ⟨Lb, hLb⟩ := exists_lipschitzWith_of_contMDiff hb'sm hb'c
  set g := rlap (𝔼 n) b' with hg
  have hgc : Continuous g := continuous_rlap (hb'sm.of_le (by simp))
  have hkey : ∀ φ : M → ℝ, CMDiff ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W →
      ∫ y, φ y * g y ∂μ = 0 := by
    intro φ hφ hφc hφW
    obtain ⟨Lφ, hLφ⟩ := exists_lipschitzWith_of_contMDiff hφ hφc
    have e1 := integral_mul_rlap_eq_neg_integral_inner (n := n) hμ isOpen_univ
      hLb.locallyLipschitz.locallyLipschitzOn hφ hφc (subset_univ _)
    have e2 := integral_inner_rgrad_eq_neg_integral_mul_rlap_of_lipschitz hμ hLφ hφc
      isOpen_univ (subset_univ _) hb'sm.contMDiffOn
    have e3 : ∫ y, b' y * rlap (𝔼 n) φ y ∂μ = ∫ y, b y * rlap (𝔼 n) φ y ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ tsupport φ
      · simp only [hWeq y (hφW hy)]
      · simp only [PDE.rlap_eq_zero_of_notMem_tsupport hy, mul_zero]
    have e4 := h φ hφ hφc (hφW.trans inter_subset_right)
    have e5 : ∫ y, ⟪rgrad (E := 𝔼 n) b' y, rgrad (E := 𝔼 n) φ y⟫ ∂μ =
        ∫ y, ⟪rgrad (E := 𝔼 n) φ y, rgrad (E := 𝔼 n) b' y⟫ ∂μ :=
      integral_congr_ae (Eventually.of_forall fun y ↦ real_inner_comm _ _)
    rw [e3, e4, e5, e2] at e1
    linarith
  have hpos : ¬ 0 < g x₁ := not_pos_of_integral_mul_eq_zero hμ hgc hWo hxW fun φ hφ hφc hφW _ ↦
    hkey φ hφ hφc hφW
  have hneg : ¬ 0 < (-g) x₁ := not_pos_of_integral_mul_eq_zero hμ hgc.neg hWo hxW
    fun φ hφ hφc hφW _ ↦ by
      have := hkey φ hφ hφc hφW
      simp only [Pi.neg_apply, mul_neg, integral_neg, this, neg_zero]
  have hgz : g x₁ = 0 := by
    simp only [Pi.neg_apply, Left.neg_pos_iff, not_lt] at hneg hpos
    exact le_antisymm hpos hneg
  calc rlap (𝔼 n) b x₁ = rlap (𝔼 n) b' x₁ :=
        rlap_congr (E := 𝔼 n) ((hb'sm x₁).of_le (by simp)) (hb'eq x₁ rfl).symm
    _ = 0 := hgz

/-- **Weyl's lemma, global Lipschitz version** (`Ω = M`): a Lipschitz `b` on `M` with
`∫ b Δφ = 0` for every smooth compactly supported `φ` is smooth and harmonic. -/
theorem weyl_lemma_of_lipschitzWith (hμ : IsRiemannianVolume n M μ) {b : M → ℝ} {K : ℝ≥0}
    (hb : LipschitzWith K b)
    (h : ∀ φ : M → ℝ, CMDiff ∞ φ → HasCompactSupport φ → ∫ y, b y * rlap (𝔼 n) φ y ∂μ = 0) :
    CMDiff ∞ b ∧ ∀ x, rlap (𝔼 n) b x = 0 := by
  obtain ⟨h1, h2⟩ := weyl_lemma hμ isOpen_univ hb.locallyLipschitz.locallyLipschitzOn
    fun φ hφ hφc _ ↦ h φ hφ hφc
  exact ⟨fun x ↦ (h1 x (mem_univ x)).contMDiffAt univ_mem, fun x ↦ h2 x (mem_univ x)⟩

end RicciGeometry
