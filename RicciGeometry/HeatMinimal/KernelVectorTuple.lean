module

public import RicciGeometry.HeatMinimal.ChartWeak
public import RicciGeometry.HeatMinimal.LocalTuple
public import RicciGeometry.HeatMinimal.SemigroupAbs
public import RicciGeometry.HeatMinimal.SmoothLimit

/-!
# Weak tuples from the heat semigroup

Eigendata `HmEig` of the Dirichlet resolvent `hmRes` (an eigenbasis `b`, eigenvalues `λ_i ≥ 0`,
`hmRes b_i = (1+λ_i)⁻¹ b_i`; they exist for precompact `U`, but nothing below uses
compactness).  For `g ∈ L²(U)` and `s > 0` put `u_j := D((-λ)^j e^{-λ s}) g`.  Then
`u_j = hmRes (u_j - u_{j+1}) = ι w_j` with `w_j = ι†(u_j - u_{j+1})`, and in every chart
`(u_0∘Ψ, …, u_J∘Ψ)` is a weak tuple (`IsWeakTuple`) whose `L²` and energy norms on a closed ball in
the chart domain are bounded by `C(J,s) ‖g‖` with `C` independent of `U`
(`hmTuple_bound`).
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Manifold Bundle Filter Metric Function
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  {hμ : IsRiemannianVolume n M μ} {U : Set M}

/-- Eigendata of the Dirichlet resolvent: a Hilbert basis of `L²(U)` of eigenvectors,
`hmRes b_i = (1 + λ_i)⁻¹ b_i`, with `λ_i ≥ 0` (so `ν_i = (1+λ_i)⁻¹ ∈ (0,1]`), over a countable
index type (as produced by `hmSpec_exists_basis`). -/
structure HmEig (hμ : IsRiemannianVolume n M μ) (hU : IsOpen U) where
  ι : Type
  countable : Countable ι
  b : HilbertBasis ι ℝ (HmL2 μ U)
  lam : ι → ℝ
  hl : ∀ i, 0 ≤ lam i
  hG : ∀ i, hmRes hμ hU (b i) = (1 + lam i)⁻¹ • b i

namespace HmEig

variable {hU : IsOpen U} (E : HmEig hμ hU)

/-- `u_j = D((-λ)^j e^{-λ s}) g`, the `j`-th time derivative of `P_s g`. -/
def u (s : ℝ) (j : ℕ) (g : HmL2 μ U) : HmL2 μ U := hmSGd E.b E.hl j s g

theorem hmRes_eq_diag : hmRes hμ hU = hmDiag E.b (fun i ↦ (1 + E.lam i)⁻¹)
    ⟨1, fun i ↦ by
      have h0 : 0 < 1 + E.lam i := by linarith [E.hl i]
      rw [abs_of_pos (inv_pos.2 h0)]
      exact inv_le_one_of_one_le₀ (by linarith [E.hl i])⟩ :=
  hmDiag_eq_of_basis _ _ _ E.hG

theorem res_u_sub {s : ℝ} (hs : 0 < s) (j : ℕ) (g : HmL2 μ U) :
    hmRes hμ hU (E.u s j g - E.u s (j + 1) g) = E.u s j g := by
  simp only [u, hmSGd_pos E.b E.hl _ hs]
  rw [E.hmRes_eq_diag]
  refine E.b.repr.injective (lp.ext (funext fun i ↦ ?_))
  have h0 : (1 + E.lam i) ≠ 0 := by linarith [E.hl i]
  simp only [hmDiag_repr, map_sub, lp.coeFn_sub, Pi.sub_apply, hmMult]
  field_simp
  ring

theorem norm_u_le {s : ℝ} (hs : 0 < s) (j : ℕ) (g : HmL2 μ U) :
    ‖E.u s j g‖ ≤ (j.factorial * (s⁻¹) ^ j) * ‖g‖ := by
  simp only [u, hmSGd_pos E.b E.hl _ hs]
  have h := hmDiag_norm_le (b := E.b) (hmMult_bdd E.hl j hs) (C := j.factorial * (s⁻¹) ^ j)
    (by positivity) (abs_hmMult_le E.hl j hs)
  exact ((hmDiag E.b _ _).le_opNorm g).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-- The `H¹₀` preimage `w_j = ι†(u_j - u_{j+1})` of `u_j`. -/
def w (hU : IsOpen U) (E : HmEig hμ hU) (s : ℝ) (j : ℕ) (g : HmL2 μ U) : HmH10 hμ U :=
  (hmIota hμ hU).adjoint (E.u s j g - E.u s (j + 1) g)

theorem iota_w {s : ℝ} (hs : 0 < s) (j : ℕ) (g : HmL2 μ U) :
    hmIota hμ hU (E.w hU s j g) = E.u s j g :=
  E.res_u_sub hs j g

theorem norm_w_sq_le {s : ℝ} (hs : 0 < s) (j : ℕ) (g : HmL2 μ U) :
    ‖E.w hU s j g‖ ^ 2 ≤
      (j.factorial * (s⁻¹) ^ j) * ((j.factorial * (s⁻¹) ^ j) + ((j + 1).factorial * (s⁻¹) ^ (j + 1)))
        * ‖g‖ ^ 2 := by
  have h1 := hmRes_inner_self (hμ := hμ) hU (E.u s j g - E.u s (j + 1) g)
  rw [E.res_u_sub hs] at h1
  have h2 : ‖E.w hU s j g‖ ^ 2 ≤ ‖E.u s j g‖ * ‖E.u s j g - E.u s (j + 1) g‖ := by
    rw [w, ← h1]; exact real_inner_le_norm _ _
  have h3 := E.norm_u_le hs j g
  have h4 := E.norm_u_le hs (j + 1) g
  have h5 : ‖E.u s j g - E.u s (j + 1) g‖ ≤ ‖E.u s j g‖ + ‖E.u s (j + 1) g‖ := norm_sub_le _ _
  have hpos : 0 ≤ ‖g‖ := norm_nonneg _
  calc ‖E.w hU s j g‖ ^ 2 ≤ ‖E.u s j g‖ * ‖E.u s j g - E.u s (j + 1) g‖ := h2
    _ ≤ ((j.factorial * (s⁻¹) ^ j) * ‖g‖) *
        (((j.factorial * (s⁻¹) ^ j) + ((j + 1).factorial * (s⁻¹) ^ (j + 1))) * ‖g‖) := by
      apply mul_le_mul h3 (h5.trans (by nlinarith)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end HmEig

/-- Restriction of a weak gradient to a smaller set. -/
theorem hm_hasWeakGradOn_mono {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Ω B : Set V} {u : V → ℝ}
    {G : V → V} (h : HasWeakGradOn Ω u G) (hB : B ⊆ Ω) : HasWeakGradOn B u G := fun v ↦
  ⟨(h v).1.mono_set hB, (h v).2.1.mono_set hB, fun φ hφ ↦ (h v).2.2 φ (hφ.mono hB)⟩

/-- `hmChart_res` with the explicit gradient `hmChartGrad x₀ (ι† f)`. -/
theorem hmChart_res_explicit (hU : IsOpen U) (x₀ : M) (f : HmL2 μ U) {u F : M → ℝ}
    (hu : u =ᵐ[μ.restrict U] ⇑(hmRes hμ hU f)) (hF : F =ᵐ[μ.restrict U] ⇑f)
    (hFloc : MemLpLoc (chartΩ (n := n) x₀ U) 2 (F ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm)) :
    ∀ ψ : (𝔼 n) → ℝ, IsTestFunctionOn (chartΩ (n := n) x₀ U) ψ →
        ∫ y, ⟪chartA x₀ y (hmChartGrad x₀ ((hmIota hμ hU).adjoint f) y), gradient ψ y⟫ =
          -∫ y, √(chartGram x₀ y).det * (u ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) -
            F ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) * ψ y := by
  intro ψ hψ
  set w : HmH10 hμ U := (hmIota hμ hU).adjoint f with hw
  have hres : hmRes hμ hU f = hmIota hμ hU w := rfl
  rw [hres] at hu
  obtain ⟨h1, h2, h3, h4⟩ := hmChartGrad_spec hU x₀ w hu
  have hΩT : chartΩ (n := n) x₀ U ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := inter_subset_left
  have e := h4 ψ hψ
  have e2 : ⟪w, ((hmPullTest hμ x₀ hψ : HmTest hμ U) : HmH10 hμ U)⟫ =
      ∫ y, √(chartGram x₀ y).det * F ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) * ψ y := by
    rw [hw, ContinuousLinearMap.adjoint_inner_left, hmIota_apply_coe]
    exact hm_inner_L2_pull hμ hU x₀ f hF hψ
  have i1 : Integrable (fun y ↦ √(chartGram x₀ y).det *
      u ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) * ψ y) := hm_integrable_chart x₀ hΩT h2 hψ
  have i2 : Integrable (fun y ↦ √(chartGram x₀ y).det *
      F ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) * ψ y) := hm_integrable_chart x₀ hΩT hFloc hψ
  have e3 : (fun y ↦ √(chartGram x₀ y).det * (u ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) -
      F ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) * ψ y) =
      fun y ↦ √(chartGram x₀ y).det * u ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) * ψ y -
        √(chartGram x₀ y).det * F ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) * ψ y :=
    funext fun y ↦ by ring
  rw [e3, integral_sub i1 i2]
  linarith

/-- In every chart, `(u_j ∘ Ψ, ∇̃ w_j)_{j ≤ J}` is a weak tuple on every `B ⊆ chartΩ x₀ U`
(`div (A ∇u_j) = √det g · u_{j+1}`, i.e. `Δ u_j = u_{j+1}`). -/
theorem hmTuple_isWeak {hU : IsOpen U} (E : HmEig hμ hU) (x₀ : M) {s : ℝ} (hs : 0 < s)
    (g : HmL2 μ U) (J : ℕ) {B : Set (𝔼 n)} (hB : B ⊆ chartΩ (n := n) x₀ U) :
    IsWeakTuple (chartA x₀) (fun y ↦ √(chartGram x₀ y).det) B J
      (fun j ↦ ⇑(E.u s j g) ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm)
      (fun j ↦ hmChartGrad x₀ (E.w hU s j g)) := by
  have hspec : ∀ j, HasWeakGradOn (chartΩ (n := n) x₀ U)
        (⇑(E.u s j g) ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) (hmChartGrad x₀ (E.w hU s j g)) ∧
      MemLpLoc (chartΩ (n := n) x₀ U) 2
        (⇑(E.u s j g) ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) := fun j ↦ by
    have := hmChartGrad_spec hU x₀ (E.w hU s j g) (u := ⇑(E.u s j g))
      (by rw [E.iota_w hs])
    exact ⟨this.1, this.2.1⟩
  refine ⟨fun j _ ↦ hm_hasWeakGradOn_mono (hspec j).1 hB, fun j _ ψ hψ ↦ ?_⟩
  have hψ' := hψ.mono hB
  have hFloc : MemLpLoc (chartΩ (n := n) x₀ U) 2
      ((fun z ↦ ⇑(E.u s j g) z - ⇑(E.u s (j + 1) g) z) ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) :=
    fun K hK hc ↦ ((hspec j).2 K hK hc).sub ((hspec (j + 1)).2 K hK hc)
  have := hmChart_res_explicit hU x₀ (E.u s j g - E.u s (j + 1) g)
    (u := ⇑(E.u s j g)) (F := fun z ↦ ⇑(E.u s j g) z - ⇑(E.u s (j + 1) g) z)
    (by rw [E.res_u_sub hs]) (Lp.coeFn_sub _ _).symm hFloc ψ hψ'
  refine this.trans ?_
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [Function.comp]
  ring

end RicciGeometry
