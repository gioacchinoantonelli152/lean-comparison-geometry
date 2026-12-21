module

public import RicciGeometry.Heat.LiYauIdentity
public import RicciGeometry.Heat.LiYauAlgebra
public import RicciGeometry.Analysis.ChengYauLocalCore

/-!
# The Li-Yau estimate at a maximum point

`liYauF n u ε α t x = (t - ε) (|∇ log u|² - α ∂ₜ log u)(t, x)`.  At a point `(t₀, x₀)`, `ε < t₀`, where
a cutoff `φ` (`C²` at `x₀`, `0 < φ ≤ 1`, `|∇φ|² ≤ C₁ φ / R²`, `Δφ ≥ -C₄ / R²`) satisfies
* (space) `z ↦ φ z · F(t₀, z)` has a local maximum at `x₀`,
* (time) `s ↦ φ(x₀) · F(s, x₀)` is maximal at `t₀` on `(ε, t₀]`,

`φ(x₀) F(t₀, x₀) ≤ n α² / 2 + liYauAlgConst n α C₁ C₄ · S / R²` for every `S ≥ t₀ - ε`.
The first-order conditions, the second-order condition and the one-sided time condition feed
`li_yau_max_point_algebra`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [hRB : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

include hRB in
variable (n) in
/-- The Li-Yau auxiliary function `F(t, x) = (t - ε)(|∇ log u|² - α ∂ₜ log u)(t, x)`. -/
def liYauF (u : ℝ → M → ℝ) (ε α : ℝ) (t : ℝ) (x : M) : ℝ :=
  (t - ε) * (‖rgrad (E := 𝔼 n) (fun y ↦ Real.log (u t y)) x‖ ^ 2 -
    α * deriv (fun s ↦ Real.log (u s x)) t)

/-- **Li-Yau at a maximum point.** See the module docstring. -/
theorem li_yau_at_max (hn : 0 < n) (hRic : RicciGE n M 0) {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry u) (Ioi 0 ×ˢ univ))
    (hpos : ∀ t x, 0 < t → 0 < u t x)
    (hheat : ∀ t x, 0 < t → HasDerivAt (fun s ↦ u s x) (rlap (𝔼 n) (u t) x) t)
    {α C₁ C₄ R ε t₀ S : ℝ} (hα : 1 < α) (hR : 0 < R) (hC₁ : 0 ≤ C₁) (hC₄ : 0 ≤ C₄)
    (ht₀ : 0 < t₀) (hεt : ε < t₀) (hS : t₀ - ε ≤ S) (x₀ : M)
    {φ : M → ℝ} (hφ : CMDiffAt 2 φ x₀) (hφpos : 0 < φ x₀) (hφ1 : φ x₀ ≤ 1)
    (hgφ : ‖rgrad (E := 𝔼 n) φ x₀‖ ^ 2 ≤ C₁ * φ x₀ / R ^ 2)
    (hΔφ : -(C₄ / R ^ 2) ≤ rlap (𝔼 n) φ x₀)
    (hspace : IsLocalMax (fun z ↦ φ z * liYauF n u ε α t₀ z) x₀)
    (htime : ∀ s ∈ Ioc ε t₀, φ x₀ * liYauF n u ε α s x₀ ≤ φ x₀ * liYauF n u ε α t₀ x₀) :
    φ x₀ * liYauF n u ε α t₀ x₀ ≤
      n * α ^ 2 / 2 + liYauAlgConst n α C₁ C₄ * S / R ^ 2 := by
  obtain ⟨Ft, hFt, hdiff⟩ := li_yau_diff_ineq (ε := ε) (α := α) hn hRic hu hpos hheat ht₀ hεt x₀
  have hFC2 : CMDiffAt 2 (liYauF n u ε α t₀) x₀ := contMDiffAt_liYauF (ε := ε) (α := α) hu hpos ht₀ x₀
  -- time condition
  have hFt0 : 0 ≤ Ft := by
    have h1 : HasDerivAt (fun τ ↦ φ x₀ * liYauF n u ε α τ x₀) (φ x₀ * Ft) t₀ := hFt.const_mul _
    have h2 := nonneg_of_hasDerivAt_of_isMaxOn_Ioc hεt h1 htime
    exact (mul_nonneg_iff_of_pos_left hφpos).1 h2
  -- space conditions
  have hprod : CMDiffAt 2 (fun z ↦ φ z * liYauF n u ε α t₀ z) x₀ := hφ.mul hFC2
  have hg0 : rgrad (E := 𝔼 n) (fun z ↦ φ z * liYauF n u ε α t₀ z) x₀ = 0 :=
    rgrad_eq_zero_of_isLocalMax (hprod.mdifferentiableAt two_ne_zero) hspace
  have hgm := rgrad_mul (hφ.mdifferentiableAt two_ne_zero) (hFC2.mdifferentiableAt two_ne_zero)
  rw [hgm] at hg0
  have hlap0 := rlap_nonpos_of_isLocalMax hprod hspace
  rw [rlap_mul hφ hFC2] at hlap0
  set gf := rgrad (E := 𝔼 n) (fun y ↦ Real.log (u t₀ y)) x₀ with hgf
  set gφ := rgrad (E := 𝔼 n) φ x₀ with hgφdef
  set gF := rgrad (E := 𝔼 n) (liYauF n u ε α t₀) x₀ with hgFdef
  have e1 : φ x₀ * ⟪gf, gF⟫ + liYauF n u ε α t₀ x₀ * ⟪gf, gφ⟫ = 0 := by
    have := congrArg (fun v ↦ ⟪gf, v⟫) hg0
    simpa [inner_add_right, real_inner_smul_right] using this
  have e2 : φ x₀ * ⟪gφ, gF⟫ + liYauF n u ε α t₀ x₀ * ⟪gφ, gφ⟫ = 0 := by
    have := congrArg (fun v ↦ ⟪gφ, v⟫) hg0
    simpa [inner_add_right, real_inner_smul_right] using this
  have hCS : ⟪gf, gφ⟫ ^ 2 ≤ ‖gf‖ ^ 2 * ‖gφ‖ ^ 2 := by
    have := real_inner_mul_inner_self_le gf gφ
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    nlinarith [this]
  have hlap' : φ x₀ * rlap (𝔼 n) (liYauF n u ε α t₀) x₀ + 2 * ⟪gφ, gF⟫ +
      liYauF n u ε α t₀ x₀ * rlap (𝔼 n) φ x₀ ≤ 0 := by linarith
  have hgg : ⟪gφ, gφ⟫ = ‖gφ‖ ^ 2 := real_inner_self_eq_norm_sq _
  rw [hgg] at e2
  exact li_yau_max_point_algebra hn hα hR hC₁ hC₄ (sub_pos.2 hεt) hS hφpos hφ1
    (sq_nonneg _) rfl e1 e2 hlap' hFt0 hdiff hCS hgφ hΔφ

end RicciGeometry
