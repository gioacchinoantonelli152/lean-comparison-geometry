module

public import RicciGeometry.HeatMinimal.ComparisonLimits

/-!
# Comparison theorem for the Dirichlet heat kernel

`hmHeatKer_le_of_solution_of_markov`: let `U` be open with compact closure, `W ⊇ closure U` open,
`y ∈ U`, and `h ≥ 0` smooth on `W × (0,∞)`, solving the heat equation on `W`, with
`∫ h(·, t) φ → φ(y)` as `t → 0⁺` for every test function `φ` on `U`. Then
`p_U(x, y, t) ≤ h(x, t)` for `x ∈ U`, `t > 0`.

The Markov facts `p_U ≥ 0` and `∫_U p_U(x, y, t) dx ≤ 1` enter as the explicit hypotheses
`hpnn`, `hpmass`; `hmHeatKer_le_of_solution` discharges them.

Proof: cut `h` off outside a neighbourhood of `closure U` (`f = ζ h`, equal to `h` near
`closure U`); `Φ(s) = ∫_U p(z, x, t - s) f(z, s) dz` is monotone on `(0, t)` (`hmCmp_monotone`, Kato plus
pairing), `p(x, y, t) = p(y, x, t) ≤ Φ(t/2)` (`hmCmp_lower`) and `Φ(t/2) ≤ f(x, t) = h(x, t)`
(`hmCmp_upper`).

`[ConnectedSpace M]` is assumed (as for `hmKato` and `hmPairing`, as ruled by the author);
`[SigmaCompactSpace M]` is needed for `hmHeatKer` to be defined.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Manifold Bundle Filter Metric Function
open scoped ENNReal NNReal Manifold ContDiff RealInnerProductSpace Topology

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
  [ConnectedSpace M] [SigmaCompactSpace M]

/-- **Comparison theorem**, with the Markov facts of the Dirichlet kernel as explicit
hypotheses: the Dirichlet heat kernel of `U` lies below every nonnegative smooth solution of the heat
equation near `closure U` whose initial value at `y` is `δ_y` (tested on `U`). -/
theorem hmHeatKer_le_of_solution_of_markov (hμ : IsRiemannianVolume n M μ) {U : Set M}
    (hU : IsOpen U) (hUc : IsCompact (closure U)) {W : Set M}
    (hW : IsOpen W) (hUW : closure U ⊆ W) {y : M} (hy : y ∈ U) {h : M → ℝ → ℝ}
    (hsm : ContMDiffOn (𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ ↦ h q.1 q.2)
      (W ×ˢ Ioi 0))
    (hnn : ∀ x ∈ W, ∀ t, 0 < t → 0 ≤ h x t)
    (hheat : ∀ x ∈ W, ∀ t, 0 < t →
      HasDerivAt (fun s ↦ h x s) (rlap (𝔼 n) (fun z ↦ h z t) x) t)
    (hinit : ∀ φ, IsTestFnOn (𝔼 n) U φ →
      Tendsto (fun t ↦ ∫ x, h x t * φ x ∂μ) (𝓝[>] 0) (𝓝 (φ y)))
    (hpnn : ∀ x y t, 0 ≤ hmHeatKer hμ U x y t)
    (hpmass : ∀ y t, 0 < t → ∫ x in U, hmHeatKer hμ U x y t ∂μ ≤ 1) :
    ∀ x ∈ U, ∀ t, 0 < t → hmHeatKer hμ U x y t ≤ h x t := by
  intro x hx t ht
  set E := hmEigOf hμ hU hUc
  rw [hmHeatKer_eq hUc E] at hpnn hpmass ⊢
  obtain ⟨ζ, hζs, -, hζW, hζ01, W₁, hW₁o, hUW₁, hζ1⟩ :=
    exists_cutoff_manifold (E := 𝔼 n) hUc hW hUW
  set f : M → ℝ → ℝ := fun z s ↦ ζ z * h z s with hfdef
  have hf : ContMDiffOn (𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ ↦ f q.1 q.2)
      (univ ×ˢ Ioi 0) := hmCmp_cutoff_smooth hW hsm hζs hζW
  have hf0 : ∀ z s, 0 < s → 0 ≤ f z s := fun z s hs ↦ by
    by_cases hz : z ∈ W
    · exact mul_nonneg (hζ01 z).1 (hnn z hz s hs)
    · have : ζ z = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦ hz (hζW h')
      simp [f, this]
  have hfU : ∀ z ∈ W₁, ∀ s, f z s = h z s := fun z hz s ↦ by simp [f, hζ1 z hz]
  have hheatf : ∀ z ∈ U, ∀ s, 0 < s →
      HasDerivAt (fun σ ↦ f z σ) (rlap (𝔼 n) (fun w ↦ f w s) z) s := by
    intro z hz s hs
    have hzW₁ : z ∈ W₁ := hUW₁ (subset_closure hz)
    have hzW : z ∈ W := hUW (subset_closure hz)
    have e1 : (fun σ ↦ f z σ) = fun σ ↦ h z σ := funext fun σ ↦ hfU z hzW₁ σ
    have hloc : (fun w ↦ h w s) =ᶠ[𝓝 z] fun w ↦ f w s := by
      filter_upwards [hW₁o.mem_nhds hzW₁] with w hw using (hfU w hw s).symm
    have hsm2 : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 (fun w ↦ f w s) z :=
      ((hmCmp_slice hf hs) z).of_le (by simp)
    rw [e1, ← rlap_congr hsm2 hloc]
    exact hheat z hzW s hs
  have hinitf : ∀ φ, IsTestFnOn (𝔼 n) U φ →
      Tendsto (fun s ↦ ∫ z, f z s * φ z ∂μ) (𝓝[>] 0) (𝓝 (φ y)) := by
    intro φ hφ
    refine (hinit φ hφ).congr fun s ↦ integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    show h z s * φ z = f z s * φ z
    by_cases hz : z ∈ U
    · rw [hfU z (hUW₁ (subset_closure hz)) s]
    · have : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦ hz (hφ.2.2 h')
      simp [this]
  have hnnx : ∀ w σ, 0 ≤ hmHeatKerE E w x σ := fun w σ ↦ hpnn w x σ
  have hmono := hmCmp_monotone E hUc hnnx hf hf0 hheatf t
  have hs₁ : t / 2 ∈ Ioo 0 t := ⟨by linarith, by linarith⟩
  have hlow := hmCmp_lower E hUc hx hy ht hnnx hf hf0 hinitf hmono hs₁
  have hup := hmCmp_upper E hUc hx ht hnnx (fun σ hσ ↦ hpmass x σ hσ) hf hf0 hmono hs₁
  rw [hmHeatKerE_symm E x y t, ← hfU x (hUW₁ (subset_closure hx)) t]
  exact hlow.trans hup

end RicciGeometry
