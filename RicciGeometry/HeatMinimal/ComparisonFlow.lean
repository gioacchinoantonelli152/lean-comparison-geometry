module

public import RicciGeometry.HeatMinimal.ComparisonAux
public import RicciGeometry.HeatMinimal.ComparisonKer

/-!
# Comparison theorem: monotonicity of the duality pairing

`hmCmp_monotone`: for eigendata `E` of a precompact open `U`, `x ∈ M` with `p = hmHeatKerE E ≥ 0`, and
`f ≥ 0` smooth on `M × (0,∞)` solving the heat equation on `U`, the function
`s ↦ ∫_U p(z, x, t - s) f(z, s) dz` is monotone on `(0, t)`.

Proof: it equals `F(s) = ⟪k^{t-s}_x, [f(·,s)]⟫_{L²(U)}`; both curves are differentiable in `L²(U)`
(`hmCmp_hmKer_hasDerivAt`, `hmCmp_hasDerivAt_Lp` with `hmCmp_taylor`), and
`F'(s) = ⟪p, Δf⟫ - ⟪Δp, f⟫ ≥ 0` by `hmCmp_key`.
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
  {hμ : IsRiemannianVolume n M μ} {U : Set M} {hU : IsOpen U}
  [ConnectedSpace M] [SigmaCompactSpace M]

/-- **Monotonicity of the duality pairing** `s ↦ ∫_U p(z, x, t - s) f(z, s) dz` on `(0, t)`. -/
theorem hmCmp_monotone (E : HmEig hμ hU) (hUc : IsCompact (closure U)) {x : M}
    (hnn : ∀ w σ, 0 ≤ hmHeatKerE E w x σ) {f : M → ℝ → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ ↦ f q.1 q.2)
      (univ ×ˢ Ioi 0))
    (hf0 : ∀ z s, 0 < s → 0 ≤ f z s)
    (hheat : ∀ z ∈ U, ∀ s, 0 < s →
      HasDerivAt (fun σ ↦ f z σ) (rlap (𝔼 n) (fun w ↦ f w s) z) s)
    (t : ℝ) :
    MonotoneOn (fun s ↦ ∫ z in U, hmHeatKerE E z x (t - s) * f z s ∂μ) (Ioo 0 t) := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hUf : μ U < ⊤ := (measure_mono subset_closure).trans_lt hUc.measure_lt_top
  have : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.2 hUf.ne
  have hUm := hU.measurableSet
  have hsl : ∀ s, 0 < s → ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (fun z ↦ f z s) :=
    fun s hs ↦ hmCmp_slice hf hs
  have hDc := hmCmp_timeDeriv_continuousOn hf
  have hDs : ∀ s, 0 < s → Continuous (fun z ↦ deriv (fun σ ↦ f z σ) s) := fun s hs ↦ by
    have hc : Continuous (fun z : M ↦ (z, s)) := by fun_prop
    exact continuousOn_univ.1 (hDc.comp hc.continuousOn fun z _ ↦ ⟨trivial, hs⟩)
  have hm1 : ∀ s, 0 < s → MemLp (fun z ↦ f z s) 2 (μ.restrict U) := fun s hs ↦
    hmCmp_memLp hU hUc (hsl s hs).continuous.continuousOn
  have hm2 : ∀ s, 0 < s → MemLp (fun z ↦ deriv (fun σ ↦ f z σ) s) 2 (μ.restrict U) :=
    fun s hs ↦ hmCmp_memLp hU hUc (hDs s hs).continuousOn
  set G : ℝ → HmL2 μ U := fun s ↦ hmCmpL2 μ U (fun z ↦ f z s) with hGdef
  set G' : ℝ → HmL2 μ U := fun s ↦ hmCmpL2 μ U (fun z ↦ deriv (fun σ ↦ f z σ) s) with hG'def
  have hGd : ∀ s, 0 < s → HasDerivAt G (G' s) s := by
    intro s hs
    refine hmCmp_hasDerivAt_Lp (g := fun σ z ↦ f z σ) ?_ (hmCmpL2_ae (hm2 s hs)) fun ε hε ↦ ?_
    · filter_upwards [Ioi_mem_nhds hs] with σ hσ using hmCmpL2_ae (hm1 σ hσ)
    · filter_upwards [hmCmp_taylor hUc subset_closure hDc
        (fun z hz σ hσ ↦ (hheat z hz σ hσ).differentiableAt) hs hε] with δ hδ
      filter_upwards [ae_restrict_mem hUm] with z hz using hδ z hz
  set F : ℝ → ℝ := fun s ↦ ⟪hmKer E (t - s) x, G s⟫ with hFdef
  have hFeq : ∀ s ∈ Ioo 0 t, F s = ∫ z in U, hmHeatKerE E z x (t - s) * f z s ∂μ := by
    intro s hs
    simp only [hFdef]
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmHeatKerE_ae E (sub_pos.2 hs.2) x, hmCmpL2_ae (hm1 s hs.1)] with z h1 h2
    rw [real_inner_eq_mul, ← h1, hGdef, h2]
  have hFd : ∀ s ∈ Ioo 0 t, HasDerivAt F (⟪hmKer E (t - s) x, G' s⟫ +
      ⟪-(hmSGd E.b E.hl 1 ((t - s) / 2) (hmKer E ((t - s) / 2) x)), G s⟫) s := by
    intro s hs
    have hk := (hmCmp_hmKer_hasDerivAt E x (sub_pos.2 hs.2)).comp_const_sub t s
    exact hk.inner ℝ (hGd s hs.1)
  have hFd0 : ∀ s ∈ Ioo 0 t, 0 ≤ ⟪hmKer E (t - s) x, G' s⟫ +
      ⟪-(hmSGd E.b E.hl 1 ((t - s) / 2) (hmKer E ((t - s) / 2) x)), G s⟫ := by
    intro s hs
    have hτ : 0 < t - s := sub_pos.2 hs.2
    rw [inner_neg_left, ← sub_eq_add_neg, sub_nonneg, L2.inner_def, L2.inner_def]
    have e1 : ∫ a, ⟪(hmSGd E.b E.hl 1 ((t - s) / 2) (hmKer E ((t - s) / 2) x)) a, (G s) a⟫
        ∂μ.restrict U =
        ∫ z in U, f z s * rlap (𝔼 n) (fun w ↦ hmHeatKerE E w x (t - s)) z ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hmCmp_deriv_ae E x hτ, hmCmpL2_ae (hm1 s hs.1)] with z h1 h2
      rw [real_inner_eq_mul, h1, hGdef, h2, mul_comm]
    have e2 : ∫ a, ⟪(hmKer E (t - s) x) a, (G' s) a⟫ ∂μ.restrict U =
        ∫ z in U, hmHeatKerE E z x (t - s) * rlap (𝔼 n) (fun w ↦ f w s) z ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hmHeatKerE_ae E hτ x, hmCmpL2_ae (hm2 s hs.1), ae_restrict_mem hUm]
        with z h1 h2 hz
      rw [real_inner_eq_mul, ← h1, hG'def, h2, (hheat z hz s hs.1).deriv]
    rw [e1, e2]
    obtain ⟨hb, hgf, hΔf⟩ := hmCmp_bounds hμ hUc (hsl s hs.1)
    exact hmCmp_key E x hτ hUf hnn (hsl s hs.1) (fun z ↦ hf0 z s hs.1) hb hgf hΔf
  have hmono : MonotoneOn F (Ioo 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 t) ?_ ?_ ?_
    · exact fun s hs ↦ (hFd s hs).continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      exact fun s hs ↦ (hFd s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro s hs
      rw [(hFd s hs).deriv]
      exact hFd0 s hs
  intro a ha b hb hab
  dsimp only
  rw [← hFeq a ha, ← hFeq b hb]
  exact hmono ha hb hab

end RicciGeometry
