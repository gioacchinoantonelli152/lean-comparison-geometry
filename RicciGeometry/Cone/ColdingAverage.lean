module

public import RicciGeometry.Cone.ColdingTrajectory

/-!
# Choosing a good flow line by averaging (Liouville for `Δw = c ≥ 0`)

M-level replacement of the Liouville-measure step in Colding's estimate (37) (lecture notes,
p. 131; lead decision 5.2 of 2026-11-25). Let `Φ` be the gradient flow of a smooth `w` with
`Δw = c ≥ 0` on an open set `U ⊇ K`, `K` closed. For starting points in a set `S`, the
integral along the flow line, stopped when it first leaves `K`, of a function `g` is on average
controlled by `∫_K g`: the flow expands volume (`flow_lintegral_comp_eq_exp`), so

`∫_S ∫_0^{T₀} 1[c_x([0, t]) ⊆ K] g(Φ_t x) dt dμ(x) ≤ T₀ ∫_K g`.

* `exists_good_flow_start`: if `μ(S) ≥ c₀` and `T₀ ∫_K g < κ c₀`, some `x ∈ S` has
  `∫_0^T g(Φ_s x) ds ≤ κ` for every `T ≤ T₀` such that `Φ_s x ∈ K` for `s ∈ [0, T]`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  {w : M → ℝ} {Φ : ℝ → M → M} {μ : Measure M}

/-- The pairs `(x, t)` whose flow line stays in `K` up to time `t` (for `t ∈ [0, T₀]`). -/
def flowStaySet (Φ : ℝ → M → M) (K : Set M) (T₀ : ℝ) : Set (M × ℝ) :=
  {q | ∀ τ ∈ Icc 0 T₀, Φ (min τ q.2) q.1 ∈ K}

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] in
theorem isClosed_flowStaySet (hΦ : IsGradFlow (n := n) w Φ) {K : Set M} (hK : IsClosed K)
    (T₀ : ℝ) : IsClosed (flowStaySet Φ K T₀) := by
  have : flowStaySet Φ K T₀ = ⋂ τ ∈ Icc 0 T₀, {q : M × ℝ | Φ (min τ q.2) q.1 ∈ K} := by
    ext q; simp [flowStaySet]
  rw [this]
  refine isClosed_biInter fun τ _ ↦ hK.preimage ?_
  exact hΦ.continuous.comp ((continuous_const.min continuous_snd).prodMk continuous_fst)

/-- **Averaging along flow lines.** -/
theorem exists_good_flow_start (hμ : IsRiemannianVolume n M μ) [SFinite μ]
    (hΦ : IsGradFlow (n := n) w Φ) (hw : CMDiff ∞ w) {U : Set M} (hU : IsOpen U) {c : ℝ}
    (hc : 0 ≤ c) (hlap : ∀ y ∈ U, rlap (𝔼 n) w y = c) {K : Set M} (hK : IsClosed K)
    (hKU : K ⊆ U) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) {S : Set M} (hS : MeasurableSet S)
    {g : M → ℝ≥0∞} (hg : Measurable g) {κ c₀ B : ℝ} (hc₀ : ENNReal.ofReal c₀ ≤ μ S)
    (hB : ∫⁻ y in K, g y ∂μ ≤ ENNReal.ofReal B) (hB0 : 0 ≤ B) (hκ0 : 0 ≤ κ)
    (hκ : T₀ * B < κ * c₀) :
    ∃ x ∈ S, ∀ T ∈ Icc 0 T₀, (∀ s ∈ Icc 0 T, Φ s x ∈ K) →
      ∫⁻ s in Icc 0 T, g (Φ s x) ≤ ENNReal.ofReal κ := by
  set E := flowStaySet Φ K T₀ with hE
  have hEc : IsClosed E := isClosed_flowStaySet hΦ hK T₀
  set F : M → ℝ → ℝ≥0∞ := fun x t ↦ E.indicator (fun q : M × ℝ ↦ g (Φ q.2 q.1)) (x, t) with hF
  have hFm : Measurable (uncurry F) := by
    have : uncurry F = E.indicator (fun q : M × ℝ ↦ g (Φ q.2 q.1)) := by
      funext q; rfl
    rw [this]
    exact (hg.comp (hΦ.continuous.comp (continuous_snd.prodMk continuous_fst)).measurable).indicator
      hEc.measurableSet
  set I : M → ℝ≥0∞ := fun x ↦ ∫⁻ t in Icc 0 T₀, F x t with hI
  -- the integral along a stopped flow line is bounded by `I`
  have hstop : ∀ x, ∀ T ∈ Icc 0 T₀, (∀ s ∈ Icc 0 T, Φ s x ∈ K) →
      ∫⁻ s in Icc 0 T, g (Φ s x) ≤ I x := by
    intro x T hT hK'
    calc ∫⁻ s in Icc 0 T, g (Φ s x) = ∫⁻ s in Icc 0 T, F x s := by
          refine setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
          have hmem : (x, s) ∈ E := fun τ hτ ↦ hK' _
            ⟨le_min hτ.1 hs.1, (min_le_right _ _).trans hs.2⟩
          simp only [hF, indicator_of_mem hmem]
      _ ≤ ∫⁻ s in Icc 0 T₀, F x s := lintegral_mono_set (Icc_subset_Icc le_rfl hT.2)
  -- the average of `I` over `S`
  have havg : ∫⁻ x in S, I x ∂μ ≤ ENNReal.ofReal (T₀ * B) := by
    have hswap : ∫⁻ x in S, I x ∂μ = ∫⁻ t in Icc 0 T₀, ∫⁻ x in S, F x t ∂μ := by
      simp only [hI]
      exact lintegral_lintegral_swap (hFm.comp_aemeasurable
        (measurable_id.aemeasurable))
    rw [hswap]
    have hslice : ∀ t ∈ Icc 0 T₀, ∫⁻ x in S, F x t ∂μ ≤ ENNReal.ofReal B := by
      intro t ht
      set Et : Set M := {x | (x, t) ∈ E} with hEt
      have hEtc : IsClosed Et := hEc.preimage (continuous_id.prodMk continuous_const)
      have h1 : ∫⁻ x in S, F x t ∂μ = ∫⁻ x in S ∩ Et, g (Φ t x) ∂μ := by
        have : (fun x ↦ F x t) = Et.indicator (fun x ↦ g (Φ t x)) := by
          funext x
          by_cases hx : x ∈ Et
          · simp only [hF, indicator_of_mem hx, indicator_of_mem (show (x, t) ∈ E from hx)]
          · simp only [hF, indicator_of_notMem hx,
              indicator_of_notMem (show (x, t) ∉ E from hx)]
        rw [this, lintegral_indicator hEtc.measurableSet, Measure.restrict_restrict
          hEtc.measurableSet, inter_comm]
      have hSU : ∀ τ ∈ Icc 0 t, Φ τ '' (S ∩ Et) ⊆ U := by
        rintro τ hτ _ ⟨z, hz, rfl⟩
        have := hz.2 τ ⟨hτ.1, hτ.2.trans ht.2⟩
        rw [min_eq_left hτ.2] at this
        exact hKU this
      have hSK : Φ t '' (S ∩ Et) ⊆ K := by
        rintro _ ⟨z, hz, rfl⟩
        have := hz.2 t ht
        rwa [min_self] at this
      have hV : ∀ y, rgrad (E := 𝔼 n) w y = (1 : ℝ) • rgrad (E := 𝔼 n) w y := fun y ↦
        (one_smul ℝ _).symm
      have hcv := flow_lintegral_comp_eq_exp hΦ hμ hV hw hU hlap ht.1
        (hS.inter hEtc.measurableSet) hSU hg
      have hexp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (1 * c * t)) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by have := ht.1; positivity))
      rw [h1]
      calc ∫⁻ x in S ∩ Et, g (Φ t x) ∂μ
          ≤ ENNReal.ofReal (Real.exp (1 * c * t)) * ∫⁻ x in S ∩ Et, g (Φ t x) ∂μ :=
            le_mul_of_one_le_left (zero_le) hexp
        _ = ∫⁻ z in Φ t '' (S ∩ Et), g z ∂μ := hcv
        _ ≤ ∫⁻ z in K, g z ∂μ := lintegral_mono_set hSK
        _ ≤ ENNReal.ofReal B := hB
    calc ∫⁻ t in Icc 0 T₀, ∫⁻ x in S, F x t ∂μ
        ≤ ∫⁻ _ in Icc 0 T₀, ENNReal.ofReal B := setLIntegral_mono' measurableSet_Icc hslice
      _ = ENNReal.ofReal (T₀ * B) := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero, mul_comm,
          ← ENNReal.ofReal_mul hT₀]
  -- some point of `S` is good
  by_contra hbad
  push Not at hbad
  have hlt : ∀ x ∈ S, ENNReal.ofReal κ < I x := by
    intro x hx
    obtain ⟨T, hT, hK', hlt⟩ := hbad x hx
    exact hlt.trans_le (hstop x T hT hK')
  have hpos : 0 < κ * c₀ := lt_of_le_of_lt (mul_nonneg hT₀ hB0) hκ
  have h1 : ENNReal.ofReal (κ * c₀) ≤ ∫⁻ x in S, I x ∂μ := by
    calc ENNReal.ofReal (κ * c₀) = ENNReal.ofReal κ * ENNReal.ofReal c₀ :=
          ENNReal.ofReal_mul hκ0
      _ ≤ ENNReal.ofReal κ * μ S := by gcongr
      _ = ∫⁻ _ in S, ENNReal.ofReal κ ∂μ := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in S, I x ∂μ := setLIntegral_mono' hS fun x hx ↦ (hlt x hx).le
  have h2 := h1.trans havg
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg hT₀ hB0)] at h2
  linarith

end RicciGeometry
