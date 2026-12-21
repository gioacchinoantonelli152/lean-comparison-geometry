module

public import IntermediateCurvature.Analysis.Liouville

/-!
# Flows of gradients of functions with constant Laplacian

M-level substitute (lead decision 5.2 of 2026-11-25) for the Liouville measure on the unit
tangent bundle in the proof of Colding's estimate (37) (lecture notes, p. 131). The conical
function `h` of Proposition 18.8 has constant Laplacian `Δh = 2n`; its gradient flow therefore
expands the volume at the exact rate `e^{2nt}`. This generalizes the source's Liouville theorem
(`IntermediateCurvature.IsGradFlow.measure_image_eq`, `Δw = 0`).

For a global flow `Φ` of `V = a ∇w` and `Δw = c` on a set `U`:

* `flow_integral_setIntegral_weight_swap`: Fubini for `∫_x ∫_{τ ∈ s} a(τ) H(Φ_τ x)`;
* `flow_inner_rgrad_comp'`: `⟪∇(ψ ∘ Φ_τ), V⟫(x) = ⟪∇ψ, V⟫(Φ_τ x)`;
* `flow_integral_inner_comp_eq`: Green's step, `∫ ⟪∇ψ, V⟫ ∘ Φ_τ = −a c ∫ ψ ∘ Φ_τ`;
* **`flow_integral_comp_eq_exp`**: `∫ ψ ∘ Φ_t = e^{−act} ∫ ψ` for `t ≥ 0` (FTC for
  `σ ↦ e^{acσ} ψ(Φ_σ x)` and Fubini; no ODE uniqueness needed);
* **`flow_measure_image_eq_exp`**: `μ(Φ_t S) = e^{act} μ(S)` if `Φ_τ S ⊆ U` for `τ ∈ [0, t]`;
* **`flow_lintegral_comp_eq_exp`**: `e^{act} ∫⁻_S g ∘ Φ_t = ∫⁻_{Φ_t S} g`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

section Fubini

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [MeasurableSpace M]
  [OpensMeasurableSpace M]
  {V : Π x : M, TangentSpace 𝓘(ℝ, E) x} {Φ : ℝ → M → M}

/-- Fubini for `∫_x ∫_{τ ∈ s} a(τ) H(Φ_τ x)` with `a` continuous, `H` continuous and compactly
supported and `s` bounded. -/
theorem flow_integral_setIntegral_weight_swap (hΦ : IsFlow V Φ) {μ : Measure M}
    [IsFiniteMeasureOnCompacts μ] {a : ℝ → ℝ} (ha : Continuous a) {H : M → ℝ}
    (hc : Continuous H) (hcs : HasCompactSupport H) {s : Set ℝ} (hs : MeasurableSet s) {R : ℝ}
    (hsR : ∀ τ ∈ s, |τ| ≤ R) :
    ∫ x, (∫ τ in s, a τ * H (Φ τ x)) ∂μ = ∫ τ in s, a τ * ∫ x, H (Φ τ x) ∂μ := by
  set F : M → ℝ → ℝ := fun x τ ↦ plateau R τ * a τ * H (Φ τ x) with hF
  have hFc : Continuous (uncurry F) :=
    (((continuous_plateau R).comp continuous_snd).mul (ha.comp continuous_snd)).mul
      (hc.comp (hΦ.continuous.comp (continuous_snd.prodMk continuous_fst)))
  have hFs : HasCompactSupport (uncurry F) := by
    refine HasCompactSupport.intro
      (K := (fun p : ℝ × M ↦ (Φ (-p.1) p.2, p.1)) '' (Icc (-(R + 1)) (R + 1) ×ˢ tsupport H))
      ((isCompact_Icc.prod hcs).image ?_) ?_
    · exact (hΦ.continuous.comp ((continuous_neg.comp continuous_fst).prodMk
        continuous_snd)).prodMk continuous_fst
    · intro p hp
      by_contra hne
      have h1 : plateau R p.2 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
      have h2 : H (Φ p.2 p.1) ≠ 0 := right_ne_zero_of_mul hne
      have h3 : |p.2| < R + 1 := by
        by_contra hh; exact h1 (plateau_eq_zero (not_lt.mp hh))
      apply hp
      refine ⟨(p.2, Φ p.2 p.1), ⟨⟨?_, ?_⟩, subset_tsupport _ h2⟩, ?_⟩
      · linarith [neg_abs_le p.2]
      · linarith [le_abs_self p.2]
      · simp [hΦ.neg_apply]
  calc ∫ x, (∫ τ in s, a τ * H (Φ τ x)) ∂μ = ∫ x, (∫ τ in s, F x τ) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        refine setIntegral_congr_fun hs fun τ hτ ↦ ?_
        simp [hF, plateau_eq_one (hsR τ hτ)]
    _ = ∫ τ in s, (∫ x, F x τ ∂μ) := integral_integral_swap_of_hasCompactSupport hFc hFs
    _ = ∫ τ in s, a τ * ∫ x, H (Φ τ x) ∂μ := by
        refine setIntegral_congr_fun hs fun τ hτ ↦ ?_
        simp only [hF, plateau_eq_one (hsR τ hτ), one_mul]
        rw [integral_const_mul]

end Fubini

section Flow

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  {w : M → ℝ} {V : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} {Φ : ℝ → M → M}

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- `⟪∇(ψ ∘ Φ_τ), V⟫(x) = ⟪∇ψ, V⟫(Φ_τ x)`: both are `d/ds ψ(Φ_s x)` at `s = τ`. -/
theorem flow_inner_rgrad_comp' (hΦ : IsFlow V Φ) {ψ : M → ℝ} (hψ : CMDiff ∞ ψ) (τ : ℝ)
    (x : M) :
    ⟪rgrad (E := 𝔼 n) (fun z ↦ ψ (Φ τ z)) x, V x⟫ =
      ⟪rgrad (E := 𝔼 n) ψ (Φ τ x), V (Φ τ x)⟫ := by
  have hψτ : CMDiff ∞ (fun z ↦ ψ (Φ τ z)) := hψ.comp (hΦ.contMDiff_apply τ)
  have h1 : HasDerivAt (fun s ↦ ψ (Φ s x))
      ⟪rgrad (E := 𝔼 n) ψ (Φ τ x), V (Φ τ x)⟫ τ :=
    hΦ.hasDerivAt_comp ((hψ _).mdifferentiableAt (by simp))
  have h2 := hΦ.hasDerivAt_comp (f := fun z ↦ ψ (Φ τ z)) (t := 0) (x := x)
    ((hψτ _).mdifferentiableAt (by simp))
  rw [hΦ.zero] at h2
  have e : (fun s ↦ ψ (Φ τ (Φ s x))) = fun s ↦ ψ (Φ (τ + s) x) :=
    funext fun s ↦ by rw [hΦ.add]
  have h3 : HasDerivAt (fun s ↦ ψ (Φ (τ + s) x))
      ⟪rgrad (E := 𝔼 n) ψ (Φ τ x), V (Φ τ x)⟫ 0 :=
    HasDerivAt.comp_const_add τ 0 (by simpa using h1)
  rw [e] at h2
  exact h2.unique h3

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **Green step**: if `V = a ∇w`, `Δw = c` on `U ⊇ Φ_{-τ}(supp ψ)`, then
`∫ ⟪∇ψ, V⟫ ∘ Φ_τ dμ = −a c ∫ ψ ∘ Φ_τ dμ`. -/
theorem flow_integral_inner_comp_eq [SigmaCompactSpace M] (hΦ : IsFlow V Φ)
    (hμ : IsRiemannianVolume n M μ) {a : ℝ} (hV : ∀ y, V y = a • rgrad (E := 𝔼 n) w y) (hw : CMDiff ∞ w)
    {U : Set M} {c : ℝ} (hlap : ∀ y ∈ U, rlap (𝔼 n) w y = c) {ψ : M → ℝ} (hψ : CMDiff ∞ ψ)
    (hψc : HasCompactSupport ψ) {τ : ℝ} (hsupp : Φ (-τ) '' tsupport ψ ⊆ U) :
    ∫ x, ⟪rgrad (E := 𝔼 n) ψ (Φ τ x), V (Φ τ x)⟫ ∂μ = -(a * c) * ∫ x, ψ (Φ τ x) ∂μ := by
  have hψτ : CMDiff ∞ (fun z ↦ ψ (Φ τ z)) := hψ.comp (hΦ.contMDiff_apply τ)
  have hK : IsCompact (Φ (-τ) '' tsupport ψ) :=
    IsCompact.image hψc (hΦ.contMDiff_apply (-τ)).continuous
  have hout : ∀ z ∉ Φ (-τ) '' tsupport ψ, ψ (Φ τ z) = 0 := fun z hz ↦ by
    by_contra hne; exact hz ⟨Φ τ z, subset_tsupport _ hne, hΦ.neg_apply τ z⟩
  have hG := integral_mul_rlap hμ (f := fun z ↦ ψ (Φ τ z)) (h := w) (hψτ.of_le (by simp))
    (hw.of_le (by simp)) hK hout
  have h0 : ∫ z, ψ (Φ τ z) * rlap (𝔼 n) w z ∂μ = c * ∫ z, ψ (Φ τ z) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ Φ (-τ) '' tsupport ψ
    · simp only [hlap z (hsupp hz), mul_comm]
    · simp [hout z hz]
  have h1 : ∫ x, ⟪rgrad (E := 𝔼 n) (fun z ↦ ψ (Φ τ z)) x, rgrad (E := 𝔼 n) w x⟫ ∂μ =
      -(c * ∫ z, ψ (Φ τ z) ∂μ) := by
    rw [← h0, hG, neg_neg]
  calc ∫ x, ⟪rgrad (E := 𝔼 n) ψ (Φ τ x), V (Φ τ x)⟫ ∂μ
      = ∫ x, a * ⟪rgrad (E := 𝔼 n) (fun z ↦ ψ (Φ τ z)) x, rgrad (E := 𝔼 n) w x⟫ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only
        rw [← flow_inner_rgrad_comp' hΦ hψ τ x, hV, real_inner_smul_right]
    _ = -(a * c) * ∫ x, ψ (Φ τ x) ∂μ := by
        rw [integral_const_mul, h1]; ring

/-- **Integral form**: if `V = a ∇w` and `Δw = c` on `U` with `Φ_{-τ}(supp ψ) ⊆ U` for
`τ ∈ [0, t]`, `t ≥ 0`, then `∫ ψ ∘ Φ_t dμ = e^{−act} ∫ ψ dμ`. -/
theorem flow_integral_comp_eq_exp [SigmaCompactSpace M] (hΦ : IsFlow V Φ)
    (hμ : IsRiemannianVolume n M μ) {a : ℝ} (hV : ∀ y, V y = a • rgrad (E := 𝔼 n) w y) (hw : CMDiff ∞ w)
    {U : Set M} {c : ℝ} (hlap : ∀ y ∈ U, rlap (𝔼 n) w y = c) {ψ : M → ℝ} (hψ : CMDiff ∞ ψ)
    (hψc : HasCompactSupport ψ) {t : ℝ} (ht : 0 ≤ t)
    (hsupp : ∀ τ ∈ Icc 0 t, Φ (-τ) '' tsupport ψ ⊆ U) :
    ∫ x, ψ (Φ t x) ∂μ = Real.exp (-(a * c) * t) * ∫ x, ψ x ∂μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set k := a * c with hk
  set h : M → ℝ := fun z ↦ ⟪rgrad (E := 𝔼 n) ψ z, V z⟫ with hh
  have hh' : h = fun z ↦ a * ⟪rgrad (E := 𝔼 n) ψ z, rgrad (E := 𝔼 n) w z⟫ := by
    funext z; simp only [hh, hV, real_inner_smul_right]
  have hhc : Continuous h := by
    rw [hh']; exact continuous_const.mul (PDE.continuous_inner_rgrad hψ hw)
  set H : M → ℝ := fun z ↦ k * ψ z + h z with hH
  have hHc : Continuous H := (continuous_const.mul hψ.continuous).add hhc
  have hHs : HasCompactSupport H := HasCompactSupport.intro hψc fun z hz ↦ by
    simp only [hH, hh, PDE.rgrad_eq_zero_of_notMem_tsupport (E := 𝔼 n) hz, inner_zero_left,
      image_eq_zero_of_notMem_tsupport hz, mul_zero, add_zero]
  have hftc : ∀ x, Real.exp (k * t) * ψ (Φ t x) - ψ x =
      ∫ σ in (0 : ℝ)..t, Real.exp (k * σ) * H (Φ σ x) := by
    intro x
    have hd : ∀ σ, HasDerivAt (fun s ↦ Real.exp (k * s) * ψ (Φ s x))
        (Real.exp (k * σ) * H (Φ σ x)) σ := by
      intro σ
      have h1 := hΦ.hasDerivAt_comp (f := ψ) (t := σ) (x := x)
        ((hψ _).mdifferentiableAt (by simp))
      have h2 : HasDerivAt (fun s ↦ Real.exp (k * s)) (Real.exp (k * σ) * k) σ := by
        simpa using ((hasDerivAt_id σ).const_mul k).exp
      convert h2.mul h1 using 1
      simp only [hH, hh]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ ↦ hd σ)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (hHc.comp (hΦ.contMDiff_curve x).continuous)).intervalIntegrable _ _)]
    simp [hΦ.zero]
  have hintH : ∀ σ, Integrable (fun x ↦ H (Φ σ x)) μ := fun σ ↦
    (hHc.comp (hΦ.contMDiff_apply σ).continuous).integrable_of_hasCompactSupport
      (hHs.comp_homeomorph (hΦ.toHomeomorph σ))
  have hintψ : ∀ σ, Integrable (fun x ↦ ψ (Φ σ x)) μ := fun σ ↦
    (hψ.continuous.comp (hΦ.contMDiff_apply σ).continuous).integrable_of_hasCompactSupport
      (hψc.comp_homeomorph (hΦ.toHomeomorph σ))
  have hinth : ∀ σ, Integrable (fun x ↦ h (Φ σ x)) μ := fun σ ↦ by
    have := (hintH σ).sub ((hintψ σ).const_mul k)
    refine this.congr (Eventually.of_forall fun x ↦ ?_)
    simp only [hH, Pi.sub_apply]; ring
  have hzero : ∀ σ ∈ Ioc 0 t, ∫ x, H (Φ σ x) ∂μ = 0 := by
    intro σ hσ
    have hg := flow_integral_inner_comp_eq hΦ hμ hV hw hlap hψ hψc (hsupp σ ⟨hσ.1.le, hσ.2⟩)
    simp only [hH]
    rw [integral_add ((hintψ σ).const_mul k) (hinth σ), integral_const_mul]
    simp only [hh]
    rw [hg]; ring
  have hint2 : Integrable ψ μ := hψ.continuous.integrable_of_hasCompactSupport hψc
  have key : ∫ x, (Real.exp (k * t) * ψ (Φ t x) - ψ x) ∂μ = 0 := by
    simp_rw [hftc, intervalIntegral.integral_of_le ht]
    rw [flow_integral_setIntegral_weight_swap hΦ (a := fun σ ↦ Real.exp (k * σ))
      (by fun_prop) hHc hHs measurableSet_Ioc (R := |t|)
      fun τ hτ ↦ by
        rw [abs_le]; constructor <;> linarith [neg_abs_le t, le_abs_self t, hτ.1, hτ.2]]
    exact setIntegral_eq_zero_of_forall_eq_zero fun σ hσ ↦ by
      rw [hzero σ hσ, mul_zero]
  rw [integral_sub ((hintψ t).const_mul _) hint2, integral_const_mul, sub_eq_zero] at key
  rw [← key, ← mul_assoc, ← Real.exp_add]
  simp

/-- **Measure form**: if `V = a ∇w`, `Δw = c` on the open set `U`, `t ≥ 0` and `Φ_τ S ⊆ U` for
`τ ∈ [0, t]`, then `μ(Φ_t S) = e^{act} μ(S)`. -/
theorem flow_measure_image_eq_exp [SigmaCompactSpace M] (hΦ : IsFlow V Φ)
    (hμ : IsRiemannianVolume n M μ) {a : ℝ} (hV : ∀ y, V y = a • rgrad (E := 𝔼 n) w y) (hw : CMDiff ∞ w)
    {U : Set M} (hU : IsOpen U) {c : ℝ} (hlap : ∀ y ∈ U, rlap (𝔼 n) w y = c) {t : ℝ}
    (ht : 0 ≤ t) {S : Set M} (hS : MeasurableSet S) (hSU : ∀ τ ∈ Icc 0 t, Φ τ '' S ⊆ U) :
    μ (Φ t '' S) = ENNReal.ofReal (Real.exp (a * c * t)) * μ S := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set W : Set M := {z | ∀ τ ∈ Icc 0 t, Φ τ z ∈ U} with hW
  have hWo : IsOpen W := by
    refine isOpen_iff_mem_nhds.2 fun z hz ↦ ?_
    exact isCompact_Icc.eventually_forall_of_forall_eventually fun τ hτ ↦
      (hU.preimage (hΦ.continuous.comp continuous_swap)).mem_nhds (hz τ hτ)
  have hSW : S ⊆ W := fun z hz τ hτ ↦ hSU τ hτ ⟨z, hz, rfl⟩
  have hmeas : ∀ s, Measurable (Φ s) := fun s ↦ (hΦ.contMDiff_apply s).continuous.measurable
  -- the reversed flow
  have hΨ : IsFlow (fun y ↦ -V y) (fun s ↦ Φ (-s)) := hΦ.neg
  have hVΨ : ∀ y, -V y = (-a) • rgrad (E := 𝔼 n) w y := fun y ↦ by rw [hV, neg_smul]
  set ν := μ.map (Φ (-t)) with hνdef
  have hν : ∀ E, MeasurableSet E → ν E = μ (Φ t '' E) := fun E hE ↦ by
    rw [hνdef, Measure.map_apply (hmeas _) hE]
    congr 1
    ext z
    constructor
    · intro hz; exact ⟨Φ (-t) z, hz, hΦ.apply_neg t z⟩
    · rintro ⟨y, hy, rfl⟩; show Φ (-t) (Φ t y) ∈ E; rwa [hΦ.neg_apply]
  have : IsFiniteMeasureOnCompacts ν := ⟨fun K hK ↦ by
    rw [hν K hK.measurableSet]
    exact (hK.image (hΦ.contMDiff_apply t).continuous).measure_lt_top⟩
  set e := ENNReal.ofReal (Real.exp (a * c * t)) with he
  have : IsFiniteMeasureOnCompacts (e • μ) := ⟨fun K hK ↦ by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top⟩
  have hres : ν.restrict W = (e • μ).restrict W :=
    restrict_eq_of_integral_contMDiff_eq (n := n) hWo fun g hg hgc hgW ↦ by
      rw [hνdef, integral_map (hmeas _).aemeasurable hg.continuous.aestronglyMeasurable,
        integral_smul_measure, he, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
      have := flow_integral_comp_eq_exp hΨ hμ hVΨ hw hlap hg hgc ht fun τ hτ ↦ by
        rintro _ ⟨z, hz, rfl⟩
        simp only [neg_neg]
        exact hgW hz τ hτ
      rw [this]
      congr 2
      ring
  rw [← hν S hS, ← Measure.restrict_eq_self ν hSW, hres, Measure.restrict_eq_self _ hSW,
    smul_apply, smul_eq_mul]

/-- **Change of variables**: under the hypotheses of `flow_measure_image_eq_exp`,
`e^{act} ∫⁻_S g ∘ Φ_t dμ = ∫⁻_{Φ_t S} g dμ`. -/
theorem flow_lintegral_comp_eq_exp [SigmaCompactSpace M] (hΦ : IsFlow V Φ)
    (hμ : IsRiemannianVolume n M μ) {a : ℝ} (hV : ∀ y, V y = a • rgrad (E := 𝔼 n) w y) (hw : CMDiff ∞ w)
    {U : Set M} (hU : IsOpen U) {c : ℝ} (hlap : ∀ y ∈ U, rlap (𝔼 n) w y = c) {t : ℝ}
    (ht : 0 ≤ t) {S : Set M} (hS : MeasurableSet S) (hSU : ∀ τ ∈ Icc 0 t, Φ τ '' S ⊆ U)
    {g : M → ℝ≥0∞} (hg : Measurable g) :
    ENNReal.ofReal (Real.exp (a * c * t)) * ∫⁻ x in S, g (Φ t x) ∂μ =
      ∫⁻ z in Φ t '' S, g z ∂μ := by
  have hmeas : Measurable (Φ t) := (hΦ.contMDiff_apply t).continuous.measurable
  have hmap : ENNReal.ofReal (Real.exp (a * c * t)) • (μ.restrict S).map (Φ t) =
      μ.restrict (Φ t '' S) := by
    ext E hE
    rw [smul_apply, smul_eq_mul, Measure.map_apply hmeas hE,
      Measure.restrict_apply (hmeas hE), Measure.restrict_apply hE, ← image_preimage_inter]
    refine (flow_measure_image_eq_exp hΦ hμ hV hw hU hlap ht ((hmeas hE).inter hS)
      fun τ hτ ↦ ?_).symm
    exact (image_mono inter_subset_right).trans (hSU τ hτ)
  rw [← hmap, lintegral_smul_measure, lintegral_map hg hmeas, smul_eq_mul]

end Flow

end RicciGeometry
