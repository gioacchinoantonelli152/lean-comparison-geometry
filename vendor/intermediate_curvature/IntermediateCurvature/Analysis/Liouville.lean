module

public import IntermediateCurvature.Analysis.GradFlow
public import IntermediateCurvature.PDE.Sobolev
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Liouville: gradient flows of harmonic functions preserve volume

Let `Φ` be the global gradient flow of a smooth
function `w` (`IsGradFlow w Φ`) on a σ-compact Riemannian manifold with Riemannian volume `μ`,
and let `Δw = 0` on a set `U`.

* `IsGradFlow.inner_rgrad_comp`: `⟪∇(ψ ∘ Φ_τ), ∇w⟫(x) = ⟪∇ψ, ∇w⟫(Φ_τ x)` (both sides are the
  derivative of `s ↦ ψ(Φ_s x)` at `τ`);
* `IsGradFlow.integral_inner_comp_eq_zero`: `∫ ⟪∇ψ, ∇w⟫ ∘ Φ_τ dμ = 0` when
  `Φ_{-τ}(supp ψ) ⊆ U` (Green's identity, `integral_mul_rlap`);
* **`IsGradFlow.integral_comp_eq`**: `∫ ψ ∘ Φ_t dμ = ∫ ψ dμ` for smooth compactly supported `ψ`
  with `Φ_{-τ}(supp ψ) ⊆ U` for `τ ∈ [0, t]` (fundamental theorem of calculus in `τ` and Fubini
  for compactly supported continuous functions; no determinants);
* `restrict_eq_of_integral_contMDiff_eq`: two measures, finite on compacts, with the same
  integrals of all smooth test functions supported in an open `W` agree on `W` (Radon–Nikodym
  densities with respect to the sum and Mathlib's `IsOpen.ae_eq_zero_of_integral_contMDiff_smul_eq_zero`);
* **`IsGradFlow.measure_image_eq`**: `μ(Φ_t S) = μ(S)` if `Φ_τ S ⊆ U` for `τ ∈ [0, t]`
  (`U` open);
* **`IsGradFlow.lintegral_comp_eq`**: the corresponding change of variables
  `∫⁻_S g ∘ Φ_t dμ = ∫⁻_{Φ_t S} g dμ`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

section Ext

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Two measures, finite on compact sets, with the same integrals of all smooth compactly
supported functions supported in an open set `W`, agree on `W`. -/
theorem restrict_eq_of_integral_contMDiff_eq {ν₁ ν₂ : Measure M} [IsFiniteMeasureOnCompacts ν₁]
    [IsFiniteMeasureOnCompacts ν₂] {W : Set M} (hW : IsOpen W)
    (h : ∀ g : M → ℝ, CMDiff ∞ g → HasCompactSupport g → tsupport g ⊆ W →
      ∫ x, g x ∂ν₁ = ∫ x, g x ∂ν₂) :
    ν₁.restrict W = ν₂.restrict W := by
  have := ChartedSpace.locallyCompactSpace (𝔼 n) M
  set ρ := ν₁ + ν₂ with hρ
  have hac₁ : ν₁ ≪ ρ :=
    (Measure.AbsolutelyContinuous.add_left_iff.mp Measure.AbsolutelyContinuous.rfl).1
  have hac₂ : ν₂ ≪ ρ :=
    (Measure.AbsolutelyContinuous.add_left_iff.mp Measure.AbsolutelyContinuous.rfl).2
  have hρa : ∀ s, ρ s = ν₁ s + ν₂ s := fun s ↦ by simp only [hρ, FunLike.coe_add, Pi.add_apply]
  have : IsFiniteMeasureOnCompacts ρ := ⟨fun K hK ↦ by
    rw [hρa]; exact ENNReal.add_lt_top.2 ⟨hK.measure_lt_top, hK.measure_lt_top⟩⟩
  have hloc : ∀ ν : Measure M, (∀ s, ν s ≤ ρ s) →
      LocallyIntegrable (fun x ↦ (ν.rnDeriv ρ x).toReal) ρ := by
    intro ν hν x
    obtain ⟨s, hs, hsρ⟩ := ρ.finiteAt_nhds x
    refine ⟨s, hs, integrable_toReal_of_lintegral_ne_top
      (Measure.measurable_rnDeriv _ _).aemeasurable ?_⟩
    exact ((Measure.setLIntegral_rnDeriv_le s).trans_lt ((hν s).trans_lt hsρ)).ne
  have hl₁ := hloc ν₁ fun s ↦ by rw [hρa]; exact le_self_add
  have hl₂ := hloc ν₂ fun s ↦ by rw [hρa]; exact le_add_self
  have hae : ∀ᵐ x ∂ρ, x ∈ W →
      (ν₁.rnDeriv ρ x).toReal - (ν₂.rnDeriv ρ x).toReal = 0 := by
    refine IsOpen.ae_eq_zero_of_integral_contMDiff_smul_eq_zero 𝓘(ℝ, 𝔼 n) hW
      ((hl₁.sub hl₂).locallyIntegrableOn W) fun g hg hgc hgW ↦ ?_
    simp only [smul_sub]
    rw [integral_sub (hl₁.integrable_smul_left_of_hasCompactSupport hg.continuous hgc)
      (hl₂.integrable_smul_left_of_hasCompactSupport hg.continuous hgc), sub_eq_zero]
    simp only [smul_eq_mul, mul_comm (g _)]
    rw [integral_toReal_rnDeriv_mul hac₁, integral_toReal_rnDeriv_mul hac₂]
    exact h g hg hgc hgW
  ext E hE
  have hEW := hE.inter (IsOpen.measurableSet hW)
  rw [Measure.restrict_apply hE, Measure.restrict_apply hE, ← Measure.setLIntegral_rnDeriv' hac₁ hEW,
    ← Measure.setLIntegral_rnDeriv' hac₂ hEW]
  refine setLIntegral_congr_fun_ae hEW ?_
  filter_upwards [hae, Measure.rnDeriv_lt_top ν₁ ρ, Measure.rnDeriv_lt_top ν₂ ρ] with x hx h1 h2 hxs
  exact (ENNReal.toReal_eq_toReal_iff' h1.ne h2.ne).1 (sub_eq_zero.1 (hx hxs.2))

end Ext

section Fubini

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [MeasurableSpace M]
  [OpensMeasurableSpace M]
  {V : Π x : M, TangentSpace 𝓘(ℝ, E) x} {Φ : ℝ → M → M}

/-- A continuous plateau function: `1` on `[-R, R]`, `0` outside `(-(R+1), R+1)`. -/
def plateau (R τ : ℝ) : ℝ := max 0 (min 1 (R + 1 - |τ|))

theorem continuous_plateau (R : ℝ) : Continuous (plateau R) := by
  unfold plateau; fun_prop

theorem plateau_eq_one {R τ : ℝ} (h : |τ| ≤ R) : plateau R τ = 1 := by
  unfold plateau; rw [min_eq_left (by linarith)]; norm_num

theorem plateau_eq_zero {R τ : ℝ} (h : R + 1 ≤ |τ|) : plateau R τ = 0 := by
  unfold plateau; rw [min_eq_right (by linarith)]; exact max_eq_left (by linarith)

/-- Fubini for `∫_x ∫_{τ ∈ s} h(Φ_τ x)` with `h` continuous and compactly supported and `s`
bounded: if each slice `∫_x h(Φ_τ x)` vanishes for `τ ∈ s`, so does the double integral. -/
theorem IsFlow.integral_setIntegral_comp_eq_zero (hΦ : IsFlow V Φ) {μ : Measure M}
    [IsFiniteMeasureOnCompacts μ] {h : M → ℝ} (hc : Continuous h) (hcs : HasCompactSupport h)
    {s : Set ℝ} (hs : MeasurableSet s) {R : ℝ} (hsR : ∀ τ ∈ s, |τ| ≤ R)
    (hzero : ∀ τ ∈ s, ∫ x, h (Φ τ x) ∂μ = 0) :
    ∫ x, (∫ τ in s, h (Φ τ x)) ∂μ = 0 := by
  set F : M → ℝ → ℝ := fun x τ ↦ plateau R τ * h (Φ τ x) with hF
  have hFc : Continuous (uncurry F) :=
    ((continuous_plateau R).comp continuous_snd).mul
      (hc.comp (hΦ.continuous.comp (continuous_snd.prodMk continuous_fst)))
  have hFs : HasCompactSupport (uncurry F) := by
    refine HasCompactSupport.intro
      (K := (fun p : ℝ × M ↦ (Φ (-p.1) p.2, p.1)) '' (Icc (-(R + 1)) (R + 1) ×ˢ tsupport h))
      ((isCompact_Icc.prod hcs).image ?_) ?_
    · exact (hΦ.continuous.comp ((continuous_neg.comp continuous_fst).prodMk continuous_snd)).prodMk
        continuous_fst
    · intro p hp
      by_contra hne
      have h1 : plateau R p.2 ≠ 0 := left_ne_zero_of_mul hne
      have h2 : h (Φ p.2 p.1) ≠ 0 := right_ne_zero_of_mul hne
      have h3 : |p.2| < R + 1 := by
        by_contra hh; exact h1 (plateau_eq_zero (not_lt.mp hh))
      apply hp
      refine ⟨(p.2, Φ p.2 p.1), ⟨⟨?_, ?_⟩, subset_tsupport _ h2⟩, ?_⟩
      · linarith [neg_abs_le p.2]
      · linarith [le_abs_self p.2]
      · simp [hΦ.neg_apply]
  calc ∫ x, (∫ τ in s, h (Φ τ x)) ∂μ = ∫ x, (∫ τ in s, F x τ) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        refine setIntegral_congr_fun hs fun τ hτ ↦ ?_
        simp [hF, plateau_eq_one (hsR τ hτ)]
    _ = ∫ τ in s, (∫ x, F x τ ∂μ) := integral_integral_swap_of_hasCompactSupport hFc hFs
    _ = 0 := setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ by
        simp only [hF]; rw [integral_const_mul, hzero τ hτ, mul_zero]

end Fubini

section Liouville

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  {w : M → ℝ} {Φ : ℝ → M → M}

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- `⟪∇(ψ ∘ Φ_τ), ∇w⟫(x) = ⟪∇ψ, ∇w⟫(Φ_τ x)`: both are `d/ds ψ(Φ_s x)` at `s = τ`. -/
theorem IsGradFlow.inner_rgrad_comp (hΦ : IsGradFlow (n := n) w Φ) {ψ : M → ℝ}
    (hψ : CMDiff ∞ ψ) (τ : ℝ) (x : M) :
    ⟪rgrad (E := 𝔼 n) (fun z ↦ ψ (Φ τ z)) x, rgrad (E := 𝔼 n) w x⟫ =
      ⟪rgrad (E := 𝔼 n) ψ (Φ τ x), rgrad (E := 𝔼 n) w (Φ τ x)⟫ := by
  have hψτ : CMDiff ∞ (fun z ↦ ψ (Φ τ z)) := hψ.comp (hΦ.contMDiff_apply τ)
  have h1 : HasDerivAt (fun s ↦ ψ (Φ s x))
      ⟪rgrad (E := 𝔼 n) ψ (Φ τ x), rgrad (E := 𝔼 n) w (Φ τ x)⟫ τ :=
    hΦ.hasDerivAt_comp ((hψ _).mdifferentiableAt (by simp))
  have h2 := hΦ.hasDerivAt_comp (f := fun z ↦ ψ (Φ τ z)) (t := 0) (x := x)
    ((hψτ _).mdifferentiableAt (by simp))
  rw [hΦ.zero] at h2
  have e : (fun s ↦ ψ (Φ τ (Φ s x))) = fun s ↦ ψ (Φ (τ + s) x) :=
    funext fun s ↦ by rw [hΦ.add]
  have h3 : HasDerivAt (fun s ↦ ψ (Φ (τ + s) x))
      ⟪rgrad (E := 𝔼 n) ψ (Φ τ x), rgrad (E := 𝔼 n) w (Φ τ x)⟫ 0 :=
    HasDerivAt.comp_const_add τ 0 (by simpa using h1)
  rw [e] at h2
  exact h2.unique h3

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **Green step**: if `Δw = 0` on `U ⊇ Φ_{-τ}(supp ψ)`, then `∫ ⟪∇ψ, ∇w⟫ ∘ Φ_τ dμ = 0`. -/
theorem IsGradFlow.integral_inner_comp_eq_zero [SigmaCompactSpace M]
    (hμ : IsRiemannianVolume n M μ) (hΦ : IsGradFlow (n := n) w Φ) (hw : CMDiff ∞ w)
    {U : Set M} (harm : ∀ y ∈ U, rlap (𝔼 n) w y = 0) {ψ : M → ℝ} (hψ : CMDiff ∞ ψ)
    (hψc : HasCompactSupport ψ) {τ : ℝ} (hsupp : Φ (-τ) '' tsupport ψ ⊆ U) :
    ∫ x, ⟪rgrad (E := 𝔼 n) ψ (Φ τ x), rgrad (E := 𝔼 n) w (Φ τ x)⟫ ∂μ = 0 := by
  have hψτ : CMDiff ∞ (fun z ↦ ψ (Φ τ z)) := hψ.comp (hΦ.contMDiff_apply τ)
  have hK : IsCompact (Φ (-τ) '' tsupport ψ) :=
    IsCompact.image hψc (hΦ.contMDiff_apply (-τ)).continuous
  have hout : ∀ z ∉ Φ (-τ) '' tsupport ψ, ψ (Φ τ z) = 0 := fun z hz ↦ by
    by_contra hne; exact hz ⟨Φ τ z, subset_tsupport _ hne, hΦ.neg_apply τ z⟩
  have hG := integral_mul_rlap hμ (f := fun z ↦ ψ (Φ τ z)) (h := w) (hψτ.of_le (by simp))
    (hw.of_le (by simp)) hK hout
  have h0 : ∫ z, ψ (Φ τ z) * rlap (𝔼 n) w z ∂μ = 0 := by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ Φ (-τ) '' tsupport ψ
    · simp [harm z (hsupp hz)]
    · simp [hout z hz]
  have h1 := neg_eq_zero.mp (hG.symm.trans h0)
  rw [← h1]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ (hΦ.inner_rgrad_comp hψ τ x).symm)

/-- **Liouville, integral form** (Fl3): the gradient flow of `w` preserves integrals of smooth
compactly supported functions `ψ` as long as `Φ_{-τ}(supp ψ)` stays in the region where
`Δw = 0`, for `τ` between `0` and `t`. -/
theorem IsGradFlow.integral_comp_eq [SigmaCompactSpace M] (hμ : IsRiemannianVolume n M μ)
    (hΦ : IsGradFlow (n := n) w Φ) (hw : CMDiff ∞ w) {U : Set M}
    (harm : ∀ y ∈ U, rlap (𝔼 n) w y = 0) {ψ : M → ℝ} (hψ : CMDiff ∞ ψ)
    (hψc : HasCompactSupport ψ) {t : ℝ} (hsupp : ∀ τ ∈ uIcc 0 t, Φ (-τ) '' tsupport ψ ⊆ U) :
    ∫ x, ψ (Φ t x) ∂μ = ∫ x, ψ x ∂μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set h : M → ℝ := fun z ↦ ⟪rgrad (E := 𝔼 n) ψ z, rgrad (E := 𝔼 n) w z⟫ with hh
  have hc : Continuous h := PDE.continuous_inner_rgrad hψ hw
  have hcs : HasCompactSupport h := HasCompactSupport.intro hψc fun z hz ↦ by
    simp only [hh, PDE.rgrad_eq_zero_of_notMem_tsupport (E := 𝔼 n) hz, inner_zero_left]
  have hzero : ∀ τ ∈ uIcc 0 t, ∫ x, h (Φ τ x) ∂μ = 0 := fun τ hτ ↦
    hΦ.integral_inner_comp_eq_zero hμ hw harm hψ hψc (hsupp τ hτ)
  have hftc : ∀ x, ψ (Φ t x) - ψ x = ∫ τ in (0 : ℝ)..t, h (Φ τ x) := by
    intro x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ ψ (Φ s x))
      (fun τ _ ↦ hΦ.hasDerivAt_comp ((hψ _).mdifferentiableAt (by simp)))
      ((hc.comp (hΦ.contMDiff_curve x).continuous).intervalIntegrable _ _), hΦ.zero]
  have hint1 : Integrable (fun x ↦ ψ (Φ t x)) μ :=
    (hψ.continuous.comp (hΦ.contMDiff_apply t).continuous).integrable_of_hasCompactSupport
      (hψc.comp_homeomorph (hΦ.toHomeomorph t))
  have hint2 : Integrable ψ μ := hψ.continuous.integrable_of_hasCompactSupport hψc
  rw [← sub_eq_zero, ← integral_sub hint1 hint2]
  simp_rw [hftc]
  rcases le_total 0 t with ht | ht
  · simp_rw [intervalIntegral.integral_of_le ht]
    exact hΦ.integral_setIntegral_comp_eq_zero hc hcs measurableSet_Ioc (R := |t|)
      (fun τ hτ ↦ by
        rw [abs_le]; constructor <;> linarith [neg_abs_le t, le_abs_self t, hτ.1, hτ.2])
      fun τ hτ ↦ hzero τ (mem_uIcc.2 (Or.inl ⟨hτ.1.le, hτ.2⟩))
  · simp_rw [intervalIntegral.integral_of_ge ht, integral_neg]
    rw [neg_eq_zero]
    exact hΦ.integral_setIntegral_comp_eq_zero hc hcs measurableSet_Ioc (R := |t|)
      (fun τ hτ ↦ by
        rw [abs_le]; constructor <;> linarith [neg_abs_le t, le_abs_self t, hτ.1, hτ.2])
      fun τ hτ ↦ hzero τ (mem_uIcc.2 (Or.inr ⟨hτ.1.le, hτ.2⟩))

/-- **Liouville, measure form** (Fl3): if `Δw = 0` on the open set `U` and `Φ_τ S ⊆ U` for all
`τ` between `0` and `t`, then `μ(Φ_t S) = μ(S)`. -/
theorem IsGradFlow.measure_image_eq [SigmaCompactSpace M] (hμ : IsRiemannianVolume n M μ)
    (hΦ : IsGradFlow (n := n) w Φ) (hw : CMDiff ∞ w) {U : Set M} (hU : IsOpen U)
    (harm : ∀ y ∈ U, rlap (𝔼 n) w y = 0) {t : ℝ} {S : Set M} (hS : MeasurableSet S)
    (hSU : ∀ τ ∈ uIcc 0 t, Φ τ '' S ⊆ U) : μ (Φ t '' S) = μ S := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set W : Set M := {z | ∀ τ ∈ uIcc 0 t, Φ τ z ∈ U} with hW
  have hWo : IsOpen W := by
    refine isOpen_iff_mem_nhds.2 fun z hz ↦ ?_
    exact isCompact_uIcc.eventually_forall_of_forall_eventually fun τ hτ ↦
      (hU.preimage (hΦ.continuous.comp continuous_swap)).mem_nhds (hz τ hτ)
  have hSW : S ⊆ W := fun z hz τ hτ ↦ hSU τ hτ ⟨z, hz, rfl⟩
  have hmeas : ∀ s, Measurable (Φ s) := fun s ↦ (hΦ.contMDiff_apply s).continuous.measurable
  set ν := μ.map (Φ (-t)) with hνdef
  have hν : ∀ E, MeasurableSet E → ν E = μ (Φ t '' E) := fun E hE ↦ by
    rw [hνdef, Measure.map_apply (hmeas _) hE]
    congr 1
    ext z
    constructor
    · intro hz; exact ⟨Φ (-t) z, hz, hΦ.apply_neg t z⟩
    · rintro ⟨y, hy, rfl⟩; show Φ (-t) (Φ t y) ∈ E; rwa [hΦ.neg_apply]
  have : IsFiniteMeasureOnCompacts ν := ⟨fun K hK ↦ by
    rw [hν K hK.measurableSet]; exact (hK.image (hΦ.contMDiff_apply t).continuous).measure_lt_top⟩
  have hres : ν.restrict W = μ.restrict W :=
    restrict_eq_of_integral_contMDiff_eq (n := n) hWo fun g hg hgc hgW ↦ by
      rw [hνdef, integral_map (hmeas _).aemeasurable hg.continuous.aestronglyMeasurable]
      refine hΦ.integral_comp_eq hμ hw harm hg hgc fun τ hτ ↦ ?_
      rintro _ ⟨z, hz, rfl⟩
      have hτ' : -τ ∈ uIcc 0 t := by
        rw [mem_uIcc] at hτ ⊢
        rcases hτ with h | h
        · exact Or.inr ⟨by linarith [h.2], by linarith [h.1]⟩
        · exact Or.inl ⟨by linarith [h.2], by linarith [h.1]⟩
      exact hgW hz (-τ) hτ'
  rw [← hν S hS, ← Measure.restrict_eq_self ν hSW, hres, Measure.restrict_eq_self μ hSW]

/-- **Liouville, change of variables** (Fl3): under the hypotheses of
`IsGradFlow.measure_image_eq`, `∫⁻_S g ∘ Φ_t dμ = ∫⁻_{Φ_t S} g dμ`. -/
theorem IsGradFlow.lintegral_comp_eq [SigmaCompactSpace M] (hμ : IsRiemannianVolume n M μ)
    (hΦ : IsGradFlow (n := n) w Φ) (hw : CMDiff ∞ w) {U : Set M} (hU : IsOpen U)
    (harm : ∀ y ∈ U, rlap (𝔼 n) w y = 0) {t : ℝ} {S : Set M} (hS : MeasurableSet S)
    (hSU : ∀ τ ∈ uIcc 0 t, Φ τ '' S ⊆ U) {g : M → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in S, g (Φ t x) ∂μ = ∫⁻ z in Φ t '' S, g z ∂μ := by
  have hmeas : Measurable (Φ t) := (hΦ.contMDiff_apply t).continuous.measurable
  have hmap : (μ.restrict S).map (Φ t) = μ.restrict (Φ t '' S) := by
    ext E hE
    rw [Measure.map_apply hmeas hE, Measure.restrict_apply (hmeas hE), Measure.restrict_apply hE,
      ← image_preimage_inter]
    refine (hΦ.measure_image_eq hμ hw hU harm ((hmeas hE).inter hS) fun τ hτ ↦ ?_).symm
    exact (image_mono inter_subset_right).trans (hSU τ hτ)
  rw [← hmap, lintegral_map hg hmeas]

end Liouville

end IntermediateCurvature
