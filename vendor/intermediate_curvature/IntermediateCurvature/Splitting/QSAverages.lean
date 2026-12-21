module

public import IntermediateCurvature.Splitting.QSSetup
public import IntermediateCurvature.Splitting.QSSample

/-!
# Averaged instance bounds of the QS assembly

With `QSSetup q u ũ K ρ₁`,
`Φ_w = qsFlow ũ w`, `A_w = Φ_w(-|w|)` (so that `Φ_w(|w|) ∘ A_w = id`) and
`D(B) = ∫_B splitDefect1 u t`:

* `lintegral_cosLaw_inst_le`: the cosine-law instance `(A_{w₀} x, A_{w₁} y, w)` averaged over
  `S₁ × S₂ ⊆ B_ρ(q)²` is bounded by
  `(2 · 2R' |w| c R' (μ S₁ + μ S₂) t⁻¹ + 2 |w|² μ S₁) · D(B_{ρ₁}(q))`
  (Liouville for both flows, then `lintegral_cosLawErr_le_split`);
* `lintegral_flowGram_inst_le`: the one-variable instance `|ũᵇ(Φ_w(|w|) (A_{w₁} z)) - ũᵇ(A_{w₁} z) - wᵦ|`
  averaged over `S ⊆ B_ρ(q)` is bounded by `|w| · D(B_{ρ₁}(q))` (Liouville).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Images under a flow are preimages under the reverse flow. -/
theorem IsFlow.image_eq_preimage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {V : Π x : M, TangentSpace 𝓘(ℝ, E) x} {Φ : ℝ → M → M} (hΦ : IsFlow V Φ) (s : ℝ)
    (S : Set M) : Φ s '' S = Φ (-s) ⁻¹' S := by
  ext z; constructor
  · rintro ⟨y, hy, rfl⟩; show Φ (-s) (Φ s y) ∈ S; rwa [hΦ.neg_apply]
  · intro hz; exact ⟨Φ (-s) z, hz, hΦ.apply_neg s z⟩

/-- Continuity of the cosine-law error in both points. -/
theorem continuous_cosLawErr {M : Type*} [EMetricSpace M] [ConnectedSpace M] {w : M → ℝ}
    (hw : Continuous w) {Φ : ℝ → M → M} {S : ℝ} (hΦ : Continuous (Φ S)) :
    Continuous fun p : M × M ↦ cosLawErr w Φ S p.1 p.2 := by
  have hd : ∀ f g : M × M → M, Continuous f → Continuous g →
      Continuous fun p ↦ (edist (f p) (g p)).toReal := fun f g hf hg ↦
    ENNReal.continuousOn_toReal.comp_continuous (hf.edist hg)
      fun p ↦ edist_ne_top_of_connectedSpace _ _
  refine ENNReal.continuous_ofReal.comp (continuous_abs.comp ?_)
  refine (((hd _ _ continuous_fst (hΦ.comp continuous_snd)).pow 2).sub
    ((hd _ _ continuous_fst continuous_snd).pow 2)).sub ?_ |>.sub continuous_const
  exact continuous_const.mul ((hw.comp continuous_snd).sub (hw.comp continuous_fst))

theorem continuous_cosLawErr_comp {M : Type*} [EMetricSpace M] [ConnectedSpace M] {w : M → ℝ}
    (hw : Continuous w) {Φ : ℝ → M → M} {S : ℝ} (hΦ : Continuous (Φ S)) {A B : M → M}
    (hA : Continuous A) (hB : Continuous B) :
    Continuous fun p : M × M ↦ cosLawErr w Φ S (A p.1) (B p.2) :=
  (continuous_cosLawErr hw hΦ).comp (f := fun p : M × M ↦ (A p.1, B p.2))
    ((hA.comp continuous_fst).prodMk (hB.comp continuous_snd))

theorem ofReal_two_mul_aux {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ENNReal.ofReal (2 * (a * b * c) * d) =
      2 * (ENNReal.ofReal a * ENNReal.ofReal b * ENNReal.ofReal c) * ENNReal.ofReal d := by
  have h1 : 0 ≤ a * b * c := mul_nonneg (mul_nonneg ha hb) hc
  rw [ENNReal.ofReal_mul (mul_nonneg zero_le_two h1), ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_mul (mul_nonneg ha hb), ENNReal.ofReal_mul ha, ENNReal.ofReal_ofNat]

theorem ofReal_two_mul_sq_aux {b : ℝ} (hb : 0 ≤ b) :
    ENNReal.ofReal (2 * (b * b)) = 2 * (ENNReal.ofReal b * ENNReal.ofReal b) := by
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul hb, ENNReal.ofReal_ofNat]

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M] {μ : Measure M} {k : ℕ}

attribute [local irreducible] qsFlow

namespace QSSetup

variable {q : M} {u ũ : Fin k → M → ℝ} {K ρ₁ : ℝ}

variable (m) in
/-- The reverse flow `A_w = Φ_w(-|w|)`. -/
abbrev qsBack (ũ : Fin k → M → ℝ) (w : 𝔼 k) : M → M := qsFlow (m + 1) ũ w (-‖w‖)

omit [CompleteSpace M] in
/-- Liouville for the reverse flow of `B_ρ(q)`: measurability, measure and change of variables. -/
theorem flow_image_facts (h : QSSetup (n := m + 1) q u ũ K ρ₁) (hμ : IsRiemannianVolume (m + 1) M μ)
    (hK : 0 ≤ K) (w : 𝔼 k) {ρ s : ℝ} (hρ : ρ + k * K * |s| ≤ ρ₁) {S : Set M}
    (hS : MeasurableSet S) (hSρ : S ⊆ eball q (ENNReal.ofReal ρ)) :
    MeasurableSet (qsFlow (m + 1) ũ w s '' S) ∧
      qsFlow (m + 1) ũ w s '' S ⊆ eball q (ENNReal.ofReal (ρ + k * K * |s|)) ∧
      μ (qsFlow (m + 1) ũ w s '' S) = μ S ∧
      ∀ τ ∈ uIcc 0 s, qsFlow (m + 1) ũ w τ '' S ⊆ eball q (ENNReal.ofReal ρ₁) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 (m + 1)) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have hΦ := isGradFlow_qsFlow (n := m + 1) h.smooth h.supp w
  have hsub : ∀ τ ∈ uIcc 0 s, qsFlow (m + 1) ũ w τ '' S ⊆ eball q (ENNReal.ofReal ρ₁) := by
    intro τ hτ
    have hτs : |τ| ≤ |s| := by
      rcases le_total 0 s with hs | hs
      · rw [uIcc_of_le hs] at hτ; rw [abs_of_nonneg hτ.1, abs_of_nonneg hs]; exact hτ.2
      · rw [uIcc_of_ge hs] at hτ; rw [abs_of_nonpos hτ.2, abs_of_nonpos hs]; linarith [hτ.1]
    exact ((image_mono hSρ).trans (h.mapsTo_flow hK w hΦ hρ hτs)).trans
      (eball_subset_eball (ENNReal.ofReal_le_ofReal hρ))
  refine ⟨?_, (image_mono hSρ).trans (h.mapsTo_flow hK w hΦ hρ le_rfl), ?_, hsub⟩
  · rw [hΦ.image_eq_preimage]
    exact (hΦ.contMDiff_apply (-s)).continuous.measurable hS
  · exact hΦ.measure_image_eq hμ (contMDiff_qsPot h.smooth w) isOpen_eball
      (fun y hy ↦ h.rlap_qsPot w hy) hS hsub

omit [CompleteSpace M] in
/-- **Change of variables in the first factor** (Liouville). -/
theorem lintegral_prod_flow_fst_eq (h : QSSetup (n := m + 1) q u ũ K ρ₁)
    (hμ : IsRiemannianVolume (m + 1) M μ) (hK : 0 ≤ K) (w : 𝔼 k) {ρ s : ℝ}
    (hρ : ρ + k * K * |s| ≤ ρ₁) {S₁ S₂ : Set M} (hS₁ : MeasurableSet S₁)
    (_hS₂ : MeasurableSet S₂) (h₁ : S₁ ⊆ eball q (ENNReal.ofReal ρ)) {f : M × M → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ p in S₁ ×ˢ S₂, f (qsFlow (m + 1) ũ w s p.1, p.2) ∂(μ.prod μ) =
      ∫⁻ p in (qsFlow (m + 1) ũ w s '' S₁) ×ˢ S₂, f p ∂(μ.prod μ) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 (m + 1)) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  have : SFinite μ := by
    have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ; infer_instance
  have hΦ := isGradFlow_qsFlow (n := m + 1) h.smooth h.supp w
  obtain ⟨hm₁, -, -, hsU⟩ := h.flow_image_facts hμ hK w hρ hS₁ h₁
  have hψ : Measurable fun p : M × M ↦ ((qsFlow (m + 1) ũ w s p.1, p.2) : M × M) :=
    (((hΦ.contMDiff_apply s).continuous.comp continuous_fst).prodMk continuous_snd).measurable
  rw [← Measure.prod_restrict, ← Measure.prod_restrict,
    lintegral_prod (fun p : M × M ↦ f (qsFlow (m + 1) ũ w s p.1, p.2)) (hf.comp hψ).aemeasurable,
    lintegral_prod _ hf.aemeasurable]
  have hg : Measurable fun x ↦ ∫⁻ y, f (x, y) ∂μ.restrict S₂ := hf.lintegral_prod_right'
  exact hΦ.lintegral_comp_eq hμ (contMDiff_qsPot h.smooth w) isOpen_eball
    (fun y hy ↦ h.rlap_qsPot w hy) hS₁ hsU hg

/-- **The averaged cosine-law instance** `(A_{w₀} x, A_{w₁} y, w)`. -/
theorem lintegral_cosLaw_inst_le (h : QSSetup (n := m + 1) q u ũ K ρ₁) (hm : 0 < m)
    (hμ : IsRiemannianVolume (m + 1) M μ) (hK : 0 ≤ K) {κ : ℝ} (hκ : κ ≤ 0)
    (hRic : RicciGE (m + 1) M (m * κ)) {t : ℝ} (ht : 0 < t) (w w₀ w₁ : 𝔼 k) {ρ R' : ℝ}
    (hR' : 0 < R') (h2R : 2 * R' ≤ ρ₁) (hρ₀ : ρ + k * K * ‖w₀‖ + k * K * ‖w‖ ≤ R')
    (hρ₁ : ρ + k * K * ‖w₁‖ + k * K * ‖w‖ ≤ R') {S₁ S₂ : Set M} (hS₁ : MeasurableSet S₁)
    (hS₂ : MeasurableSet S₂) (h₁ : S₁ ⊆ eball q (ENNReal.ofReal ρ))
    (h₂ : S₂ ⊆ eball q (ENNReal.ofReal ρ)) :
    ∫⁻ p in S₁ ×ˢ S₂, cosLawErr (qsPot ũ w) (qsFlow (m + 1) ũ w) ‖w‖ (qsBack m ũ w₀ p.1)
        (qsBack m ũ w₁ p.2) ∂(μ.prod μ) ≤
      (2 * (ENNReal.ofReal (2 * R') * ENNReal.ofReal ‖w‖ *
          ENNReal.ofReal (segConst m (κ * R' ^ 2) * R')) * (μ S₁ + μ S₂) * ENNReal.ofReal t⁻¹ +
        2 * (ENNReal.ofReal ‖w‖ * ENNReal.ofReal ‖w‖) * μ S₁) *
        ∫⁻ z in eball q (ENNReal.ofReal ρ₁), ENNReal.ofReal (splitDefect1 (n := m + 1) u t z) ∂μ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 (m + 1)) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  have : SFinite μ := by
    have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ; infer_instance
  set Φ := qsFlow (m + 1) ũ w with hΦdef
  have hΦ := isGradFlow_qsFlow (n := m + 1) h.smooth h.supp w
  have hkK : 0 ≤ (k : ℝ) * K := by positivity
  rcases eq_or_ne w 0 with rfl | hw0
  · have : ∀ x y : M, cosLawErr (qsPot ũ 0) Φ ‖(0 : 𝔼 k)‖ x y = 0 := fun x y ↦ by
      simp only [cosLawErr, hΦdef, hΦ.zero, norm_zero, sub_self, mul_zero, zero_mul,
        abs_zero, ENNReal.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
    simp only [this, lintegral_zero, zero_le]
  have hW : Continuous (qsPot ũ w) := (contMDiff_qsPot h.smooth w).continuous
  have hF : Measurable fun p : M × M ↦ cosLawErr (qsPot ũ w) Φ ‖w‖ p.1 p.2 :=
    (continuous_cosLawErr hW (hΦ.contMDiff_apply _).continuous).measurable
  have hR'ρ : R' ≤ ρ₁ := by linarith
  have hw₀ : ρ + k * K * |-‖w₀‖| ≤ ρ₁ := by
    rw [abs_neg, abs_norm]; nlinarith [norm_nonneg w]
  have hw₁ : ρ + k * K * |-‖w₁‖| ≤ ρ₁ := by
    rw [abs_neg, abs_norm]; nlinarith [norm_nonneg w]
  obtain ⟨hm₀, hsub₀, hμ₀, -⟩ := h.flow_image_facts hμ hK w₀ hw₀ hS₁ h₁
  obtain ⟨hm₁', hsub₁, hμ₁, hsU₁⟩ := h.flow_image_facts hμ hK w₁ hw₁ hS₂ h₂
  rw [abs_neg, abs_norm] at hsub₀ hsub₁
  set S₁' := qsBack m ũ w₀ '' S₁
  set S₂' := qsBack m ũ w₁ '' S₂
  -- change of variables in both factors
  have hcv : ∫⁻ p in S₁ ×ˢ S₂, cosLawErr (qsPot ũ w) Φ ‖w‖ (qsBack m ũ w₀ p.1)
        (qsBack m ũ w₁ p.2) ∂(μ.prod μ) =
      ∫⁻ p in S₁' ×ˢ S₂', cosLawErr (qsPot ũ w) Φ ‖w‖ p.1 p.2 ∂(μ.prod μ) := by
    have hΦ₁ := isGradFlow_qsFlow (n := m + 1) h.smooth h.supp w₁
    have hg : Measurable fun p : M × M ↦
        cosLawErr (qsPot ũ w) Φ ‖w‖ (qsBack m ũ w₀ p.1) (id p.2) :=
      (continuous_cosLawErr_comp hW (hΦ.contMDiff_apply _).continuous
        ((isGradFlow_qsFlow (n := m + 1) h.smooth h.supp w₀).contMDiff_apply _).continuous
        continuous_id).measurable
    have e1 := lintegral_prod_flow_eq hμ (contMDiff_qsPot h.smooth w₁) hΦ₁ isOpen_eball
      (fun y hy ↦ h.rlap_qsPot w₁ hy) (S₁ := S₁) hS₂ hsU₁ hg
    dsimp only [id] at e1
    rw [Measure.prod_restrict] at e1
    rw [e1]
    exact h.lintegral_prod_flow_fst_eq hμ hK w₀ hw₀ hS₁ hm₁' h₁ hF
  rw [hcv]
  -- the split averaged cosine law
  have hS₁R : S₁' ⊆ eball q (ENNReal.ofReal R') :=
    hsub₀.trans (eball_subset_eball (ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg w])))
  have hS₂R : ∀ s ∈ Icc 0 ‖w‖, Φ s '' S₂' ⊆ eball q (ENNReal.ofReal R') := by
    intro s hs
    have hρ' : ρ + k * K * ‖w₁‖ + k * K * ‖w‖ ≤ ρ₁ := by linarith
    refine ((image_mono hsub₁).trans (h.mapsTo_flow hK w hΦ hρ'
      (by rw [abs_of_nonneg hs.1]; exact hs.2))).trans ?_
    exact eball_subset_eball (ENNReal.ofReal_le_ofReal hρ₁)
  have hQ2 := lintegral_cosLawErr_le_split hm hμ hκ hRic (contMDiff_qsPot h.smooth w) hΦ
    isOpen_eball (fun y hy ↦ h.rlap_qsPot w hy) hR' (norm_nonneg w)
    (eball_subset_eball (ENNReal.ofReal_le_ofReal hR'ρ)) hm₀ hm₁' hS₁R hS₂R
  rw [hμ₀, hμ₁] at hQ2
  refine hQ2.trans ?_
  -- the integrands against the splitting defect
  have hB : eball q (ENNReal.ofReal (2 * R')) ⊆ eball q (ENNReal.ofReal ρ₁) :=
    eball_subset_eball (ENNReal.ofReal_le_ofReal h2R)
  set D := ∫⁻ z in eball q (ENNReal.ofReal ρ₁), ENNReal.ofReal (splitDefect1 (n := m + 1) u t z) ∂μ
  have hD : ∫⁻ z in eball q (ENNReal.ofReal (2 * R')),
      ENNReal.ofReal (splitDefect1 (n := m + 1) u t z) ∂μ ≤ D := lintegral_mono_set hB
  have hH := h.lintegral_hessNormE_le (μ := μ) w ht measurableSet_eball hB
  have hG := h.lintegral_gradDefect_le (μ := μ) hw0 ht.le measurableSet_eball hB
  calc _ ≤ 2 * (ENNReal.ofReal (2 * R') * ENNReal.ofReal ‖w‖ *
          ENNReal.ofReal (segConst m (κ * R' ^ 2) * R')) * (μ S₁ + μ S₂) *
          (ENNReal.ofReal t⁻¹ * D) +
        2 * (ENNReal.ofReal ‖w‖ * ENNReal.ofReal ‖w‖) * μ S₁ * D := by
        gcongr
        · exact hH.trans (mul_le_mul_right hD _)
        · exact hG.trans hD
    _ = _ := by ring

omit [CompleteSpace M] in
/-- **The averaged flow-Gram instance** `|ũᵇ(Φ_w(|w|) (A_{w₁} z)) - ũᵇ(A_{w₁} z) - wᵦ|`. -/
theorem lintegral_flowGram_inst_le (h : QSSetup (n := m + 1) q u ũ K ρ₁)
    (hμ : IsRiemannianVolume (m + 1) M μ) (hK : 0 ≤ K) {t : ℝ} (ht : 0 ≤ t) (w w₁ : 𝔼 k)
    (b : Fin k) {ρ : ℝ} (hρ : ρ + k * K * ‖w₁‖ + k * K * ‖w‖ ≤ ρ₁) {S : Set M}
    (hS : MeasurableSet S) (hSρ : S ⊆ eball q (ENNReal.ofReal ρ)) :
    ∫⁻ z in S, ENNReal.ofReal |ũ b (qsFlow (m + 1) ũ w ‖w‖ (qsBack m ũ w₁ z)) -
        ũ b (qsBack m ũ w₁ z) - ‖w‖ * qsCoef w b| ∂μ ≤
      ENNReal.ofReal ‖w‖ *
        ∫⁻ z in eball q (ENNReal.ofReal ρ₁), ENNReal.ofReal (splitDefect1 (n := m + 1) u t z) ∂μ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 (m + 1)) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  have hΦ := isGradFlow_qsFlow (n := m + 1) h.smooth h.supp w
  have hΦ₁ := isGradFlow_qsFlow (n := m + 1) h.smooth h.supp w₁
  have hkK : 0 ≤ (k : ℝ) * K := by positivity
  have hw₁ : ρ + k * K * |-‖w₁‖| ≤ ρ₁ := by
    rw [abs_neg, abs_norm]; nlinarith [norm_nonneg w]
  obtain ⟨hm₁, hsub₁, -, hsU₁⟩ := h.flow_image_facts hμ hK w₁ hw₁ hS hSρ
  rw [abs_neg, abs_norm] at hsub₁
  set g : M → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |ũ b (qsFlow (m + 1) ũ w ‖w‖ y) - ũ b y -
    ‖w‖ * qsCoef w b|
  have hg : Measurable g := by
    have hc := (h.smooth b).continuous
    exact (ENNReal.continuous_ofReal.comp (continuous_abs.comp
      (((hc.comp (hΦ.contMDiff_apply _).continuous).sub hc).sub continuous_const))).measurable
  have e1 := hΦ₁.lintegral_comp_eq hμ (contMDiff_qsPot h.smooth w₁) isOpen_eball
    (fun y hy ↦ h.rlap_qsPot w₁ hy) hS hsU₁ hg
  refine e1.trans_le ?_
  have hSB : ∀ τ ∈ Icc 0 ‖w‖, qsFlow (m + 1) ũ w τ '' (qsBack m ũ w₁ '' S) ⊆
      eball q (ENNReal.ofReal ρ₁) := by
    intro τ hτ
    refine ((image_mono hsub₁).trans (h.mapsTo_flow hK w hΦ (T := ‖w‖) (by linarith)
      (by rw [abs_of_nonneg hτ.1]; exact hτ.2))).trans ?_
    exact eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith))
  refine (hΦ.lintegral_flowGram_le hμ h.smooth rfl (abs_qsCoef_le_one w) isOpen_eball
    (fun y hy ↦ h.rlap_qsPot w hy) b hm₁ subset_rfl (norm_nonneg w) hSB).trans ?_
  exact mul_le_mul_right (h.lintegral_gramColDefect_le b ht measurableSet_eball subset_rfl) _

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] in
theorem continuous_cosLaw_inst (h : QSSetup (n := m + 1) q u ũ K ρ₁) (w w₀ w₁ : 𝔼 k) :
    Continuous fun p : M × M ↦ cosLawErr (qsPot ũ w) (qsFlow (m + 1) ũ w) ‖w‖
      (qsBack m ũ w₀ p.1) (qsBack m ũ w₁ p.2) :=
  continuous_cosLawErr_comp (contMDiff_qsPot h.smooth w).continuous
    ((isGradFlow_qsFlow (n := m + 1) h.smooth h.supp w).contMDiff_apply _).continuous
    ((isGradFlow_qsFlow (n := m + 1) h.smooth h.supp w₀).contMDiff_apply _).continuous
    ((isGradFlow_qsFlow (n := m + 1) h.smooth h.supp w₁).contMDiff_apply _).continuous

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M] in
theorem continuous_flowGram_inst (h : QSSetup (n := m + 1) q u ũ K ρ₁) (w w₁ : 𝔼 k)
    (b : Fin k) :
    Continuous fun z ↦ ENNReal.ofReal |ũ b (qsFlow (m + 1) ũ w ‖w‖ (qsBack m ũ w₁ z)) -
        ũ b (qsBack m ũ w₁ z) - ‖w‖ * qsCoef w b| := by
  have hc := (h.smooth b).continuous
  have h1 := ((isGradFlow_qsFlow (n := m + 1) h.smooth h.supp w₁).contMDiff_apply
    (-‖w₁‖)).continuous
  have h2 := ((isGradFlow_qsFlow (n := m + 1) h.smooth h.supp w).contMDiff_apply ‖w‖).continuous
  exact ENNReal.continuous_ofReal.comp (continuous_abs.comp
    (((hc.comp (h2.comp h1)).sub (hc.comp h1)).sub continuous_const))

/-- **Sampled form of the cosine-law instance** (two independent uniform samples). -/
theorem avg_cosLaw_inst_le (h : QSSetup (n := m + 1) q u ũ K ρ₁) (hm : 0 < m)
    (hμ : IsRiemannianVolume (m + 1) M μ) (hK : 0 ≤ K) {κ : ℝ} (hκ : κ ≤ 0)
    (hRic : RicciGE (m + 1) M (m * κ)) {t : ℝ} (ht : 0 < t) (w w₀ w₁ : 𝔼 k) {ρ R' : ℝ}
    (hR' : 0 < R') (h2R : 2 * R' ≤ ρ₁) (hρ₀ : ρ + k * K * ‖w₀‖ + k * K * ‖w‖ ≤ R')
    (hρ₁ : ρ + k * K * ‖w₁‖ + k * K * ‖w‖ ≤ R') {B₁ B₂ : Set M} (hB₁ : MeasurableSet B₁)
    (hB₂ : MeasurableSet B₂) (h₁ : B₁ ⊆ eball q (ENNReal.ofReal ρ))
    (h₂ : B₂ ⊆ eball q (ENNReal.ofReal ρ)) (h₁0 : μ B₁ ≠ 0) (h₂0 : μ B₂ ≠ 0)
    {V : ℝ≥0∞} {C α : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α) (hV₁ : V ≤ ENNReal.ofReal C * μ B₁)
    (hV₂ : V ≤ ENNReal.ofReal C * μ B₂)
    (hD : ∫⁻ z in eball q (ENNReal.ofReal ρ₁), ENNReal.ofReal (splitDefect1 (n := m + 1) u t z) ∂μ
      ≤ ENNReal.ofReal α * V) :
    ∫⁻ x, ∫⁻ y, cosLawErr (qsPot ũ w) (qsFlow (m + 1) ũ w) ‖w‖ (qsBack m ũ w₀ x)
        (qsBack m ũ w₁ y) ∂smpl μ B₂ ∂smpl μ B₁ ≤
      ENNReal.ofReal ((2 * (2 * (2 * R' * ‖w‖ * (segConst m (κ * R' ^ 2) * R')) * t⁻¹) +
        2 * (‖w‖ * ‖w‖)) * C * α) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 (m + 1)) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  have : SFinite μ := by
    have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ; infer_instance
  rw [lintegral_smpl_smpl μ B₁ B₂ (F := fun x y ↦ cosLawErr (qsPot ũ w) (qsFlow (m + 1) ũ w) ‖w‖
    (qsBack m ũ w₀ x) (qsBack m ũ w₁ y)) (h.continuous_cosLaw_inst w w₀ w₁).measurable]
  have hfin : ∀ B ⊆ eball q (ENNReal.ofReal ρ), μ B ≠ ⊤ := fun B hB ↦
    ((measure_mono hB).trans_lt (measure_eball_lt_top hμ q ρ)).ne
  have hI := h.lintegral_cosLaw_inst_le hm hμ hK hκ hRic ht w w₀ w₁ hR' h2R hρ₀ hρ₁ hB₁ hB₂ h₁ h₂
  have hc0 : 0 ≤ segConst m (κ * R' ^ 2) * R' := mul_nonneg (segConst_pos _ _).le hR'.le
  have e : (2 * (ENNReal.ofReal (2 * R') * ENNReal.ofReal ‖w‖ *
          ENNReal.ofReal (segConst m (κ * R' ^ 2) * R')) * (μ B₁ + μ B₂) * ENNReal.ofReal t⁻¹ +
        2 * (ENNReal.ofReal ‖w‖ * ENNReal.ofReal ‖w‖) * μ B₁) =
      ENNReal.ofReal (2 * (2 * R' * ‖w‖ * (segConst m (κ * R' ^ 2) * R')) * t⁻¹) *
          (μ B₁ + μ B₂) + ENNReal.ofReal (2 * (‖w‖ * ‖w‖)) * μ B₁ := by
    rw [ofReal_two_mul_aux (by linarith) (norm_nonneg _) hc0,
      ofReal_two_mul_sq_aux (norm_nonneg _)]
    ring
  rw [e] at hI
  calc (μ B₁)⁻¹ * ((μ B₂)⁻¹ * _) ≤ (μ B₁)⁻¹ * ((μ B₂)⁻¹ *
        ((ENNReal.ofReal (2 * (2 * R' * ‖w‖ * (segConst m (κ * R' ^ 2) * R')) * t⁻¹) *
          (μ B₁ + μ B₂) + ENNReal.ofReal (2 * (‖w‖ * ‖w‖)) * μ B₁) *
        ∫⁻ z in eball q (ENNReal.ofReal ρ₁),
          ENNReal.ofReal (splitDefect1 (n := m + 1) u t z) ∂μ)) := by gcongr
    _ ≤ _ := avg_two_le (by positivity) (by positivity) hC hα h₁0 h₂0 (hfin B₁ h₁) (hfin B₂ h₂)
        hV₁ hV₂ hD

/-- **Sampled form of the flow-Gram instance**. -/
theorem avg_flowGram_inst_le (h : QSSetup (n := m + 1) q u ũ K ρ₁)
    (hμ : IsRiemannianVolume (m + 1) M μ) (hK : 0 ≤ K) {t : ℝ} (ht : 0 ≤ t) (w w₁ : 𝔼 k)
    (b : Fin k) {ρ : ℝ} (hρ : ρ + k * K * ‖w₁‖ + k * K * ‖w‖ ≤ ρ₁) {B : Set M}
    (hB : MeasurableSet B) (hBρ : B ⊆ eball q (ENNReal.ofReal ρ)) (hB0 : μ B ≠ 0)
    {V : ℝ≥0∞} {C α : ℝ} (hC : 0 ≤ C) (hV : V ≤ ENNReal.ofReal C * μ B)
    (hD : ∫⁻ z in eball q (ENNReal.ofReal ρ₁), ENNReal.ofReal (splitDefect1 (n := m + 1) u t z) ∂μ
      ≤ ENNReal.ofReal α * V) :
    ∫⁻ z, ENNReal.ofReal |ũ b (qsFlow (m + 1) ũ w ‖w‖ (qsBack m ũ w₁ z)) -
        ũ b (qsBack m ũ w₁ z) - ‖w‖ * qsCoef w b| ∂smpl μ B ≤ ENNReal.ofReal (‖w‖ * C * α) := by
  rw [lintegral_smpl]
  have hfin : μ B ≠ ⊤ := ((measure_mono hBρ).trans_lt (measure_eball_lt_top hμ q ρ)).ne
  exact (mul_le_mul_right (h.lintegral_flowGram_inst_le hμ hK ht w w₁ b hρ hB hBρ) _).trans
    (avg_one_le (norm_nonneg _) hC hB0 hfin hV hD)

end QSSetup

end IntermediateCurvature
