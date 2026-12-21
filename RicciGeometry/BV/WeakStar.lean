module

public import RicciGeometry.BV.DeGiorgiLetta
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Strict convergence implies weak* convergence of `|Dχ|` (Further property (1))

Let `f_k → f` in `L¹_loc(M)` with `|Df_k|(M) → |Df|(M) < ∞`. Then `|Df_k| ⇀* |Df|`: for every bounded
continuous `φ`, `∫ φ d|Df_k| → ∫ φ d|Df|` (`tendsto_integral_tvMeasure_of_strict_fn`); in particular for
continuous compactly supported `φ`. For sets: `tendsto_integral_tvMeasure_of_strict`.

Proof: for an open `G`, `|Df|(G) ≤ liminf |Df_k|(G)` (`tvOpen_le_liminf`); for `φ ≥ 0` continuous, the
layer-cake formula and Fatou give `∫ φ d|Df| ≤ liminf ∫ φ d|Df_k|`
(`lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure`); applying this to `C + φ` and
`C - φ` with the total masses converging gives the limit.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Topology
open scoped Manifold ContDiff ENNReal NNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Real

/-- Real form of the liminf inequality: if `∫⁻ ofReal ψ dν ≤ liminf ∫⁻ ofReal ψ dm_k`, all finite, then
eventually `∫ ψ dν ≤ ∫ ψ dm_k + ε`. -/
theorem eventually_integral_le_add_of_le_liminf {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {m : ℕ → Measure α} {ψ : α → ℝ} (hψ : 0 ≤ ψ) (hψm : Measurable ψ)
    (hfin : ∫⁻ x, ENNReal.ofReal (ψ x) ∂ν ≠ ⊤)
    (hfink : ∀ k, ∫⁻ x, ENNReal.ofReal (ψ x) ∂(m k) ≠ ⊤)
    (h : ∫⁻ x, ENNReal.ofReal (ψ x) ∂ν ≤ atTop.liminf (fun k ↦ ∫⁻ x, ENNReal.ofReal (ψ x) ∂(m k)))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, ∫ x, ψ x ∂ν ≤ ∫ x, ψ x ∂(m k) + ε := by
  set A := ∫⁻ x, ENNReal.ofReal (ψ x) ∂ν with hA
  set B : ℕ → ℝ≥0∞ := fun k ↦ ∫⁻ x, ENNReal.ofReal (ψ x) ∂(m k) with hB
  have hε' : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.2 hε
  have hev : ∀ᶠ k in atTop, A ≤ B k + ENNReal.ofReal ε := by
    by_contra hnot
    have hfr : ∃ᶠ k in atTop, ¬ A ≤ B k + ENNReal.ofReal ε := not_eventually.1 hnot
    obtain ⟨k0, hk0⟩ := hfr.exists
    have hA0 : A ≠ 0 := fun h0 ↦ hk0 (by rw [h0]; exact bot_le)
    have hfr' : ∃ᶠ k in atTop, B k ≤ A - ENNReal.ofReal ε := by
      refine hfr.mono fun k hk ↦ ?_
      have hk' : B k + ENNReal.ofReal ε < A := not_le.1 hk
      exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hk'.le
    have h1 : atTop.liminf B ≤ A - ENNReal.ofReal ε := liminf_le_of_frequently_le' hfr'
    have h2 : A - ENNReal.ofReal ε < A := ENNReal.sub_lt_self hfin hA0 hε'.ne'
    exact absurd (h.trans h1) (not_le.2 h2)
  refine hev.mono fun k hk ↦ ?_
  have hint : ∀ {p : Measure α}, ∫⁻ x, ENNReal.ofReal (ψ x) ∂p ≠ ⊤ →
      ∫ x, ψ x ∂p = (∫⁻ x, ENNReal.ofReal (ψ x) ∂p).toReal := fun hp ↦
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hψ) hψm.aestronglyMeasurable
  rw [hint hfin, hint (hfink k)]
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfink k, ENNReal.ofReal_ne_top⟩) hk
  rwa [ENNReal.toReal_add (hfink k) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at this


/-- Integrals of `φ ± C` against a finite measure. -/
theorem integral_add_const_eq {α : Type*} [MeasurableSpace α] {p : Measure α} [IsFiniteMeasure p]
    {φ : α → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ x, |φ x| ≤ C) :
    ∫ x, (φ x + C) ∂p = ∫ x, φ x ∂p + C * p.real univ := by
  have hI : Integrable φ p := Integrable.of_bound hφ.aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
  rw [integral_add hI (integrable_const C), integral_const, smul_eq_mul, mul_comm]

theorem integral_const_sub_eq {α : Type*} [MeasurableSpace α] {p : Measure α} [IsFiniteMeasure p]
    {φ : α → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ x, |φ x| ≤ C) :
    ∫ x, (C - φ x) ∂p = C * p.real univ - ∫ x, φ x ∂p := by
  have hI : Integrable φ p := Integrable.of_bound hφ.aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
  rw [integral_sub (integrable_const C) hI, integral_const, smul_eq_mul, mul_comm]

theorem lintegral_ofReal_ne_top {α : Type*} [MeasurableSpace α] {p : Measure α} [IsFiniteMeasure p]
    {ψ : α → ℝ} {B : ℝ} (hψ : ∀ x, ψ x ≤ B) : ∫⁻ x, ENNReal.ofReal (ψ x) ∂p ≠ ⊤ :=
  ((lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hψ x)).trans_lt (by
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))).ne

end Real

section Main

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {μ : Measure M}

/-- Core of weak* convergence, with `|Df_k|(M) < ∞` for every `k`. -/
theorem tendsto_integral_tvMeasure_of_strict_aux (hμ : IsRiemannianVolume n M μ) {F : ℕ → M → ℝ}
    {f : M → ℝ} (hF : ∀ k, LocallyIntegrable (F k) μ) (hf : LocallyIntegrable f μ)
    (hconv : ∀ K : Set M, IsCompact K →
      Tendsto (fun k ↦ ∫⁻ x in K, ‖F k x - f x‖ₑ ∂μ) atTop (𝓝 0))
    (hfin : tvOpen n μ f univ < ⊤) (hfink : ∀ k, tvOpen n μ (F k) univ < ⊤)
    (hlim : Tendsto (fun k ↦ tvOpen n μ (F k) univ) atTop (𝓝 (tvOpen n μ f univ)))
    {φ : M → ℝ} (hφ : Continuous φ) {C : ℝ} (hC : ∀ x, |φ x| ≤ C) :
    Tendsto (fun k ↦ ∫ x, φ x ∂(tvMeasure n μ (F k))) atTop
      (𝓝 (∫ x, φ x ∂(tvMeasure n μ f))) := by
  have hBVf : BVLoc n μ f :=
    ⟨hf, fun A _ _ ↦ (tvOpen_mono_set (n := n) (μ := μ) (f := f) (subset_univ A)).trans_lt hfin⟩
  have hBVk : ∀ k, BVLoc n μ (F k) := fun k ↦
    ⟨hF k, fun A _ _ ↦ (tvOpen_mono_set (n := n) (μ := μ) (f := F k) (subset_univ A)).trans_lt (hfink k)⟩
  set ν := tvMeasure n μ f with hν
  set m : ℕ → Measure M := fun k ↦ tvMeasure n μ (F k) with hm
  have hνopen : ∀ G, IsOpen G → ν G = tvOpen n μ f G := fun G hG ↦
    (tvMeasure_apply hμ hBVf hG.measurableSet).trans (tvBorel_of_isOpen hG)
  have hmopen : ∀ k G, IsOpen G → m k G = tvOpen n μ (F k) G := fun k G hG ↦
    (tvMeasure_apply hμ (hBVk k) hG.measurableSet).trans (tvBorel_of_isOpen hG)
  have hνfin : IsFiniteMeasure ν := ⟨by rw [hνopen _ isOpen_univ]; exact hfin⟩
  have hmfin : ∀ k, IsFiniteMeasure (m k) := fun k ↦
    ⟨by rw [hmopen _ _ isOpen_univ]; exact hfink k⟩
  have hopens : ∀ G, IsOpen G → ν G ≤ atTop.liminf (fun k ↦ m k G) := fun G hG ↦ by
    rw [hνopen G hG]
    have h := tvOpen_le_liminf (n := n) (μ := μ) (A := G) hG hF (fun K _ hK ↦ hconv K hK)
    have he : (fun k ↦ m k G) = fun k ↦ tvOpen n μ (F k) G := funext fun k ↦ hmopen k G hG
    rw [he]
    exact h
  have hmass : Tendsto (fun k ↦ m k univ) atTop (𝓝 (ν univ)) := by
    have he : (fun k ↦ m k univ) = fun k ↦ tvOpen n μ (F k) univ :=
      funext fun k ↦ hmopen k univ isOpen_univ
    rw [he, hνopen _ isOpen_univ]
    exact hlim
  have hmassR : Tendsto (fun k ↦ (m k).real univ) atTop (𝓝 (ν.real univ)) :=
    (ENNReal.tendsto_toReal (measure_ne_top ν univ)).comp hmass
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (Classical.arbitrary M))
  have hφm : Measurable φ := hφ.measurable
  have key : ∀ ψ : M → ℝ, Continuous ψ → (∀ x, 0 ≤ ψ x) → (∀ x, ψ x ≤ 2 * C) → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k in atTop, ∫ x, ψ x ∂ν ≤ ∫ x, ψ x ∂(m k) + ε := fun ψ hψc hψ0 hψB ε hε ↦
    eventually_integral_le_add_of_le_liminf hψ0 hψc.measurable (lintegral_ofReal_ne_top hψB)
      (fun k ↦ lintegral_ofReal_ne_top hψB)
      (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure hψc hψ0 hopens) hε
  have hψ1 : ∀ x, 0 ≤ φ x + C := fun x ↦ by linarith [(abs_le.1 (hC x)).1]
  have hψ2 : ∀ x, 0 ≤ C - φ x := fun x ↦ by linarith [(abs_le.1 (hC x)).2]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h3 : 0 < ε / 3 := by linarith
  have hM := Metric.tendsto_nhds.1 (hmassR.const_mul C) (ε / 3) h3
  filter_upwards [key (fun x ↦ φ x + C) (hφ.add continuous_const) hψ1
      (fun x ↦ by show φ x + C ≤ 2 * C; linarith [(abs_le.1 (hC x)).2]) (ε / 3) h3,
      key (fun x ↦ C - φ x) (continuous_const.sub hφ) hψ2
      (fun x ↦ by show C - φ x ≤ 2 * C; linarith [(abs_le.1 (hC x)).1]) (ε / 3) h3, hM]
    with k h1 h2 h4
  rw [integral_add_const_eq hφm hC, integral_add_const_eq hφm hC] at h1
  rw [integral_const_sub_eq hφm hC, integral_const_sub_eq hφm hC] at h2
  rw [Real.dist_eq, abs_lt] at h4 ⊢
  obtain ⟨h4a, h4b⟩ := h4
  constructor <;> linarith

/-- **Strict convergence implies weak* convergence** (functions, bounded continuous test functions):
if `f_k, f ∈ L¹_loc`, `f_k → f` in `L¹_loc(M)` and `|Df_k|(M) → |Df|(M) < ∞`, then
`∫ φ d|Df_k| → ∫ φ d|Df|` for every bounded continuous `φ`. -/
theorem tendsto_integral_tvMeasure_of_strict_fn (hμ : IsRiemannianVolume n M μ) {F : ℕ → M → ℝ}
    {f : M → ℝ} (hF : ∀ k, LocallyIntegrable (F k) μ) (hf : LocallyIntegrable f μ)
    (hconv : ∀ K : Set M, IsCompact K →
      Tendsto (fun k ↦ ∫⁻ x in K, ‖F k x - f x‖ₑ ∂μ) atTop (𝓝 0))
    (hfin : tvOpen n μ f univ < ⊤)
    (hlim : Tendsto (fun k ↦ tvOpen n μ (F k) univ) atTop (𝓝 (tvOpen n μ f univ)))
    {φ : M → ℝ} (hφ : Continuous φ) (hφb : ∃ C : ℝ, ∀ x, |φ x| ≤ C) :
    Tendsto (fun k ↦ ∫ x, φ x ∂(tvMeasure n μ (F k))) atTop
      (𝓝 (∫ x, φ x ∂(tvMeasure n μ f))) := by
  obtain ⟨C, hC⟩ := hφb
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hfin))
  refine (tendsto_add_atTop_iff_nat k0).1 ?_
  exact tendsto_integral_tvMeasure_of_strict_aux (F := fun k ↦ F (k + k0)) hμ
    (fun k ↦ hF _) hf (fun K hK ↦ (hconv K hK).comp (tendsto_add_atTop_nat k0)) hfin
    (fun k ↦ hk0 _ (Nat.le_add_left _ _)) (hlim.comp (tendsto_add_atTop_nat k0)) hφ hC

/-- Strict convergence implies weak* convergence of `|Df_k|`, against `C_c` test functions. -/
theorem tendsto_integral_tvMeasure_of_strict_fn_hasCompactSupport (hμ : IsRiemannianVolume n M μ)
    {F : ℕ → M → ℝ} {f : M → ℝ} (hF : ∀ k, LocallyIntegrable (F k) μ) (hf : LocallyIntegrable f μ)
    (hconv : ∀ K : Set M, IsCompact K →
      Tendsto (fun k ↦ ∫⁻ x in K, ‖F k x - f x‖ₑ ∂μ) atTop (𝓝 0))
    (hfin : tvOpen n μ f univ < ⊤)
    (hlim : Tendsto (fun k ↦ tvOpen n μ (F k) univ) atTop (𝓝 (tvOpen n μ f univ)))
    {φ : M → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Tendsto (fun k ↦ ∫ x, φ x ∂(tvMeasure n μ (F k))) atTop
      (𝓝 (∫ x, φ x ∂(tvMeasure n μ f))) := by
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
  exact tendsto_integral_tvMeasure_of_strict_fn hμ hF hf hconv hfin hlim hφ
    ⟨C, fun x ↦ by simpa [Real.norm_eq_abs] using hC x⟩

/-- **Further property (1), second sentence** (p. 35): if `E` has finite perimeter and measurable
sets `F k` satisfy `χ_{F k} → χ_E` in `L¹_loc(M)` and `P(F k) → P(E)`, then `|Dχ_{F k}| ⇀* |Dχ_E|`:
`∫ φ d|Dχ_{F k}| → ∫ φ d|Dχ_E|` for every continuous compactly supported `φ`. -/
theorem tendsto_integral_tvMeasure_of_strict (hμ : IsRiemannianVolume n M μ) {E : Set M}
    {F : ℕ → Set M} (hE : HasFinitePerimeter n μ E) (hF : ∀ k, MeasurableSet (F k))
    (hconv : ∀ K : Set M, IsCompact K → Tendsto (fun k ↦ ∫⁻ x in K,
        ‖(F k).indicator (1 : M → ℝ) x - E.indicator (1 : M → ℝ) x‖ₑ ∂μ) atTop (𝓝 0))
    (hP : Tendsto (fun k ↦ perimeter n μ (F k)) atTop (𝓝 (perimeter n μ E)))
    {φ : M → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Tendsto (fun k ↦ ∫ x, φ x ∂(tvMeasure n μ ((F k).indicator 1))) atTop
      (𝓝 (∫ x, φ x ∂(tvMeasure n μ (E.indicator 1)))) := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  exact tendsto_integral_tvMeasure_of_strict_fn_hasCompactSupport hμ
    (fun k ↦ (locallyIntegrable_const (1 : ℝ)).indicator (hF k))
    ((locallyIntegrable_const (1 : ℝ)).indicator hE.1) hconv hE.2.2 hP hφ hφc

/-- The same for bounded continuous test functions (narrow convergence). -/
theorem tendsto_integral_tvMeasure_of_strict_of_bounded (hμ : IsRiemannianVolume n M μ) {E : Set M}
    {F : ℕ → Set M} (hE : HasFinitePerimeter n μ E) (hF : ∀ k, MeasurableSet (F k))
    (hconv : ∀ K : Set M, IsCompact K → Tendsto (fun k ↦ ∫⁻ x in K,
        ‖(F k).indicator (1 : M → ℝ) x - E.indicator (1 : M → ℝ) x‖ₑ ∂μ) atTop (𝓝 0))
    (hP : Tendsto (fun k ↦ perimeter n μ (F k)) atTop (𝓝 (perimeter n μ E)))
    {φ : M → ℝ} (hφ : Continuous φ) (hφb : ∃ C : ℝ, ∀ x, |φ x| ≤ C) :
    Tendsto (fun k ↦ ∫ x, φ x ∂(tvMeasure n μ ((F k).indicator 1))) atTop
      (𝓝 (∫ x, φ x ∂(tvMeasure n μ (E.indicator 1)))) := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  exact tendsto_integral_tvMeasure_of_strict_fn hμ
    (fun k ↦ (locallyIntegrable_const (1 : ℝ)).indicator (hF k))
    ((locallyIntegrable_const (1 : ℝ)).indicator hE.1) hconv hE.2.2 hP hφ hφb

end Main

end RicciGeometry
