module

public import IntermediateCurvature.Splitting.Doubling
public import IntermediateCurvature.Analysis.ChartIntegral
public import IntermediateCurvature.Foundations.RiemannianVolumeCover
public import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Prop 4.4, maximal-function good set (split-and-prop44 §4.6, P2)

For a nonnegative measurable `h` on `M` (in the application `h = defect + Hessian`), the good set
`maxGood μ h α p` consists of the points `q ∈ B_{1/4}(p)` at which every average of `h` over a
ball `B_r(q)` of rational radius `r ∈ (0, 3/4]` is at most `α` (rational radii make it measurable,
`measurableSet_maxGood`).

* **`measure_diff_maxGood_le`** (weak-(1,1) maximal bound): if `Ric ≥ -κ`, `0 ≤ κ`, `16 κ ≤ 1`,
  then `μ(B_{1/4}(p) \ maxGood) ≤ (vitaliConst n / α) ∫_{B_1(p)} h`, with
  `vitaliConst n = bgDoublingConst n · 5ⁿ`. Proof: the Vitali selection
  (`Vitali.exists_disjoint_subfamily_covering_enlargement`, `τ = 2`) among the bad balls
  `B_{r_q}(q)` gives a countable disjoint family whose 5-fold enlargements cover the bad set;
  S0 doubling (`measure_eball_le_mul_pow`) and countable additivity of `∫ h` over the disjoint
  balls (all inside `B_1(p)`) finish.
* **`setLIntegral_le_of_mem_maxGood`**: at a good point, every radius `s ∈ (0, 3/8]` satisfies
  `∫_{B_s(q)} h ≤ α · splitDoubling n · μ(B_s(q))` (via a rational radius in `(s, 2s)`).

Deviation from the plan (§4.6 P2): the curvature hypothesis is `16 κ ≤ 1` instead of `κ ≤ 1`
(doubling is applied between radii `r` and `5r ≤ 15/4`); the Vitali constant is
`bgDoublingConst n · 5ⁿ` (enlargement factor 5).
-/

@[expose] public section

noncomputable section

open Set Filter Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff Topology

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The good set of the maximal function of `h` at level `α` (rational radii `≤ 3/4`), inside
`B_{1/4}(p)`. -/
def maxGood {M : Type*} [EMetricSpace M] [MeasurableSpace M] (μ : Measure M) (h : M → ℝ)
    (α : ℝ) (p : M) : Set M :=
  {q | q ∈ eball p (ENNReal.ofReal (1 / 4)) ∧ ∀ r : ℚ, 0 < (r : ℝ) → (r : ℝ) ≤ 3 / 4 →
    ∫⁻ y in eball q (ENNReal.ofReal r), ENNReal.ofReal (h y) ∂μ ≤
      ENNReal.ofReal α * μ (eball q (ENNReal.ofReal r))}

/-- The Vitali constant of P2: `bgDoublingConst n · 5ⁿ`. -/
def vitaliConst (n : ℕ) : ℝ := bgDoublingConst n * 5 ^ n

theorem vitaliConst_pos (n : ℕ) : 0 < vitaliConst n := by
  have := bgDoublingConst_pos n
  unfold vitaliConst; positivity

section Measurability

variable {M : Type*} [EMetricSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] {μ : Measure M} [SFinite μ]

/-- `q ↦ ∫⁻_{B_r(q)} f` is measurable. -/
theorem measurable_setLIntegral_eball {f : M → ℝ≥0∞} (hf : Measurable f) (r : ℝ≥0∞) :
    Measurable fun q ↦ ∫⁻ y in eball q r, f y ∂μ := by
  have hS : MeasurableSet {z : M × M | edist z.2 z.1 < r} :=
    (isOpen_lt (continuous_snd.edist continuous_fst) continuous_const).measurableSet
  have hg : Measurable fun z : M × M ↦ {z : M × M | edist z.2 z.1 < r}.indicator
      (fun z ↦ f z.2) z := (hf.comp measurable_snd).indicator hS
  convert hg.lintegral_prod_right' (ν := μ) using 1
  funext q
  rw [← lintegral_indicator measurableSet_eball]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : edist y q < r
  · rw [Set.indicator_of_mem (mem_eball.2 hy), Set.indicator_of_mem (show (q, y) ∈
      {z : M × M | edist z.2 z.1 < r} from hy)]
  · rw [Set.indicator_of_notMem (fun h ↦ hy (mem_eball.1 h)), Set.indicator_of_notMem (show (q, y) ∉
      {z : M × M | edist z.2 z.1 < r} from hy)]

theorem measurableSet_maxGood {h : M → ℝ} (hh : Measurable h) (α : ℝ) (p : M) :
    MeasurableSet (maxGood μ h α p) := by
  have : maxGood μ h α p = eball p (ENNReal.ofReal (1 / 4)) ∩
      ⋂ r : ℚ, {q | 0 < (r : ℝ) → (r : ℝ) ≤ 3 / 4 →
        ∫⁻ y in eball q (ENNReal.ofReal r), ENNReal.ofReal (h y) ∂μ ≤
          ENNReal.ofReal α * μ (eball q (ENNReal.ofReal r))} := by
    ext q; simp [maxGood]
  rw [this]
  refine measurableSet_eball.inter (MeasurableSet.iInter fun r ↦ ?_)
  by_cases hr : 0 < (r : ℝ) ∧ (r : ℝ) ≤ 3 / 4
  · have h1 := measurable_setLIntegral_eball (μ := μ) (ENNReal.measurable_ofReal.comp hh)
      (ENNReal.ofReal r)
    have h2 : Measurable fun q ↦ μ (eball q (ENNReal.ofReal r)) := by
      have := measurable_setLIntegral_eball (μ := μ) (f := fun _ ↦ (1 : ℝ≥0∞))
        measurable_const (ENNReal.ofReal r)
      simpa using this
    have := measurableSet_le h1 (h2.const_mul (ENNReal.ofReal α))
    convert this using 1
    ext q; simp [hr.1, hr.2]
  · have : {q : M | 0 < (r : ℝ) → (r : ℝ) ≤ 3 / 4 →
        ∫⁻ y in eball q (ENNReal.ofReal r), ENNReal.ofReal (h y) ∂μ ≤
          ENNReal.ofReal α * μ (eball q (ENNReal.ofReal r))} = univ := by
      ext q; simp only [mem_ofPred_eq, mem_univ, iff_true]
      intro h1 h2; exact absurd ⟨h1, h2⟩ hr
    rw [this]; exact MeasurableSet.univ

end Measurability

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M]

/-- **Weak-(1,1) bound for the maximal function** (P2). -/
theorem measure_diff_maxGood_le (hn : 2 ≤ n) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : 16 * κ ≤ 1) (hRic : RicciGE n M (-κ)) {h : M → ℝ}
    (hh : Measurable h) {α : ℝ} (hα : 0 < α) (p : M) :
    μ (eball p (ENNReal.ofReal (1 / 4)) \ maxGood μ h α p) ≤
      ENNReal.ofReal (vitaliConst n / α) * ∫⁻ y in eball p 1, ENNReal.ofReal (h y) ∂μ := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  set bad := eball p (ENNReal.ofReal (1 / 4)) \ maxGood μ h α p with hbad
  set f : M → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (h y)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp hh
  -- a bad radius at each bad point
  have hex : ∀ q, ∃ r : ℝ, q ∈ bad → 0 < r ∧ r ≤ 3 / 4 ∧
      ENNReal.ofReal α * μ (eball q (ENNReal.ofReal r)) <
        ∫⁻ y in eball q (ENNReal.ofReal r), f y ∂μ := by
    intro q
    by_cases hq : q ∈ bad
    · obtain ⟨hqp, hqg⟩ := hq
      have : ¬ ∀ r : ℚ, 0 < (r : ℝ) → (r : ℝ) ≤ 3 / 4 →
          ∫⁻ y in eball q (ENNReal.ofReal r), ENNReal.ofReal (h y) ∂μ ≤
            ENNReal.ofReal α * μ (eball q (ENNReal.ofReal r)) := fun H ↦ hqg ⟨hqp, H⟩
      push Not at this
      obtain ⟨r, h1, h2, h3⟩ := this
      exact ⟨r, fun _ ↦ ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h ↦ absurd h hq⟩
  choose r hr using hex
  -- Vitali selection
  obtain ⟨u, hubad, hudisj, hucov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement
      (fun q ↦ eball q (ENNReal.ofReal (r q))) bad r 2 one_lt_two
      (fun q hq ↦ (hr q hq).1.le) (3 / 4) (fun q hq ↦ (hr q hq).2.1)
      (fun q hq ↦ ⟨q, mem_eball_self (ENNReal.ofReal_pos.2 (hr q hq).1)⟩)
  have hucount : u.Countable := hudisj.countable_of_nonempty_interior fun q hq ↦ by
    rw [isOpen_eball.interior_eq]
    exact ⟨q, mem_eball_self (ENNReal.ofReal_pos.2 (hr q (hubad hq)).1)⟩
  have : Countable u := hucount.to_subtype
  -- covering of the bad set by the enlargements
  have hcov : bad ⊆ ⋃ b ∈ u, eball b (ENNReal.ofReal (5 * r b)) := by
    intro x hx
    obtain ⟨b, hb, ⟨z, hza, hzb⟩, hrab⟩ := hucov x hx
    refine mem_iUnion₂.2 ⟨b, hb, ?_⟩
    have hrx := hr x hx
    rw [mem_eball] at hza hzb ⊢
    have hxx : edist x x = 0 := edist_self x
    calc edist x b ≤ edist x z + edist z b := edist_triangle _ _ _
      _ < ENNReal.ofReal (r x) + ENNReal.ofReal (r b) := by
          refine ENNReal.add_lt_add_of_lt_of_le (lt_of_lt_of_le hzb le_top).ne ?_ hzb.le
          rw [edist_comm]; exact hza
      _ ≤ ENNReal.ofReal (5 * r b) := by
          rw [← ENNReal.ofReal_add hrx.1.le (hr b (hubad hb)).1.le]
          exact ENNReal.ofReal_le_ofReal (by linarith [(hr b (hubad hb)).1])
  -- per-ball estimate
  set D : ℝ := bgDoublingConst n * 5 ^ n
  have hD : 0 ≤ D := by have := bgDoublingConst_pos n; positivity
  have hball : ∀ b ∈ u, μ (eball b (ENNReal.ofReal (5 * r b))) ≤
      ENNReal.ofReal (vitaliConst n / α) * ∫⁻ y in eball b (ENNReal.ofReal (r b)), f y ∂μ := by
    intro b hb
    have hrb := hr b (hubad hb)
    have h1 := measure_eball_le_mul_pow (ρ₂ := 5 * r b) (by omega) hμ hκ hRic b hrb.1
      (by linarith [hrb.1]) (by nlinarith [hrb.1, hrb.2.1])
    rw [mul_div_assoc, div_self hrb.1.ne', mul_one] at h1
    have h2 : μ (eball b (ENNReal.ofReal (r b))) ≤
        (∫⁻ y in eball b (ENNReal.ofReal (r b)), f y ∂μ) / ENNReal.ofReal α := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hα)) (Or.inl ENNReal.ofReal_ne_top),
        mul_comm]
      exact hrb.2.2.le
    calc _ ≤ ENNReal.ofReal D * μ (eball b (ENNReal.ofReal (r b))) := h1
      _ ≤ ENNReal.ofReal D * ((∫⁻ y in eball b (ENNReal.ofReal (r b)), f y ∂μ) /
            ENNReal.ofReal α) := by gcongr
      _ = _ := by
          rw [ENNReal.ofReal_div_of_pos hα, div_eq_mul_inv, div_eq_mul_inv]
          simp only [vitaliConst, D]
          ring
  -- countable additivity
  have hsub : ∀ b ∈ u, eball b (ENNReal.ofReal (r b)) ⊆ eball p 1 := by
    intro b hb y hy
    have hb1 := (hubad hb).1
    have hrb := hr b (hubad hb)
    rw [mem_eball] at hy hb1 ⊢
    calc edist y p ≤ edist y b + edist b p := edist_triangle _ _ _
      _ < ENNReal.ofReal (r b) + ENNReal.ofReal (1 / 4) := ENNReal.add_lt_add hy hb1
      _ ≤ 1 := by
          rw [← ENNReal.ofReal_add hrb.1.le (by norm_num), ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by linarith [hrb.2.1])
  calc μ bad ≤ μ (⋃ b ∈ u, eball b (ENNReal.ofReal (5 * r b))) := measure_mono hcov
    _ ≤ ∑' b : u, μ (eball (b : M) (ENNReal.ofReal (5 * r b))) :=
        measure_biUnion_le μ hucount _
    _ ≤ ∑' b : u, ENNReal.ofReal (vitaliConst n / α) *
          ∫⁻ y in eball (b : M) (ENNReal.ofReal (r b)), f y ∂μ :=
        tsum_le_tsum fun b ↦ hball b b.2
    _ = ENNReal.ofReal (vitaliConst n / α) *
          ∫⁻ y in ⋃ b : u, eball (b : M) (ENNReal.ofReal (r b)), f y ∂μ := by
        rw [ENNReal.tsum_mul_left, lintegral_iUnion (fun _ ↦ measurableSet_eball)]
        intro b b' hbb'
        exact hudisj b.2 b'.2 (fun h ↦ hbb' (Subtype.ext h))
    _ ≤ _ := by
        gcongr
        exact iUnion_subset fun b ↦ hsub b b.2

/-- At a good point every average of `h` over `B_s(q)`, `s ∈ (0, 3/8]`, is at most
`α · splitDoubling n`. -/
theorem setLIntegral_le_of_mem_maxGood (hn : 1 ≤ n) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hRic : RicciGE n M (-κ)) {h : M → ℝ} {α : ℝ} (hα : 0 ≤ α) {p q : M}
    (hq : q ∈ maxGood μ h α p) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 3 / 8) :
    ∫⁻ y in eball q (ENNReal.ofReal s), ENNReal.ofReal (h y) ∂μ ≤
      ENNReal.ofReal (α * splitDoubling n) * μ (eball q (ENNReal.ofReal s)) := by
  obtain ⟨r, hsr, hr2⟩ := exists_rat_btwn (show s < 2 * s by linarith)
  have hr0 : (0 : ℝ) < r := hs.trans hsr
  have hgood := hq.2 r hr0 (by linarith)
  have hdoub := measure_eball_le_doubling hn hμ hκ hRic hs (by nlinarith) q
  calc ∫⁻ y in eball q (ENNReal.ofReal s), ENNReal.ofReal (h y) ∂μ
      ≤ ∫⁻ y in eball q (ENNReal.ofReal r), ENNReal.ofReal (h y) ∂μ :=
        lintegral_mono_set (eball_subset_eball (ENNReal.ofReal_le_ofReal hsr.le))
    _ ≤ ENNReal.ofReal α * μ (eball q (ENNReal.ofReal r)) := hgood
    _ ≤ ENNReal.ofReal α * μ (eball q (ENNReal.ofReal (2 * s))) := by
        gcongr
    _ ≤ ENNReal.ofReal α * (ENNReal.ofReal (splitDoubling n) * μ (eball q (ENNReal.ofReal s))) := by
        gcongr
    _ = _ := by rw [ENNReal.ofReal_mul hα, mul_assoc]

end IntermediateCurvature
