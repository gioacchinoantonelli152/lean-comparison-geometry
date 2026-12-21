module

public import RicciGeometry.Comparison.ComponentReduction
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Integral.Average

/-!
# The weak-(1,1) bound for the local maximal function (lecture notes, Lemma 14.7, p. 85)

Lecture notes, Lemma 14.7 (p. 85): for `F ∈ L¹(M)` and `R > 0`,
`𝓜F(x) := sup_{0 < s ≤ 2R} ⨍_{B_s(x)} |F| dm`, and for every `t > 0`
`t |{x ∈ B_R(p) : 𝓜F(x) > t}| ≤ C ∫_M |F| dm`, `C = C(n, kR²)` ("as usual": the standing
hypotheses of §14.3, complete `M`, `Ric ≥ (n − 1)k`, `k ≤ 0`).

Readings: `|·|` is the (outer) measure `μ S` of an arbitrary set; open balls
`B_s(x) = eball x (ofReal s)`; the average `⨍_{B} |F|` is the extended-real average
`⨍⁻ y in B, ‖F y‖ₑ ∂μ = (∫⁻_B |F|) / μ(B)`; `𝓜F` takes values in `[0, ∞]`.

* `localMaximalFunction μ F R x`: the notes' `𝓜F(x)` (literal transcription);
* `measure_lt_localMaximalFunction_le`: the covering argument on a pseudo-extended-metric measure
  space (balls measurable), assuming the doubling inequality `μ(B_{2s}) ≤ K μ(B_s)` at radii
  `0 < s ≤ 4R`; constant `K²`. No integrability or separability is assumed: the Vitali subfamily
  is countable because its balls carry positive `|F|`-mass (when `∫|F| < ∞`);
* `IsLocallyDoubling.exists_measure_lt_localMaximalFunction_le`: Lemma 14.7 on a locally doubling
  metric measure space (Definition 9.2), `C = C(R)`;
* **`measure_lt_localMaximalFunction_le_of_ricciGE`** (Lemma 14.7): complete Riemannian `Mⁿ`,
  `n ≥ 1`, `Ric ≥ (n − 1)k`, `k ≤ 0`, `F ∈ L¹`, with `C = maximalConst n (kR²)` explicit.

The notes' proof covers `{𝓜F > t} ∩ B_R(p)` by the 5-fold enlargements of a Vitali subfamily; here
the 3-fold enlargements suffice, since the set is covered by the centres of the selected balls.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal

namespace RicciGeometry

section MetricMeasure

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]

/-- **The local maximal function** (lecture notes, Lemma 14.7, p. 85):
`𝓜F(x) := sup_{0 < s ≤ 2R} ⨍_{B_s(x)} |F| dm`, with values in `[0, ∞]`. -/
def localMaximalFunction (μ : Measure X) (F : X → ℝ) (R : ℝ) (x : X) : ℝ≥0∞ :=
  ⨆ s ∈ Ioc (0 : ℝ) (2 * R), ⨍⁻ y in eball x (ENNReal.ofReal s), ‖F y‖ₑ ∂μ

variable [OpensMeasurableSpace X]

/-- **Weak-(1,1) bound for the local maximal function, quantitative form.** If
`μ(B_{2s}(x)) ≤ K μ(B_s(x))` for every `x` and `0 < s ≤ 4R`, then for every `p` and `t > 0`,
`t μ{x ∈ B_R(p) : 𝓜F(x) > t} ≤ K² ∫ |F| dμ`. -/
theorem measure_lt_localMaximalFunction_le {μ : Measure X} {R : ℝ} {K : ℝ≥0∞}
    (hK : ∀ x : X, ∀ s : ℝ, 0 < s → s ≤ 4 * R →
      μ (eball x (ENNReal.ofReal (2 * s))) ≤ K * μ (eball x (ENNReal.ofReal s)))
    (F : X → ℝ) (p : X) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t *
        μ {x | x ∈ eball p (ENNReal.ofReal R) ∧ ENNReal.ofReal t < localMaximalFunction μ F R x} ≤
      K ^ 2 * ∫⁻ x, ‖F x‖ₑ ∂μ := by
  set E := {x | x ∈ eball p (ENNReal.ofReal R) ∧
    ENNReal.ofReal t < localMaximalFunction μ F R x} with hE
  set B : X → ℝ → Set X := fun x s ↦ eball x (ENNReal.ofReal s) with hB
  have ht' : (0 : ℝ≥0∞) < ENNReal.ofReal t := ENNReal.ofReal_pos.2 ht
  -- selection of a radius at each point of `E`
  have hsel : ∀ x ∈ E, ∃ s : ℝ, 0 < s ∧ s ≤ 2 * R ∧
      ENNReal.ofReal t < ⨍⁻ y in B x s, ‖F y‖ₑ ∂μ := by
    intro x hx
    have h := hx.2
    simp only [localMaximalFunction, lt_iSup_iff] at h
    obtain ⟨s, ⟨hs0, hs2⟩, hs⟩ := h
    exact ⟨s, hs0, hs2, hs⟩
  choose! r hr0 hr2 hravg using hsel
  -- consequences of `⨍_{B} |F| > t`
  have hball : ∀ x ∈ E, 0 < μ (B x (r x)) ∧
      ENNReal.ofReal t * μ (B x (r x)) ≤ ∫⁻ y in B x (r x), ‖F y‖ₑ ∂μ ∧
      0 < ∫⁻ y in B x (r x), ‖F y‖ₑ ∂μ := by
    intro x hx
    have h := hravg x hx
    rw [setLAverage_eq] at h
    refine ⟨pos_iff_ne_zero.2 fun h0 ↦ ?_, ENNReal.mul_le_of_le_div h.le,
      pos_iff_ne_zero.2 fun h0 ↦ ?_⟩
    · rw [Measure.restrict_eq_zero.2 h0, lintegral_zero_measure, ENNReal.zero_div] at h
      exact (not_lt_zero h).elim
    · rw [h0, ENNReal.zero_div] at h
      exact (not_lt_zero h).elim
  -- the trivial cases
  by_cases hI : ∫⁻ x, ‖F x‖ₑ ∂μ = ⊤
  · by_cases hK0 : K = 0
    · have hE0 : E = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx ↦ ?_
        have h1 := hK x (r x) (hr0 x hx) (by linarith [hr2 x hx, hr0 x hx])
        rw [hK0, zero_mul, nonpos_iff_eq_zero] at h1
        have h2 : μ (B x (r x)) = 0 := measure_mono_null
          (eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith [hr0 x hx]))) h1
        exact (hball x hx).1.ne' h2
      rw [hE0, measure_empty, mul_zero]
      exact bot_le
    · rw [hI, ENNReal.mul_top (pow_ne_zero 2 hK0)]
      exact le_top
  -- Vitali covering with `τ = 2`
  obtain ⟨u, huE, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun x ↦ B x (r x)) E r 2 one_lt_two (fun a ha ↦ (hr0 a ha).le) (2 * R) hr2
    (fun a ha ↦ ⟨a, mem_eball_self (ENNReal.ofReal_pos.2 (hr0 a ha))⟩)
  -- `E` is covered by the threefold enlargements
  have hEcov : E ⊆ ⋃ b ∈ u, B b (3 * r b) := by
    intro a ha
    obtain ⟨b, hbu, ⟨z, hza, hzb⟩, hab⟩ := hcov a ha
    refine mem_iUnion₂.2 ⟨b, hbu, ?_⟩
    have hb0 := hr0 b (huE hbu)
    have ha0 := hr0 a ha
    simp only [hB, mem_eball] at hza hzb ⊢
    calc edist a b ≤ edist a z + edist z b := edist_triangle _ _ _
      _ < ENNReal.ofReal (r a) + ENNReal.ofReal (r b) :=
          ENNReal.add_lt_add (by rwa [edist_comm]) hzb
      _ = ENNReal.ofReal (r a + r b) := (ENNReal.ofReal_add ha0.le hb0.le).symm
      _ ≤ ENNReal.ofReal (3 * r b) := ENNReal.ofReal_le_ofReal (by linarith)
  -- countability of the subfamily
  set ν := μ.withDensity fun y ↦ ‖F y‖ₑ with hν
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity hI
  have hdisj' : Pairwise (Function.onFun Disjoint fun b : u ↦ B b.1 (r b.1)) :=
    fun a b hab ↦ hdisj a.2 b.2 (Subtype.coe_injective.ne hab)
  have hmeas : ∀ b : u, MeasurableSet (B b.1 (r b.1)) := fun _ ↦ isOpen_eball.measurableSet
  have hcount : u.Countable := by
    have h := Measure.countable_meas_pos_of_disjoint_iUnion (μ := ν) hmeas hdisj'
    have huniv : {b : u | 0 < ν (B b.1 (r b.1))} = univ := by
      refine eq_univ_of_forall fun b ↦ ?_
      show 0 < ν (B b.1 (r b.1))
      rw [hν, withDensity_apply _ (hmeas b)]
      exact (hball b.1 (huE b.2)).2.2
    rw [huniv] at h
    exact Set.countable_coe_iff.1 (Set.countable_univ_iff.1 h)
  have : Countable u := hcount.to_subtype
  -- the enlargement bound `μ(B_{3r}) ≤ K² μ(B_r)`
  have henl : ∀ b ∈ u, μ (B b (3 * r b)) ≤ K ^ 2 * μ (B b (r b)) := by
    intro b hb
    have hb0 := hr0 b (huE hb)
    have hb2 := hr2 b (huE hb)
    have h1 := hK b (r b) hb0 (by linarith)
    have h2 := hK b (2 * r b) (by linarith) (by linarith)
    calc μ (B b (3 * r b)) ≤ μ (B b (2 * (2 * r b))) :=
          measure_mono (eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith)))
      _ ≤ K * (K * μ (B b (r b))) := h2.trans (by gcongr)
      _ = K ^ 2 * μ (B b (r b)) := by ring
  calc ENNReal.ofReal t * μ E
      ≤ ENNReal.ofReal t * ∑' b : u, μ (B b.1 (3 * r b.1)) := by
        gcongr
        exact (measure_mono hEcov).trans (measure_biUnion_le μ hcount _)
    _ ≤ ENNReal.ofReal t * ∑' b : u, K ^ 2 * μ (B b.1 (r b.1)) := by
        gcongr with b
        exact henl b.1 b.2
    _ = K ^ 2 * ∑' b : u, ENNReal.ofReal t * μ (B b.1 (r b.1)) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        ring
    _ ≤ K ^ 2 * ∑' b : u, ∫⁻ y in B b.1 (r b.1), ‖F y‖ₑ ∂μ := by
        gcongr with b
        exact (hball b.1 (huE b.2)).2.1
    _ = K ^ 2 * ∫⁻ y in ⋃ b : u, B b.1 (r b.1), ‖F y‖ₑ ∂μ := by
        rw [lintegral_iUnion hmeas hdisj']
    _ ≤ K ^ 2 * ∫⁻ x, ‖F x‖ₑ ∂μ := by
        exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _

/-- **Lemma 14.7 on a locally doubling metric measure space** (lecture notes, p. 85; Def 9.2).
For every `R > 0` there is `C = C(R)` such that for all `F`, `p` and `t > 0`,
`t μ{x ∈ B_R(p) : 𝓜F(x) > t} ≤ C ∫ |F| dμ`. -/
theorem IsLocallyDoubling.exists_measure_lt_localMaximalFunction_le {μ : Measure X}
    (hD : IsLocallyDoubling μ) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, ∀ (F : X → ℝ) (p : X) (t : ℝ), 0 < t →
      ENNReal.ofReal t *
          μ {x | x ∈ eball p (ENNReal.ofReal R) ∧
            ENNReal.ofReal t < localMaximalFunction μ F R x} ≤
        ENNReal.ofReal C * ∫⁻ x, ‖F x‖ₑ ∂μ := by
  obtain ⟨C₀, hC₀⟩ := hD (5 * R) (by positivity)
  refine ⟨(ENNReal.ofReal C₀ ^ 2).toReal, fun F p t ht ↦ ?_⟩
  rw [ENNReal.ofReal_toReal (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  exact measure_lt_localMaximalFunction_le
    (fun x s hs hsR ↦ hC₀ x s hs (by linarith)) F p ht

end MetricMeasure

section Manifold

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The explicit constant of Lemma 14.7, as a function of `n` and `a = k R²`:
`C(n, a) = (2ⁿ cosh(√(−64a))ⁿ⁻¹)²` (the square of the doubling constant at scale `4R`). -/
def maximalConst (n : ℕ) (a : ℝ) : ℝ := (2 ^ n * Real.cosh √(-64 * a) ^ (n - 1)) ^ 2

theorem maximalConst_pos (n : ℕ) (a : ℝ) : 0 < maximalConst n a := by
  unfold maximalConst
  have := Real.cosh_pos √(-64 * a)
  positivity

open Manifold Bundle IntermediateCurvature
open scoped Manifold ContDiff

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- **Lemma 14.7 (weak-(1,1) bound for the local maximal function)** (lecture notes, p. 85).
Let `(Mⁿ, g)`, `n ≥ 1`, be complete with `Ric ≥ (n − 1)k`, `k ≤ 0`, and Riemannian volume `μ`.
For `F ∈ L¹(M)`, `R > 0`, every `p` and every `t > 0`,
`t |{x ∈ B_R(p) : 𝓜F(x) > t}| ≤ C ∫_M |F| dμ`, with `C = maximalConst n (k R²)`. -/
theorem measure_lt_localMaximalFunction_le_of_ricciGE [CompleteSpace M] (hn : 1 ≤ n) {k : ℝ}
    (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {F : M → ℝ} (hF : Integrable F μ) (p : M) {R : ℝ}
    (hR : 0 < R) {t : ℝ} (ht : 0 < t) :
    t * μ.real {x | x ∈ eball p (ENNReal.ofReal R) ∧
        ENNReal.ofReal t < localMaximalFunction μ F R x} ≤
      maximalConst n (k * R ^ 2) * ∫ x, |F x| ∂μ := by
  -- `R > 0` is a hypothesis of the notes; the proof does not need it.
  have _hR := hR
  have hK : maximalConst n (k * R ^ 2) = doublingConst n k (4 * R) ^ 2 := by
    rw [maximalConst, doublingConst, show -k * (2 * (4 * R)) ^ 2 = -64 * (k * R ^ 2) by ring]
  have h := measure_lt_localMaximalFunction_le (μ := μ) (R := R)
    (K := ENNReal.ofReal (doublingConst n k (4 * R)))
    (fun x s hs hsR ↦ measure_eball_two_mul_le hn hk hRic hμ x hs hsR) F p ht
  rw [← ENNReal.ofReal_pow (doublingConst_pos _ _ _).le, ← hK,
    ← ofReal_integral_norm_eq_lintegral_enorm hF] at h
  have hrhs : ENNReal.ofReal (maximalConst n (k * R ^ 2)) *
      ENNReal.ofReal (∫ x, ‖F x‖ ∂μ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have h' := ENNReal.toReal_mono hrhs h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le,
    ENNReal.toReal_ofReal (maximalConst_pos _ _).le,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)] at h'
  simpa only [measureReal_def, Real.norm_eq_abs] using h'

end Manifold

end RicciGeometry
