module

public import IntermediateCurvature.Analysis.Prop31
public import IntermediateCurvature.Conditional.Inputs
public import IntermediateCurvature.Conditional.BGDischarge
public import IntermediateCurvature.Statement.ExistsIsRiemannianVolume

/-!
# Proposition 3.1 (paper form) and Corollary 3.2 (`Cor32Input`), CONDITIONAL

* `prop31`: **Proposition 3.1** in the paper's form: harmonic `u¹, …, u^{m+1}`, smooth on
  `B_{4r}(x)`, with `|∇u^a| ≤ C₀` on `B_{2r}(x)` and (5) for `η ≤ η(n,m)`, `Ric ≥ -κ² r⁻²`
  (`0 ≤ κ ≤ 1`, global) and `C_{m+1} ≥ σ²` on `B_{2r}(x)` give `σ² r² ≤ C(n,m)`. It is proved
  from `prop31_core` **relative to the named input `BGCompareInput`** (Bishop–Gromov at comparable
  radii, `Conditional/Inputs.lean`), which supplies the doubling `Vol B_{2r} ≤ D Vol B_r` used by
  the paper. Harmonicity and the gradient bound are hypotheses (as in the paper) but are not used.
  The constants `eta31 n Dbg`, `C31 n m Dbg` depend only on `n, m` and the
  constant function `Dbg` of the named input.
* `HarmonicSplittingInput`: CONDITIONAL INPUT, exact transcription of **Proposition 2.2**
  (Cheeger–Colding harmonic splitting maps), with (5) as a lower Lebesgue integral.
* `cor32Input_of_inputs`: **Corollary 3.2**, i.e. the named input `Cor32Input` of the conditional
  proof of Theorem 1.2, from `HarmonicSplittingInput` and `BGCompareInput`, with universe-free
  constants `εH = εP(n, m+1, eta31 n Dbg)`, `CH = √(C31 n m Dbg) + 1`.

Nothing here is the completed Theorem 1.2. Both inputs have since been discharged:
`Conditional.bgCompareInput` (`Conditional/BGDischarge.lean`) and `harmonicSplittingInput`
(`Splitting/Prop22.lean`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function VectorField MeasureTheory Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

/-! ### Localization: smooth functions on `B_{4r}` agree near `B_{2r}` with global ones -/

section Localize

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

local notation "cov" => CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
private lemma rgrad_congr_of_eventuallyEq {v w : M → ℝ} {y : M} (h : w =ᶠ[𝓝 y] v) :
    rgrad (E := 𝔼 n) w y = rgrad (E := 𝔼 n) v y := by
  rw [eq_rgrad_iff]
  intro z
  rw [inner_rgrad, mvfderiv_congr_of_eventuallyEq h z]

/-- If `w` is smooth and agrees with `v` near `y`, the gradients and Hessians agree at `y`. -/
lemma rhess_congr_of_eventuallyEq {v w : M → ℝ} {y : M} (hw : CMDiff ∞ w)
    (h : w =ᶠ[𝓝 y] v) : rhess (𝔼 n) w y = rhess (𝔼 n) v y := by
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hev : ∀ᶠ y' in 𝓝 y, rgrad (E := 𝔼 n) w y' = rgrad (E := 𝔼 n) v y' :=
    h.eventually_nhds.mono fun y' hy' ↦ rgrad_congr_of_eventuallyEq hy'
  have hwd : MDiffAt (T% (rgrad (E := 𝔼 n) w)) y :=
    (contMDiff_rgrad_nat hw 1 y).mdifferentiableAt one_ne_zero
  have hvd : MDiffAt (T% (rgrad (E := 𝔼 n) v)) y :=
    hwd.congr_of_eventuallyEq (hev.mono fun y' hy' ↦ by simp only [hy'])
  show cov (rgrad (E := 𝔼 n) w) y = cov (rgrad (E := 𝔼 n) v) y
  exact ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M).isCovariantDerivativeOn
    (s := univ)).congr_of_eventuallyEq hwd hvd univ_mem hev

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M] [CompleteSpace M]

/-- A function smooth on `B_{4r}(x)` agrees near every point of `B_{2r}(x)` with a smooth
function on `M`. -/
theorem exists_global_of_contMDiffOn (x : M) {r : ℝ} (hr : 0 < r) {v : M → ℝ}
    (hv : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ v (eball x (ENNReal.ofReal (4 * r)))) :
    ∃ w : M → ℝ, CMDiff ∞ w ∧ ∀ y ∈ eball x (ENNReal.ofReal (2 * r)), w =ᶠ[𝓝 y] v := by
  obtain ⟨f, hfs, -, hf1, hft, -, -⟩ := exists_smooth_cutoff (E := 𝔼 n) x (r := 2 * r)
    (by positivity)
  rw [show 2 * (2 * r) = 4 * r by ring] at hft
  refine ⟨fun y ↦ f y * v y, fun z ↦ ?_, fun y hy ↦ ?_⟩
  · by_cases hz : z ∈ eball x (ENNReal.ofReal (4 * r))
    · exact (hfs z).mul (hv.contMDiffAt (isOpen_eball.mem_nhds hz))
    · have hz' : z ∉ tsupport f := fun h ↦ hz (hft h)
      refine contMDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz'] with w hw
      simp [hw]
  · filter_upwards [isOpen_eball.mem_nhds hy] with w hw
    rw [hf1 w (eball_subset_closedEBall hw), one_mul]

end Localize

/-! ### Proposition 3.1, paper form -/

section Paper

/-- The doubling constant extracted from `BGCompareInput` at `Λ = 4`: `max 1 (D(n,4) 2ⁿ)`. -/
def D31 (n : ℕ) (Dbg : ℕ → ℝ → ℝ) : ℝ := max 1 (Dbg n 4 * 2 ^ n)

/-- `η(n,m)` of Proposition 3.1 (independent of `m`). -/
def eta31 (n : ℕ) (Dbg : ℕ → ℝ → ℝ) : ℝ := etaCore (D31 n Dbg)

/-- `C(n,m)` of Proposition 3.1. -/
def C31 (n m : ℕ) (Dbg : ℕ → ℝ → ℝ) : ℝ := CCore n (m + 1) (D31 n Dbg)

lemma one_le_D31 (n : ℕ) (Dbg : ℕ → ℝ → ℝ) : 1 ≤ D31 n Dbg := le_max_left _ _

lemma eta31_pos (n : ℕ) (Dbg : ℕ → ℝ → ℝ) : 0 < eta31 n Dbg := by
  have := one_le_D31 n Dbg
  unfold eta31 etaCore; positivity

lemma C31_nonneg (n m : ℕ) (Dbg : ℕ → ℝ → ℝ) : 0 ≤ C31 n m Dbg := by
  have := one_le_D31 n Dbg
  have := fieldConst_nonneg n (m + 1)
  unfold C31 CCore; positivity

open Conditional in
/-- **Proposition 3.1** (paper form), CONDITIONAL on the named input `BGCompareInput` (which
supplies the Bishop–Gromov doubling used in the paper's proof).

Deviation: the Ricci bound `Ric ≥ -κ² r⁻²` is assumed **globally** rather than on
`B_{2r}(x)`. This makes the statement weaker than the paper's and is harmless: the sole consumer is
Corollary 3.2 (`cor32Input_of_inputs`), whose Ricci hypothesis is global in the paper too.
Only `0 ≤ C31 n m Dbg` is exported: `C31` contains the chosen bound `matBound`, which
is only known to be `≥ 0`; downstream constants use `√(C31 n m Dbg) + 1 > 0`. -/
theorem prop31 {Dbg : ℕ → ℝ → ℝ} (hBG : BGCompareInput.{u} Dbg) (n m : ℕ) (hn : 2 ≤ n)
    (_hm : m ≤ n - 2) :
    0 < eta31 n Dbg ∧ 0 ≤ C31 n m Dbg ∧
    ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
      [CompleteSpace M],
      ∀ μ : Measure M, IsRiemannianVolume n M μ →
      ∀ (x : M) (r σ κ : ℝ), 0 < r → 0 ≤ κ → κ ≤ 1 → RicciGE n M (-(κ ^ 2 / r ^ 2)) →
      IntermediateCurvatureGEOn n M (m + 1) (σ ^ 2) (eball x (ENNReal.ofReal (2 * r))) →
      ∀ (C₀ η : ℝ) (u : Fin (m + 1) → M → ℝ),
        (∀ a, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (u a) (eball x (ENNReal.ofReal (4 * r)))) →
        (∀ a, ∀ y ∈ eball x (ENNReal.ofReal (4 * r)), rlap (𝔼 n) (u a) y = 0) →
        (∀ a, ∀ y ∈ eball x (ENNReal.ofReal (2 * r)), ‖rgrad (E := 𝔼 n) (u a) y‖ ≤ C₀) →
        0 ≤ η → η ≤ eta31 n Dbg → SplittingBound (n := n) μ u x r η →
        σ ^ 2 * r ^ 2 ≤ C31 n m Dbg := by
  refine ⟨eta31_pos n Dbg, C31_nonneg n m Dbg, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ _ μ hμ x r σ κ hr hκ0 hκ1 hRic hcurv C₀ η u hus _ _ hη0 hη hsplit
  obtain ⟨hD0, hBG'⟩ := hBG n hn 4 (by norm_num)
  -- the doubling from Bishop–Gromov
  have hdoub : μ (eball x (ENNReal.ofReal (2 * r))) ≤
      ENNReal.ofReal (D31 n Dbg) * μ (eball x (ENNReal.ofReal r)) := by
    have hk : 0 ≤ κ ^ 2 / r ^ 2 := by positivity
    have hΛ : κ ^ 2 / r ^ 2 * (2 * r) ^ 2 ≤ 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg κ, mul_le_mul hκ1 hκ1 hκ0 zero_le_one]
    have h := hBG' M μ hμ (κ ^ 2 / r ^ 2) hk hRic x r (2 * r) hr (by linarith) hΛ
    rw [show 2 * r / r = 2 by field_simp] at h
    calc μ (eball x (ENNReal.ofReal (2 * r))) ≤ μ (closedEBall x (ENNReal.ofReal (2 * r))) :=
          measure_mono eball_subset_closedEBall
      _ ≤ ENNReal.ofReal (Dbg n 4 * 2 ^ n) * μ (eball x (ENNReal.ofReal r)) := h
      _ ≤ _ := by gcongr; exact le_max_right _ _
  -- global smooth replacements of the `u^a`
  choose w hws hwe using fun a ↦ exists_global_of_contMDiffOn x hr (hus a)
  have hsplit' : SplittingBound (n := n) μ w x r η := by
    unfold SplittingBound at hsplit ⊢
    refine le_of_eq_of_le ?_ hsplit
    refine setLIntegral_congr_fun isOpen_eball.measurableSet fun y hy ↦ ?_
    simp only [splitExcess]
    congr 3
    · funext a b
      simp only [gramField_apply, rgrad_congr_of_eventuallyEq (hwe a y hy),
        rgrad_congr_of_eventuallyEq (hwe b y hy)]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [rhess_congr_of_eventuallyEq (hws a) (hwe a y hy)]
  exact prop31_core hμ x hr (one_le_D31 n Dbg) hη0 hη hdoub hcurv hws hsplit'

end Paper

/-! ### Proposition 2.2 as a named input, and Corollary 3.2 -/

namespace Conditional

/-- CONDITIONAL INPUT — **Proposition 2.2** (harmonic splitting maps; Cheeger–Colding,
Cheeger–Naber Lemma 1.21(2)). For `1 ≤ k ≤ n` and `η > 0` there is `0 < ε(n,k,η) < 1` (and
`C(n) > 0`) such that: if `(M,g)` is complete (connected), `x ∈ M`, `r > 0`, `Ric ≥ -ε r⁻²` and
`B_r(x)` is `(k,ε)`-split, then there are harmonic `u = (u¹, …, u^k)` on `B_{4r}(x)` (smooth
there) with `|∇u^a| ≤ C(n)` on `B_{2r}(x)` and
`∫_{B_{2r}(x)} (|G - I|² + r² Σ_a |Hess u^a|²) ≤ η Vol B_{2r}(x)` (eq. (5)).

Notes: the integral form of (5) is equivalent to the paper's average form
`⨍_{B_{2r}(x)} … ≤ η` because `0 < Vol B_{2r}(x) < ∞` for the Riemannian volume. `[ConnectedSpace M]`
is an added hypothesis; it weakens the input (fewer manifolds are quantified over) and is harmless
since Theorem 1.2 is stated for connected `M`. -/
def HarmonicSplittingInput (εP : ℕ → ℕ → ℝ → ℝ) (CP : ℕ → ℝ) : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k ≤ n → ∀ η : ℝ, 0 < η →
    0 < εP n k η ∧ εP n k η < 1 ∧ 0 < CP n ∧
    ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
      [CompleteSpace M],
      ∀ μ : Measure M, IsRiemannianVolume n M μ →
      ∀ (x : M) (r : ℝ), 0 < r → RicciGE n M (-(εP n k η / r ^ 2)) →
      IsSplitBall k (εP n k η) r x →
      ∃ u : Fin k → M → ℝ,
        (∀ a, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (u a) (eball x (ENNReal.ofReal (4 * r)))) ∧
        (∀ a, ∀ y ∈ eball x (ENNReal.ofReal (4 * r)), rlap (𝔼 n) (u a) y = 0) ∧
        (∀ a, ∀ y ∈ eball x (ENNReal.ofReal (2 * r)), ‖rgrad (E := 𝔼 n) (u a) y‖ ≤ CP n) ∧
        SplittingBound (n := n) μ u x r η

/-- `ε_H(n,m) = ε(n, m+1, η(n,m))` of Corollary 3.2. -/
def εH32 (εP : ℕ → ℕ → ℝ → ℝ) (Dbg : ℕ → ℝ → ℝ) (n m : ℕ) : ℝ :=
  εP n (m + 1) (eta31 n Dbg)

/-- `C(n,m) = √(C₃.₁(n,m)) + 1` of Corollary 3.2. -/
def CH32 (Dbg : ℕ → ℝ → ℝ) (n m : ℕ) : ℝ := √(C31 n m Dbg) + 1

/-- **Corollary 3.2** = the named input `Cor32Input` (CONDITIONAL on Proposition 2.2 and on
Bishop–Gromov at comparable radii). -/
theorem cor32Input_of_inputs {εP : ℕ → ℕ → ℝ → ℝ} {CP : ℕ → ℝ} {Dbg : ℕ → ℝ → ℝ}
    (hP : HarmonicSplittingInput.{u} εP CP) (hBG : BGCompareInput.{u} Dbg) :
    Cor32Input.{u} (εH32 εP Dbg) (CH32 Dbg) := by
  intro n m hn hm
  have hk1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
  have hkn : m + 1 ≤ n := by omega
  obtain ⟨hε0, hε1, -, hP'⟩ := hP n (m + 1) hk1 hkn (eta31 n Dbg) (eta31_pos n Dbg)
  refine ⟨hε0, hε1, by unfold CH32; positivity, ?_⟩
  intro M _ _ _ _ _ _ _ _ x r σ hr hσ hRic hC hsplit
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ, hμ⟩ := exists_isRiemannianVolume (n := n) (M := M)
  obtain ⟨u, hus, huh, hug, hub⟩ := hP' M μ hμ x r hr hRic hsplit
  set κ := √(εH32 εP Dbg n m) with hκ
  have hκ2 : κ ^ 2 = εH32 εP Dbg n m := Real.sq_sqrt hε0.le
  have hκ1 : κ ≤ 1 := by
    rw [hκ, Real.sqrt_le_one]; exact hε1.le
  have hRic' : RicciGE n M (-(κ ^ 2 / r ^ 2)) := by rw [hκ2]; exact hRic
  have h := (prop31 hBG n m hn hm).2.2 M μ hμ x r σ κ hr (Real.sqrt_nonneg _) hκ1 hRic'
    (IntermediateCurvatureGE.on hC _) (CP n) (eta31 n Dbg) u hus huh hug
    (eta31_pos n Dbg).le le_rfl hub
  -- `σ r ≤ √C₃.₁`
  have hσr : σ * r ≤ √(C31 n m Dbg) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ σ * r)]
    exact Real.sqrt_le_sqrt (by rw [mul_pow]; exact h)
  unfold CH32
  rw [← div_eq_mul_inv, le_div_iff₀ hσ]
  have := Real.sqrt_nonneg (C31 n m Dbg)
  nlinarith

/-- **Corollary 3.2** = `Cor32Input`, CONDITIONAL only on Proposition 2.2: the Bishop–Gromov
input is discharged by the proved `bgCompareInput` (BG5). -/
theorem cor32Input_of_harmonicSplittingInput {εP : ℕ → ℕ → ℝ → ℝ} {CP : ℕ → ℝ}
    (hP : HarmonicSplittingInput.{u} εP CP) :
    Cor32Input.{u} (εH32 εP bgCompareConst) (CH32 bgCompareConst) :=
  cor32Input_of_inputs hP bgCompareInput

end Conditional

/-- **Proposition 3.1** (paper form), unconditional: `prop31` with the proved Bishop–Gromov
input `bgCompareInput`. As in `prop31`, the Ricci bound is global (deviation D1, weaker than the
paper's local hypothesis on `B_{2r}(x)`; harmless since the sole consumer is Corollary 3.2), and
only `0 ≤ C31` is exported. -/
theorem prop31_bg (n m : ℕ) (hn : 2 ≤ n) (hm : m ≤ n - 2) :
    0 < eta31 n Conditional.bgCompareConst ∧ 0 ≤ C31 n m Conditional.bgCompareConst ∧
    ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
      [CompleteSpace M],
      ∀ μ : Measure M, IsRiemannianVolume n M μ →
      ∀ (x : M) (r σ κ : ℝ), 0 < r → 0 ≤ κ → κ ≤ 1 → RicciGE n M (-(κ ^ 2 / r ^ 2)) →
      IntermediateCurvatureGEOn n M (m + 1) (σ ^ 2) (eball x (ENNReal.ofReal (2 * r))) →
      ∀ (C₀ η : ℝ) (u : Fin (m + 1) → M → ℝ),
        (∀ a, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (u a) (eball x (ENNReal.ofReal (4 * r)))) →
        (∀ a, ∀ y ∈ eball x (ENNReal.ofReal (4 * r)), rlap (𝔼 n) (u a) y = 0) →
        (∀ a, ∀ y ∈ eball x (ENNReal.ofReal (2 * r)), ‖rgrad (E := 𝔼 n) (u a) y‖ ≤ C₀) →
        0 ≤ η → η ≤ eta31 n Conditional.bgCompareConst → SplittingBound (n := n) μ u x r η →
        σ ^ 2 * r ^ 2 ≤ C31 n m Conditional.bgCompareConst :=
  prop31 Conditional.bgCompareInput.{u} n m hn hm

end IntermediateCurvature
