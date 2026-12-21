module

public import IntermediateCurvature.Splitting.Prop22Core
public import IntermediateCurvature.Splitting.EuclidFrame
public import IntermediateCurvature.Analysis.ChengYauPoisson
public import IntermediateCurvature.Analysis.BochnerPointwise

/-!
# Prop 4.4, the good harmonic map at the fixed scale (split-and-prop44 §4.6, P1)

**`exists_good_harmonic`** (F2 at scale `r = 4`): on a complete Riemannian `n`-manifold with
`Ric ≥ -δ` and a pointed `δ`-GH approximation `f : B̄_{δ⁻¹}(p) → B̄_{δ⁻¹}(0) ⊂ ℝᵏ`
(`1 ≤ k < n`), if `0 < δ ≤ harmDelta n k η₀` there are `b = (b¹,…,bᵏ) : M → ℝᵏ` with
* `b(p) = 0`, `b` smooth and harmonic on `B_16(p)`;
* `‖∇bᵃ‖ ≤ CP22 n` on `B_8(p)`;
* distortion `|d(x,y) - |b x - b y|| ≤ prop44Dis k η₀ δ` on `B̄_1(p)`;
* `∫_{B_1(p)} (|G - I|² + Σ_a |Hess bᵃ|²) ≤ prop44Def n η₀ · μ(B_1(p))`, `G_{ab} = ⟪∇bᵃ, ∇bᵇ⟫`.

Proof: E1 (`exists_splitFrame_of_ghClose_euclid`, `r = 4`, `T = δ⁻¹`) gives a split frame with
`Ψ = eucFrameErr 4 δ⁻¹ δ ≤ 2·10⁵ δ` and `L = δ⁻¹/16`; the Prop 2.2 core
(`exists_splitting_map_of_splitFrame`, `ε = 16δ`, `r = 4`) gives harmonic `u` with the gradient
bound on `B_8`, `SplittingBound` on `B_8` and `|uᵃ - halfDiffₐ| ≤ 4η₀` on `B_8`; then
`b = u - u(p)`. Distortion: `|bᵃ x - bᵃ y - (fᵃ x - fᵃ y)| ≤ 8(η₀ + Ψ)`, `‖w‖ ≤ Σ_a |wᵃ|` and the
GH distortion `δ`. Integral: `r² = 16 ≥ 1`, `B_1 ⊆ B_8` and doubling `μ(B_8) ≤ D(n) 8ⁿ μ(B_1)`.

Constants (universe-free; explicit up to the choice `cyB` via `coreEps`/`coreL`): `harmDelta n k η₀ = min (coreEps n k η₀ / (2·10⁵))
(1 / (16 (coreL n k η₀ + 100)))`, `prop44Dis k η₀ δ = 8k(η₀ + eucFrameErr 4 δ⁻¹ δ) + δ`,
`prop44Def n η₀ = η₀ · bgDoublingConst n · 8ⁿ`.

Deviations from the plan (§4.6 P1): the smallness of `δ` is the explicit hypothesis
`δ ≤ harmDelta n k η₀`; `prop44Dis` uses the factor `k` (`‖w‖ ≤ Σ|wᵃ|`) instead of `√k`;
`prop44Dis` takes no `n` argument and `prop44Def` no `k` argument.
-/

@[expose] public section

noncomputable section

open Set Filter Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff Topology RealInnerProductSpace

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### Constants -/

/-- The admissible size of `δ` in `exists_good_harmonic`. -/
def harmDelta (n k : ℕ) (η₀ : ℝ) : ℝ :=
  min (coreEps n k η₀ / (2 * 10 ^ 5)) (1 / (16 * (coreL n k η₀ + 100)))

/-- The distortion bound of the good harmonic map on `B̄_1(p)`. -/
def prop44Dis (k : ℕ) (η₀ δ : ℝ) : ℝ := 8 * k * (η₀ + eucFrameErr 4 δ⁻¹ δ) + δ

/-- The averaged defect bound of the good harmonic map on `B_1(p)`. -/
def prop44Def (n : ℕ) (η₀ : ℝ) : ℝ := η₀ * (bgDoublingConst n * 8 ^ n)

theorem harmDelta_pos {n k : ℕ} {η₀ : ℝ} (hη₀ : 0 < η₀) : 0 < harmDelta n k η₀ := by
  have := coreEps_pos (n := n) (k := k) hη₀
  have := coreL_pos n k η₀
  unfold harmDelta
  exact lt_min (by positivity) (by positivity)

/-- `eucFrameErr 4 δ⁻¹ δ ≤ 2·10⁵ δ` for `0 < δ ≤ 1`. -/
theorem eucFrameErr_four_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    eucFrameErr 4 δ⁻¹ δ ≤ 2 * 10 ^ 5 * δ := by
  have h1 : (40 * 4 + 7 * δ) ^ 2 / (δ⁻¹ / 4) = 4 * δ * (160 + 7 * δ) ^ 2 := by
    field_simp; ring
  have h2 : (160 + 7 * δ) ^ 2 ≤ 167 ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  unfold eucFrameErr
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_left h2 hδ.le]

/-- The consequences of `δ ≤ harmDelta n k η₀` used below. -/
theorem harmDelta_spec {n k : ℕ} {η₀ δ : ℝ} (hη₀ : 0 < η₀) (hδ : 0 < δ)
    (hδ1 : δ ≤ harmDelta n k η₀) :
    16 * δ ≤ coreEps n k η₀ ∧ eucFrameErr 4 δ⁻¹ δ ≤ coreEps n k η₀ ∧
      coreL n k η₀ ≤ δ⁻¹ / (4 * 4) ∧ 320 * 4 + 112 * δ ≤ δ⁻¹ ∧ δ * 8 ^ 2 ≤ 1 ∧ 1 ≤ δ⁻¹ := by
  have hE := coreEps_pos (n := n) (k := k) hη₀
  have hE1 := coreEps_le_one n k η₀
  have hL := le_coreL n k η₀
  have ha : δ ≤ coreEps n k η₀ / (2 * 10 ^ 5) := hδ1.trans (min_le_left _ _)
  have hb : δ ≤ 1 / (16 * (coreL n k η₀ + 100)) := hδ1.trans (min_le_right _ _)
  have hδ1' : δ ≤ 1 := by
    have : coreEps n k η₀ / (2 * 10 ^ 5) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  have hinv : 16 * (coreL n k η₀ + 100) ≤ δ⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hδ]
    rwa [one_div] at hb
  have hΨ := eucFrameErr_four_le hδ hδ1'
  refine ⟨by linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * 10 ^ 5)).1 ha],
    hΨ.trans (by linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * 10 ^ 5)).1 ha]),
    by rw [le_div_iff₀ (by norm_num)]; linarith, by linarith, by nlinarith, by linarith⟩

/-! ### Small helpers -/

/-- `‖w‖ ≤ Σ_a |wᵃ|` in `ℝᵏ`. -/
theorem norm_le_sum_abs {k : ℕ} (w : 𝔼 k) : ‖w‖ ≤ ∑ a, |w a| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (Finset.sum_nonneg fun a _ ↦ abs_nonneg _)]
  simp only [Real.norm_eq_abs, sq_abs]
  calc ∑ a, w a ^ 2 = ∑ a, |w a| ^ 2 := by simp
    _ ≤ (∑ a, |w a|) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun a _ ↦ abs_nonneg _

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- `Hess(u + c) = Hess u`. -/
theorem rhess_add_const_of_contMDiffAt [T2Space M] {u : M → ℝ} (c : ℝ) {z : M}
    (huz : CMDiffAt 2 u z) : rhess (𝔼 n) (fun w ↦ u w + c) z = rhess (𝔼 n) u z := by
  have hgr : rgrad (E := 𝔼 n) (fun w ↦ u w + c) =ᶠ[𝓝 z] rgrad (E := 𝔼 n) u := by
    filter_upwards [eventually_mdifferentiableAt huz] with w hw
    exact rgrad_add_const c hw
  have hG := mdifferentiableAt_rgrad (E := 𝔼 n) huz
  exact cov_congr (hG.congr_of_eventuallyEq (eventuallyEq_totalSpace hgr)) hG hgr

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **The good harmonic map** (Prop 4.4, F2 at the fixed scale `4`). -/
theorem exists_good_harmonic (hn : 2 ≤ n) (hμ : IsRiemannianVolume n M μ) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) {η₀ δ : ℝ} (hη₀ : 0 < η₀) (hδ : 0 < δ)
    (hδ1 : δ ≤ harmDelta n k η₀) (hRic : RicciGE n M (-δ)) {p : M}
    {f : MetricOf M → 𝔼 k} (hf : GHClose f (toMetricOf p) 0 δ⁻¹ δ) :
    ∃ b : Fin k → M → ℝ, (∀ a, b a p = 0) ∧
      (∀ a, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (b a) (eball p (ENNReal.ofReal 16))) ∧
      (∀ a, ∀ y ∈ eball p (ENNReal.ofReal 16), rlap (𝔼 n) (b a) y = 0) ∧
      (∀ a, ∀ y ∈ eball p (ENNReal.ofReal 8), ‖rgrad (E := 𝔼 n) (b a) y‖ ≤ CP22 n) ∧
      (∀ x ∈ closedEBall p 1, ∀ y ∈ closedEBall p 1,
        |(edist x y).toReal - ‖(WithLp.toLp 2 fun a ↦ b a x) - (WithLp.toLp 2 fun a ↦ b a y)‖| ≤
          prop44Dis k η₀ δ) ∧
      ∫⁻ y in eball p 1, ENNReal.ofReal (defectSq (gramField (E := 𝔼 n) b y) +
          ∑ a, hsNormSq (rhess (𝔼 n) (b a) y)) ∂μ ≤
        ENNReal.ofReal (prop44Def n η₀) * μ (eball p 1) := by
  obtain ⟨hε, hΨ, hL, hT, h64, hinv1⟩ := harmDelta_spec hη₀ hδ hδ1
  -- E1: the split frame
  obtain ⟨q₁, q₂, p₁, p₂, hF, hfr⟩ :=
    exists_splitFrame_of_ghClose_euclid (M := M) (r := 4) (by norm_num) hT hδ.le hf
  set Ψ := eucFrameErr 4 δ⁻¹ δ with hΨdef
  have hΨ0 : 0 ≤ Ψ := eucFrameErr_nonneg (by norm_num) (inv_nonneg.2 hδ.le) hδ.le
  -- Prop 2.2 core at scale 4
  have hRic' : RicciGE n M (-(16 * δ / 4 ^ 2)) := by
    rw [show 16 * δ / (4 : ℝ) ^ 2 = δ by ring]; exact hRic
  obtain ⟨u, hus, hul, hug, hub, hsup⟩ :=
    exists_splitting_map_of_splitFrame (by omega) hμ hk hkn.le hη₀ (by norm_num : (0 : ℝ) < 4)
      (by positivity) hε hΨ0 hΨ hL hRic' hF
  rw [show (4 : ℝ) * 4 = 16 by norm_num] at hus hul
  rw [show (2 : ℝ) * 4 = 8 by norm_num] at hug hsup
  have hub' : ∫⁻ y in eball p (ENNReal.ofReal 8), ENNReal.ofReal (splitExcess (n := n) u 4 y) ∂μ ≤
      ENNReal.ofReal η₀ * μ (eball p (ENNReal.ofReal 8)) := by
    have h := hub
    unfold SplittingBound at h
    rwa [show (2 : ℝ) * 4 = 8 by norm_num] at h
  have hsm : ∀ a, ∀ y ∈ eball p (ENNReal.ofReal 16), CMDiffAt ∞ (u a) y := fun a y hy ↦
    (hus a).contMDiffAt (isOpen_eball.mem_nhds hy)
  set b : Fin k → M → ℝ := fun a y ↦ u a y + -u a p with hbdef
  have hb8 : eball p (ENNReal.ofReal 8) ⊆ eball p (ENNReal.ofReal 16) :=
    eball_subset_eball (ENNReal.ofReal_le_ofReal (by norm_num))
  have hgrad : ∀ a, ∀ y ∈ eball p (ENNReal.ofReal 16),
      rgrad (E := 𝔼 n) (b a) y = rgrad (E := 𝔼 n) (u a) y := fun a y hy ↦
    rgrad_add_const _ ((hsm a y hy).mdifferentiableAt (by simp))
  -- membership facts for `B̄_1(p)`
  have hmem : ∀ x ∈ closedEBall p 1, x ∈ eball p (ENNReal.ofReal 8) ∧
      x ∈ closedEBall p (ENNReal.ofReal (40 * 4)) ∧
      toMetricOf x ∈ closedBall (toMetricOf p) δ⁻¹ := by
    intro x hx
    rw [mem_closedEBall] at hx
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_eball]
      refine hx.trans_lt ?_
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
    · rw [mem_closedEBall]
      exact hx.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))
    · rw [← mem_closedEBall_iff_toMetricOf (inv_nonneg.2 hδ.le), mem_closedEBall]
      exact hx.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hinv1)
  refine ⟨b, fun a ↦ by simp [hbdef], fun a ↦ (hus a).add contMDiffOn_const,
    fun a y hy ↦ ?_, fun a y hy ↦ ?_, fun x hx y hy ↦ ?_, ?_⟩
  · -- harmonic
    rw [show b a = fun w ↦ u a w + -u a p from rfl,
      rlap_add_const_of_contMDiffAt _ ((hsm a y hy).of_le (by simp))]
    exact hul a y hy
  · -- gradient bound
    rw [hgrad a y (hb8 hy)]; exact hug a y hy
  · -- distortion on `B̄_1`
    obtain ⟨hx8, hx40, hxT⟩ := hmem x hx
    obtain ⟨hy8, hy40, hyT⟩ := hmem y hy
    have hcoord : ∀ a, |(b a x - b a y) - (f (toMetricOf x) a - f (toMetricOf y) a)| ≤
        8 * (η₀ + Ψ) := by
      intro a
      have h1 := hsup a x hx8
      have h2 := hsup a y hy8
      have h3 := hfr a x hx40
      have h4 := hfr a y hy40
      simp only [hbdef]
      rw [abs_le] at h1 h2 h3 h4 ⊢
      constructor <;> linarith
    set w : 𝔼 k := ((WithLp.toLp 2 fun a ↦ b a x) - (WithLp.toLp 2 fun a ↦ b a y)) -
      (f (toMetricOf x) - f (toMetricOf y)) with hw
    have hwn : ‖w‖ ≤ k * (8 * (η₀ + Ψ)) := by
      refine (norm_le_sum_abs w).trans ?_
      calc ∑ a, |w a| ≤ ∑ _a : Fin k, 8 * (η₀ + Ψ) := Finset.sum_le_sum fun a _ ↦ by
            simpa [hw] using hcoord a
        _ = k * (8 * (η₀ + Ψ)) := by simp
    have hGH := hf.distortion (toMetricOf x) hxT (toMetricOf y) hyT
    rw [dist_toMetricOf, dist_eq_norm] at hGH
    have htri : |‖(WithLp.toLp 2 fun a ↦ b a x) - (WithLp.toLp 2 fun a ↦ b a y)‖ -
        ‖f (toMetricOf x) - f (toMetricOf y)‖| ≤ ‖w‖ := abs_norm_sub_norm_le _ _
    have : prop44Dis k η₀ δ = k * (8 * (η₀ + Ψ)) + δ := by
      rw [prop44Dis, hΨdef]; ring
    rw [this]
    rw [abs_le] at hGH htri ⊢
    constructor <;> linarith
  · -- the integral bound
    have hpt : ∀ y ∈ eball p 1,
        ENNReal.ofReal (defectSq (gramField (E := 𝔼 n) b y) +
            ∑ a, hsNormSq (rhess (𝔼 n) (b a) y)) ≤
          ENNReal.ofReal (splitExcess (n := n) u 4 y) := by
      intro y hy
      have hy16 : y ∈ eball p (ENNReal.ofReal 16) := by
        rw [mem_eball] at hy ⊢
        exact hy.trans_le (ENNReal.one_le_ofReal.2 (by norm_num))
      have hG : gramField (E := 𝔼 n) b y = gramField (E := 𝔼 n) u y := by
        funext a c
        rw [gramField_apply, gramField_apply, hgrad a y hy16, hgrad c y hy16]
      have hH : ∀ a, rhess (𝔼 n) (b a) y = rhess (𝔼 n) (u a) y := fun a ↦
        rhess_add_const_of_contMDiffAt _ ((hsm a y hy16).of_le (by simp))
      refine ENNReal.ofReal_le_ofReal ?_
      rw [splitExcess, hG]
      simp only [hH]
      have : 0 ≤ ∑ a, hsNormSq (rhess (𝔼 n) (u a) y) :=
        Finset.sum_nonneg fun a _ ↦ hsNormSq_nonneg _
      nlinarith
    have h1 : eball p 1 ⊆ eball p (ENNReal.ofReal 8) :=
      eball_subset_eball (ENNReal.one_le_ofReal.2 (by norm_num))
    have hdoub := measure_eball_le_mul_pow (by omega) hμ hδ.le hRic p (ρ₁ := 1) (ρ₂ := 8)
      one_pos (by norm_num) (by linarith)
    rw [ENNReal.ofReal_one, div_one] at hdoub
    calc _ ≤ ∫⁻ y in eball p 1, ENNReal.ofReal (splitExcess (n := n) u 4 y) ∂μ :=
          setLIntegral_mono' measurableSet_eball hpt
      _ ≤ ∫⁻ y in eball p (ENNReal.ofReal 8), ENNReal.ofReal (splitExcess (n := n) u 4 y) ∂μ :=
          lintegral_mono_set h1
      _ ≤ ENNReal.ofReal η₀ * μ (eball p (ENNReal.ofReal 8)) := hub'
      _ ≤ ENNReal.ofReal η₀ *
            (ENNReal.ofReal (bgDoublingConst n * 8 ^ n) * μ (eball p 1)) := by gcongr
      _ = _ := by
          rw [prop44Def, ENNReal.ofReal_mul hη₀.le, mul_assoc]

end IntermediateCurvature
