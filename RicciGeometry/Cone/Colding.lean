module

public import RicciGeometry.Cone.ColdingAverage
public import RicciGeometry.Cone.Prop188

/-!
# Colding's estimate (37) by an M-level gradient-flow argument ("Lemma 18.11′")

Lecture notes, proof of Lemma 18.11, p. 131, claim (37) (the notes prove (37), "the quantitative
surjectivity property, which is what is really needed", not the printed Lemma 18.11). For
`x ∈ B_1(p) ∖ B_ε(p)`, with `d := d(p, x)`, there is
`y` with `|d(p, x) + d(x, y) − d(p, y)| + |d(x, y) − (1 − d)| < Ψ(δ | n, ν, ε)`.

**Route: M-level, no Liouville measure on `TM`.** The notes use
Colding's inequality (Lemma 17.4, the Liouville measure of the unit tangent bundle). Here the
direction field is the gradient of the conical function `h` of Proposition 18.8 itself:

1. `h` solves `Δh = 2n` on `{ε₁/8 < d_p < 8}`, with (b) `∫ ||∇h|² − 4h|` small on
   `{ε₁/4 ≤ d_p ≤ 4}` and (d) `|h − d_p²| ≤ θ` on `B_1 ∖ B_{ε₁}` (proof of Proposition 18.8);
2. `w = φ h` with a smooth cutoff `φ = 1` on `{ε₁/2 ≤ d_p ≤ 2}` has a global gradient flow `Φ`;
   since `Δw = 2n ≥ 0` where the relevant flow lines live, `Φ` expands volume
   (`flow_lintegral_comp_eq_exp`), and averaging over starting points in `B_r(x)` gives a point
   `x̃` whose flow line has small `∫ ||∇w|² − 4w|` (`exists_good_flow_start`);
3. along that line `w` increases from `≈ d(p, x̃)²` to `(1 − η)²` and the length is at most
   `(1 − η) − √(w x̃) + κ/(4ε₁)` (`flow_reaches_level`); the endpoint `y` is the required point.

* `colding_37_connected` — the explicit form on a connected manifold, `n = m + 1`;
* **`colding_37`** — (37) in the `Ψ`-form (`∀ τ > 0, ∃ δ₀ > 0, ∀ δ ∈ (0, δ₀]`), every `n`, `M`
  complete (not necessarily connected), `ε > 0`, hypotheses (#0), (#1), (#2′) as in
  `prop_18_8`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter Function TopologicalSpace
open scoped ENNReal NNReal Manifold ContDiff Real Topology RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local instance instLocallyConnectedSpaceEuclideanColding (n : ℕ) :
    LocallyConnectedSpace (𝔼 n) := inferInstance

/-- The final arithmetic of (37). -/
theorem colding_37_arith {a a' b D e ρ η θs κ' τ : ℝ} (h1 : b ≤ a' + D)
    (h2 : D ≤ b - a' + 2 * θs + κ') (h3 : |b - (1 - η)| ≤ θs) (h4 : a ≤ a' + ρ)
    (h5 : a' ≤ a + ρ) (h6 : e ≤ ρ + D) (h7 : D ≤ ρ + e)
    (hρ : ρ < τ / 16) (hη0 : 0 ≤ η) (hη : η ≤ τ / 16) (hθ : θs ≤ τ / 16) (hκ : κ' ≤ τ / 16) :
    |a + e - b| + |e - (1 - a)| < τ := by
  obtain ⟨h3a, h3b⟩ := abs_le.1 h3
  have k1 : |a + e - b| ≤ 2 * ρ + 2 * θs + κ' := by
    rw [abs_le]; constructor <;> linarith
  have k2 : |e - (1 - a)| ≤ 2 * ρ + 3 * θs + κ' + η := by
    rw [abs_le]; constructor <;> linarith
  linarith

section Core

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

/-- A smooth compactly supported function equal to `h` on `{ε₁/2 < d_p < 2}`, for `h` smooth on
`{ε₁/8 < d_p < 8}` with constant Laplacian `c`. -/
theorem colding_cutoff {p : M} {ε₁ c : ℝ} (hε₁ : 0 < ε₁) {h : M → ℝ}
    (hh : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h (openAnnulus p (ε₁ / 8) 8))
    (hΔ : ∀ y ∈ openAnnulus p (ε₁ / 8) 8, rlap (𝔼 n) h y = c) :
    ∃ w : M → ℝ, CMDiff ∞ w ∧ HasCompactSupport w ∧
      ∀ y ∈ openAnnulus p (ε₁ / 2) 2, w y = h y ∧
        rgrad (E := 𝔼 n) w y = rgrad (E := 𝔼 n) h y ∧ rlap (𝔼 n) w y = c := by
  have := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have hdc : Continuous (distFn p) := (lipschitzWith_distFn p).continuous
  have hs : IsClosed (openAnnulus p (ε₁ / 4) 4)ᶜ := (isOpen_openAnnulus p _ _).isClosed_compl
  have ht : IsClosed {y : M | ε₁ / 2 ≤ distFn p y ∧ distFn p y ≤ 2} :=
    (isClosed_le continuous_const hdc).inter (isClosed_le hdc continuous_const)
  have hdisj : Disjoint (openAnnulus p (ε₁ / 4) 4)ᶜ
      {y : M | ε₁ / 2 ≤ distFn p y ∧ distFn p y ≤ 2} :=
    Set.disjoint_left.2 fun y hy hy' ↦ hy ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
  obtain ⟨φ, hφ, -, hφ0, hφ1⟩ :=
    exists_contMDiff_zero_iff_one_iff_of_isClosed 𝓘(ℝ, 𝔼 n) (n := (⊤ : ℕ∞)) hs ht hdisj
  set w : M → ℝ := fun y ↦ φ y * h y with hwdef
  have hΩo : IsOpen (openAnnulus p (ε₁ / 8) 8) := isOpen_openAnnulus p _ _
  have hw : CMDiff ∞ w := by
    intro y
    by_cases hy : y ∈ openAnnulus p (ε₁ / 8) 8
    · exact (hφ y).mul ((hh y hy).contMDiffAt (hΩo.mem_nhds hy))
    · have hy' : distFn p y ≤ ε₁ / 8 ∨ 8 ≤ distFn p y := by
        by_contra hc
        push Not at hc
        exact hy ⟨hc.1, hc.2⟩
      have hO : IsOpen ({z : M | distFn p z < ε₁ / 4} ∪ {z | 4 < distFn p z}) :=
        (isOpen_lt hdc continuous_const).union (isOpen_lt continuous_const hdc)
      have hyO : y ∈ {z : M | distFn p z < ε₁ / 4} ∪ {z | 4 < distFn p z} := by
        rcases hy' with h1 | h1
        · left; show distFn p y < ε₁ / 4; linarith
        · right; show 4 < distFn p y; linarith
      have hev : w =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hO.mem_nhds hyO] with z hz
        have : φ z = 0 := (hφ0 z).1 fun hz' ↦ by
          rcases hz with h1 | h1
          · exact absurd hz'.1 (by simp only [not_lt]; exact (show distFn p z < ε₁ / 4 from h1).le)
          · exact absurd hz'.2 (by simp only [not_lt]; exact (show 4 < distFn p z from h1).le)
        simp [hwdef, this]
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  have hwc : HasCompactSupport w := by
    have hK : IsCompact (closedEBall p (ENNReal.ofReal 4)) :=
      isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) p ENNReal.ofReal_ne_top
    refine hK.of_isClosed_subset (isClosed_tsupport _) ?_
    refine closure_minimal ?_ isClosed_closedEBall
    intro y hy
    have h1 : φ y ≠ 0 := left_ne_zero_of_mul hy
    have hy' : y ∈ openAnnulus p (ε₁ / 4) 4 := by
      by_contra hc; exact h1 ((hφ0 y).1 hc)
    rw [mem_closedEBall, edist_comm, ENNReal.le_ofReal_iff_toReal_le
      (edist_ne_top_of_connectedSpace p y) (by norm_num)]
    exact hy'.2.le
  have hwU : ∀ y ∈ openAnnulus p (ε₁ / 2) 2, w =ᶠ[𝓝 y] h := fun y hy ↦ by
    filter_upwards [(isOpen_openAnnulus p _ _).mem_nhds hy] with z hz
    have : φ z = 1 := (hφ1 z).1 ⟨hz.1.le, hz.2.le⟩
    simp [hwdef, this]
  have hU1Ω : openAnnulus p (ε₁ / 2) 2 ⊆ openAnnulus p (ε₁ / 8) 8 := fun y hy ↦
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hlapw : ∀ y ∈ openAnnulus p (ε₁ / 2) 2,
      rlap (𝔼 n) w y = c := fun y hy ↦ by
    rw [rlap_congr (((hh y (hU1Ω hy)).contMDiffAt (hΩo.mem_nhds (hU1Ω hy))).of_le (by simp))
      (hwU y hy)]
    exact hΔ y (hU1Ω hy)
  have hwh : ∀ y ∈ openAnnulus p (ε₁ / 2) 2, w y = h y := fun y hy ↦ (hwU y hy).eq_of_nhds
  have hgradw : ∀ y ∈ openAnnulus p (ε₁ / 2) 2,
      rgrad (E := 𝔼 n) w y = rgrad (E := 𝔼 n) h y := fun y hy ↦ rgrad_congr (hwU y hy)
  exact ⟨w, hw, hwc, fun y hy ↦ ⟨hwh y hy, hgradw y hy, hlapw y hy⟩⟩

variable [MeasurableSpace M] [BorelSpace M]

omit [CompleteSpace M] in
/-- **The flow step of (37)**: given a smooth compactly supported `w` with `Δw = c ≥ 0` on
`{ε₁/2 < d_p < 2}`, `|w − d_p²| ≤ θ` on `B_1 ∖ B_{ε₁}` and `∫ ||∇w|² − 4w|` small on the region
`trajRegion p ε₁ η`, every `x` with `4ε₁ ≤ d(p, x) < 1` has a point `y` as in (37). -/
theorem colding_flow_point {μ : Measure M} (hμ : IsRiemannianVolume n M μ) {p x : M}
    {w : M → ℝ} (hw : CMDiff ∞ w) (hwc : HasCompactSupport w) {ε₁ c η r θ κ τ B c₀ : ℝ}
    (hlapw : ∀ y ∈ openAnnulus p (ε₁ / 2) 2, rlap (𝔼 n) w y = c) (hc : 0 ≤ c)
    (hε₁ : 0 < ε₁) (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hητ : η ≤ τ / 16)
    (hrη : r ≤ η) (hrε : r ≤ ε₁) (hθε : θ ≤ ε₁ ^ 2) (hθη : θ < η / 8)
    (hθτ : θ ≤ (τ / 16) ^ 2) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hκτ : κ / (4 * ε₁) ≤ τ / 16)
    (hdw : ∀ y ∈ annulus p ε₁ 1, |w y - distFn p y ^ 2| ≤ θ)
    (hBK : ∫⁻ y in trajRegion p ε₁ η,
      ENNReal.ofReal |‖rgrad (E := 𝔼 n) w y‖ ^ 2 - 4 * w y| ∂μ ≤ ENNReal.ofReal B)
    (hB0 : 0 ≤ B) (hx4 : 4 * ε₁ ≤ distFn p x) (hx1 : distFn p x < 1)
    (hSμ : ENNReal.ofReal c₀ ≤ μ (eball x (ENNReal.ofReal r)))
    (hTB : 1 / (16 * ε₁ ^ 2) * B < κ * c₀) :
    ∃ y : M, |(edist p x).toReal + (edist x y).toReal - (edist p y).toReal| +
      |(edist x y).toReal - (1 - (edist p x).toReal)| < τ := by
  have := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  obtain ⟨Φ, hΦ⟩ := exists_isGradFlow (n := n) hw hwc
  set K := trajRegion p ε₁ η with hKdef
  have hKU : K ⊆ openAnnulus p (ε₁ / 2) 2 := fun y hy ↦
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hKA : K ⊆ annulus p ε₁ 1 := fun y hy ↦
    mem_annulus_iff_distFn.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hgm : Measurable fun y ↦ ENNReal.ofReal |‖rgrad (E := 𝔼 n) w y‖ ^ 2 - 4 * w y| :=
    (ENNReal.continuous_ofReal.comp (continuous_conicalErr_of_contMDiff hw)).measurable
  obtain ⟨x', hx'S, hgood⟩ := exists_good_flow_start hμ hΦ hw (isOpen_openAnnulus p _ _)
    hc hlapw (isClosed_trajRegion p ε₁ η) hKU (by positivity) isOpen_eball.measurableSet hgm
    hSμ hBK hB0 hκ0.le hTB
  -- the final choice of `y`
  have hxd : 4 * ε₁ ≤ distFn p x ∧ distFn p x < 1 := ⟨hx4, hx1⟩
  have e1 : ∀ y, distFn p y = (edist p y).toReal := fun _ ↦ rfl
  by_cases hnear : 1 - 3 * η ≤ distFn p x
  · refine ⟨x, ?_⟩
    rw [edist_self, ENNReal.toReal_zero, add_zero, sub_self, abs_zero, zero_add, zero_sub,
      abs_neg, ← e1, abs_of_nonneg (by linarith)]
    linarith
  push Not at hnear
  have hρ : (edist x' x).toReal < r := ENNReal.toReal_lt_of_lt_ofReal (mem_eball.1 hx'S)
  have hρ' : (edist x x').toReal < r := by rw [edist_comm]; exact hρ
  have ta := toReal_edist_triangle p x' x
  have tb := toReal_edist_triangle p x x'
  rw [← e1, ← e1] at ta tb
  rw [edist_comm x x'] at tb
  have hx'3 : 3 * ε₁ ≤ distFn p x' := by linarith
  have hx'1 : distFn p x' < 1 - 2 * η := by linarith
  have hx'A : x' ∈ annulus p ε₁ 1 := mem_annulus_iff_distFn.2 ⟨by linarith, by linarith⟩
  have hwx' := abs_le.1 (hdw x' hx'A)
  have hwx'lt : w x' < (1 - η) ^ 2 := by
    have h0 := distFn_nonneg p x'
    have h1 : distFn p x' ^ 2 < (1 - 2 * η) ^ 2 := pow_lt_pow_left₀ hx'1 h0 two_ne_zero
    have h2 : (1 - 2 * η) ^ 2 + θ < (1 - η) ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left hη4 hη.le]
    linarith [hwx'.2]
  obtain ⟨T, hT0, hreg, hTw, hlen⟩ := flow_reaches_level hΦ hw hε₁ hη hη4 hθε hθη hκ0.le hκ1
    hdw hx'3 (by linarith) hwx'lt fun T hT hK' ↦ hgood T hT hK'
  set y := Φ T x' with hy
  refine ⟨y, ?_⟩
  have hyA : y ∈ annulus p ε₁ 1 := hKA (hreg T ⟨hT0, le_rfl⟩)
  have hyd := hdw y hyA
  have hsq : √θ ≤ τ / 16 := by
    calc √θ ≤ √((τ / 16) ^ 2) := Real.sqrt_le_sqrt hθτ
      _ = τ / 16 := Real.sqrt_sq (by linarith)
  have hy1 : |distFn p y - (1 - η)| ≤ √θ := by
    have := abs_sqrt_sub_sqrt_le (sq_nonneg (distFn p y)) (sq_nonneg (1 - η))
    rw [Real.sqrt_sq (distFn_nonneg p y), Real.sqrt_sq (by linarith)] at this
    refine this.trans (Real.sqrt_le_sqrt ?_)
    rw [← hTw, abs_sub_comm]; exact hyd
  have hw0 : 0 ≤ w x' := by
    have h1 : (3 * ε₁) ^ 2 ≤ distFn p x' ^ 2 := pow_le_pow_left₀ (by positivity) hx'3 2
    linarith [hwx'.1, sq_nonneg ε₁]
  have hx'w : |√(w x') - distFn p x'| ≤ √θ := by
    have := abs_sqrt_sub_sqrt_le hw0 (sq_nonneg (distFn p x'))
    rw [Real.sqrt_sq (distFn_nonneg p x')] at this
    exact this.trans (Real.sqrt_le_sqrt (hdw x' hx'A))
  have tc := toReal_edist_triangle p x' y
  have td := toReal_edist_triangle x x' y
  have te := toReal_edist_triangle x' x y
  rw [← e1, ← e1] at tc
  rw [← e1 x, ← e1 y]
  have hx'w' := abs_le.1 hx'w
  have hy1' := abs_le.1 hy1
  rw [edist_comm x x'] at td
  exact colding_37_arith tc (by linarith) hy1 ta tb td te
    (hρ.trans_le (hrη.trans hητ)) hη.le hητ hsq hκτ

end Core

/-- **(37) on a connected manifold** (`n = m + 1`). -/
theorem colding_37_connected (m : ℕ) {ν ε τ : ℝ} (hν : 0 < ν) (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
        [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
          (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [ConnectedSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume (m + 1) M μ →
        RicciGE (m + 1) M (-((((m + 1 : ℕ) : ℝ) - 1) * δ)) →
        ∀ p : M, ν ≤ (μ (eball p (ENNReal.ofReal 1))).toReal →
        (μ (eball p (ENNReal.ofReal δ))).toReal / volModel (m + 1) (-δ) δ -
          (μ (eball p (ENNReal.ofReal 16))).toReal / volModel (m + 1) (-δ) 16 < δ →
        ∀ x ∈ annulus p ε 1, ∃ y : M,
          |(edist p x).toReal + (edist x y).toReal - (edist p y).toReal| +
            |(edist x y).toReal - (1 - (edist p x).toReal)| < τ := by
  -- parameters
  set ε₀ : ℝ := min ε (1 / 4) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀4 : ε₀ ≤ 1 / 4 := min_le_right _ _
  have hε₀ε : ε₀ ≤ ε := min_le_left _ _
  set ε₁ : ℝ := ε₀ / 4 with hε₁def
  have hε₁ : 0 < ε₁ := by positivity
  have hε₁2 : ε₁ < 1 / 2 := by linarith
  set η : ℝ := min (τ / 16) (1 / 4) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη4 : η ≤ 1 / 4 := min_le_right _ _
  have hητ : η ≤ τ / 16 := min_le_left _ _
  set r : ℝ := min η ε₁ with hrdef
  have hr : 0 < r := lt_min hη hε₁
  have hrη : r ≤ η := min_le_left _ _
  have hrε : r ≤ ε₁ := min_le_right _ _
  set θ : ℝ := min (ε₁ ^ 2) (min (η / 16) ((τ / 16) ^ 2)) with hθdef
  have hθ0 : 0 < θ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hθε : θ ≤ ε₁ ^ 2 := min_le_left _ _
  have hθη : θ < η / 8 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
    (by linarith)
  have hθτ : θ ≤ (τ / 16) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  set κ : ℝ := min 1 (τ * ε₁ / 4) with hκdef
  have hκ0 : 0 < κ := lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκτ : κ / (4 * ε₁) ≤ τ / 16 := by
    rw [div_le_iff₀ (by positivity)]
    have : κ ≤ τ * ε₁ / 4 := min_le_right _ _
    linarith
  set T₀ : ℝ := 1 / (16 * ε₁ ^ 2) with hT₀
  have hT₀0 : 0 < T₀ := by positivity
  set c₀ : ℝ := ν * volModel (m + 1) (-1) r / volModel (m + 1) (-1) 2 with hc₀def
  have hc₀ : 0 < c₀ := by
    have := volModel_pos (n := m + 1) (by omega) (κ := -1) (by norm_num) hr
    have := volModel_pos (n := m + 1) (by omega) (κ := -1) (by norm_num) (r := 2) (by norm_num)
    positivity
  obtain ⟨C, hC0, h35⟩ := eq_thirtyfive.{u} m
  have hG0 := p188G_nonneg m hε₁
  set Cd : ℝ := p188G m ε₁ + 2 * (3 / 2) with hCd
  have hCd0 : 0 < Cd := by rw [hCd]; linarith
  obtain ⟨τ', hτ', h189⟩ := lemma_18_9_pointwise.{u} (m + 1) hν hε₁ hε₁2 (div_pos hθ0 hCd0)
  obtain ⟨-, -, hΓ0, hB0, -, -⟩ := p188_zero m ν ε₁ C
  have t1 : ∀ᶠ δ in 𝓝 (0 : ℝ), p188B m ν ε₁ C δ < κ * c₀ / T₀ :=
    ((continuous_p188B m ν ε₁ C).tendsto' 0 0 hB0).eventually (gt_mem_nhds (by positivity))
  have t2 : ∀ᶠ δ in 𝓝 (0 : ℝ), p188Γ m ν ε₁ C δ < Cd * τ' :=
    ((continuous_p188Γ m ν ε₁ C).tendsto' 0 0 hΓ0).eventually
      (gt_mem_nhds (mul_pos hCd0 hτ'))
  have t3 : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < 1 :=
    (continuous_id.tendsto' 0 0 rfl).eventually (gt_mem_nhds one_pos)
  have hgk0 : 0 < gcKappa (m + 1) := by unfold gcKappa; positivity
  have t4 : ∀ᶠ δ in 𝓝 (0 : ℝ), (m : ℝ) * δ < gcKappa (m + 1) :=
    ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).eventually
      (gt_mem_nhds hgk0)
  obtain ⟨r', hr', hball⟩ := Metric.eventually_nhds_iff.1 (t1.and (t2.and (t3.and t4)))
  refine ⟨r' / 2, by positivity,
    fun δ hδ hδr M _ _ _ _ _ _ _ _ _ _ μ hμ hRic p hν1 h2' x hx ↦ ?_⟩
  have hd : dist δ 0 < r' := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ]; linarith
  obtain ⟨kB, kΓ, kδ, kκ⟩ := hball hd
  -- the conical function (proof of Proposition 18.8)
  have h2 := pinching_eight_of_pinching hδ (by linarith) hRic hμ p h2'
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := m + 1) p
  obtain ⟨h, hh, hΔ, hhA, i1, hL1, iD, hΓ⟩ := conical_step1 hμ hν hε₁ hε₁2 hC0 hδ kδ.le kκ.le
    hRic p hν1 hL fun s hs hsb ↦ h35 δ hδ kδ.le M μ hμ hRic p L hL h2 s hs hsb
  have hGb := conical_grad hε₁ hε₁2 hδ kκ.le hRic p hh hΔ hhA
  have hbS := conical_b_set hμ hε₁ p hh hGb i1 hL1 iD hΓ
  -- (d) with threshold `θ`
  have hdh : ∀ y ∈ annulus p ε₁ 1, |h y - distFn p y ^ 2| ≤ θ := by
    have hA'U : annulus p (3 * ε₁ / 4) (3 / 2) ⊆ openAnnulus p (ε₁ / 4) 4 := fun y hy ↦ by
      obtain ⟨h1, h2⟩ := mem_annulus_iff_distFn.1 hy
      exact ⟨by linarith, by linarith⟩
    have hUΩ : openAnnulus p (ε₁ / 4) 4 ⊆ openAnnulus p (ε₁ / 8) 8 := fun y hy ↦
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hprem := conical_pointwise_premise (n := m + 1) (isOpen_openAnnulus p (ε₁ / 4) 4)
      hA'U ((hh.mono hUΩ).of_le (by simp)) hG0 (fun y hy ↦ hGb y hy.1.le hy.2.le) p
      (R := 3 / 2) (fun y hy ↦ (mem_annulus_iff_distFn.1 hy).2.le) hCd0
    have hA' : annulus p (3 * ε₁ / 4) (3 / 2) ⊆ openAnnulus p (ε₁ / 8) 8 := fun y hy ↦ by
      obtain ⟨h1, h2⟩ := mem_annulus_iff_distFn.1 hy
      exact ⟨by linarith, by linarith⟩
    have hγA : ∫⁻ y in annulus p (3 * ε₁ / 4) (3 / 2), ENNReal.ofReal |h y - distFn p y ^ 2| ∂μ ≤
        ENNReal.ofReal (p188Γ m ν ε₁ C δ) := by
      calc ∫⁻ y in annulus p (3 * ε₁ / 4) (3 / 2), ENNReal.ofReal |h y - distFn p y ^ 2| ∂μ
          ≤ ∫⁻ y in openAnnulus p (ε₁ / 8) 8, ENNReal.ofReal |h y - distFn p y ^ 2| ∂μ :=
            lintegral_mono_set hA'
        _ = ENNReal.ofReal (∫ y in openAnnulus p (ε₁ / 8) 8, |h y - distFn p y ^ 2| ∂μ) :=
            (ofReal_integral_eq_lintegral_ofReal iD (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal hΓ
    have hint : ∫⁻ y in annulus p (3 * ε₁ / 4) (3 / 2),
        ENNReal.ofReal |(h y - distFn p y ^ 2) / Cd| ∂μ ≤ ENNReal.ofReal τ' := by
      have e : ∀ y, ENNReal.ofReal |(h y - distFn p y ^ 2) / Cd| =
          ENNReal.ofReal Cd⁻¹ * ENNReal.ofReal |h y - distFn p y ^ 2| := fun y ↦ by
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hCd0.le), abs_div, abs_of_pos hCd0,
          div_eq_inv_mul]
      simp_rw [e]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ENNReal.ofReal Cd⁻¹ * ∫⁻ y in annulus p (3 * ε₁ / 4) (3 / 2),
            ENNReal.ofReal |h y - distFn p y ^ 2| ∂μ
          ≤ ENNReal.ofReal Cd⁻¹ * ENNReal.ofReal (p188Γ m ν ε₁ C δ) := by gcongr
        _ = ENNReal.ofReal (Cd⁻¹ * p188Γ m ν ε₁ C δ) :=
            (ENNReal.ofReal_mul (inv_nonneg.2 hCd0.le)).symm
        _ ≤ ENNReal.ofReal τ' := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [inv_mul_le_iff₀ hCd0]; exact kΓ.le
    intro y hy
    have key := h189 δ hδ kδ.le M μ hμ hRic p hν1 h2'
      (fun y ↦ (h y - distFn p y ^ 2) / Cd) hprem hint y hy
    simp only [abs_div, abs_of_pos hCd0] at key
    rwa [div_le_div_iff_of_pos_right hCd0] at key
  obtain ⟨w, hw, hwc, hwU⟩ := colding_cutoff (n := m + 1) hε₁ hh hΔ
  have hAU : annulus p ε₁ 1 ⊆ openAnnulus p (ε₁ / 2) 2 := fun y hy ↦ by
    obtain ⟨h1, h2⟩ := mem_annulus_iff_distFn.1 hy
    exact ⟨by linarith, by linarith⟩
  have hdw : ∀ y ∈ annulus p ε₁ 1, |w y - distFn p y ^ 2| ≤ θ := fun y hy ↦ by
    rw [(hwU y (hAU hy)).1]; exact hdh y hy
  have hKU : trajRegion p ε₁ η ⊆ openAnnulus p (ε₁ / 2) 2 := fun y hy ↦
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hKm : MeasurableSet (trajRegion p ε₁ η) := (isClosed_trajRegion p ε₁ η).measurableSet
  obtain ⟨iK, bK⟩ := hbS _ (fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩) hKm
  have hBK : ∫⁻ y in trajRegion p ε₁ η,
      ENNReal.ofReal |‖rgrad (E := 𝔼 (m + 1)) w y‖ ^ 2 - 4 * w y| ∂μ ≤
        ENNReal.ofReal (p188B m ν ε₁ C δ) := by
    calc ∫⁻ y in trajRegion p ε₁ η,
          ENNReal.ofReal |‖rgrad (E := 𝔼 (m + 1)) w y‖ ^ 2 - 4 * w y| ∂μ = ∫⁻ y in trajRegion p ε₁ η,
          ENNReal.ofReal |‖rgrad (E := 𝔼 (m + 1)) h y‖ ^ 2 - 4 * h y| ∂μ :=
          setLIntegral_congr_fun hKm fun y hy ↦ by
            rw [(hwU y (hKU hy)).2.1, (hwU y (hKU hy)).1]
      _ = ENNReal.ofReal (∫ y in trajRegion p ε₁ η,
            |‖rgrad (E := 𝔼 (m + 1)) h y‖ ^ 2 - 4 * h y| ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal iK (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal bK
  have hB0' : 0 ≤ p188B m ν ε₁ C δ := (integral_nonneg fun _ ↦ abs_nonneg _).trans bK
  -- the volume of `B_r(x)`
  have hRic1 : RicciGE (m + 1) M ((((m + 1 : ℕ) : ℝ) - 1) * (-1)) := fun z e v ↦ by
    have hm1 : (((m + 1 : ℕ) : ℝ) - 1) = m := by push_cast; ring
    have h1 : (((m + 1 : ℕ) : ℝ) - 1) * (-1) ≤ -((((m + 1 : ℕ) : ℝ) - 1) * δ) := by
      rw [hm1, mul_neg_one]
      exact neg_le_neg (mul_le_of_le_one_right (Nat.cast_nonneg m) kδ.le)
    exact le_trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) (hRic z e v)
  have hνB : ENNReal.ofReal ν ≤ μ (eball p (ENNReal.ofReal 1)) :=
    (ENNReal.ofReal_le_ofReal hν1).trans ENNReal.ofReal_toReal_le
  have hxp : edist p x < ENNReal.ofReal 1 := mem_eball'.1 hx.1
  have hSμ := ofReal_le_measure_eball_of_mem (by omega) hRic1 hμ hxp hνB hr (by linarith)
  have hTB : T₀ * p188B m ν ε₁ C δ < κ * c₀ := by
    rw [mul_comm]; exact (lt_div_iff₀ hT₀0).1 kB
  have hxd := mem_annulus_iff_distFn.1 hx
  exact colding_flow_point hμ hw hwc (fun y hy ↦ (hwU y hy).2.2) (by positivity) hε₁ hη hη4
    hητ hrη hrε hθε hθη hθτ hκ0 hκ1 hκτ hdw hBK hB0' (by linarith) hxd.2 hSμ hTB

/-- **Colding's estimate (37)** ("Lemma 18.11′", lecture notes p. 131). For every
`n`, `ν > 0`, `ε > 0` and `τ > 0` there is `δ₀ > 0` such that for every `δ ∈ (0, δ₀]`, every
complete Riemannian `n`-manifold `M` with Riemannian volume `μ`, `Ric ≥ −(n − 1)δ` (#0), every
`p` with (#2′) and `|B_1(p)| ≥ ν` (#1), and every `x ∈ B_1(p) ∖ B_ε(p)`, there is `y` with
`|d(p, x) + d(x, y) − d(p, y)| + |d(x, y) − (1 − d(p, x))| < τ`. -/
theorem colding_37 (n : ℕ) {ν ε τ : ℝ} (hν : 0 < ν) (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-(((n : ℝ) - 1) * δ)) →
        ∀ p : M,
        (μ (eball p (ENNReal.ofReal δ))).toReal / volModel n (-δ) δ -
          (μ (eball p (ENNReal.ofReal 16))).toReal / volModel n (-δ) 16 < δ →
        ν ≤ (μ (eball p (ENNReal.ofReal 1))).toReal →
        ∀ x ∈ annulus p ε 1, ∃ y : M,
          |(edist p x).toReal + (edist x y).toReal - (edist p y).toReal| +
            |(edist x y).toReal - (1 - (edist p x).toReal)| < τ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `n = 0`: the annulus is empty
    refine ⟨1, one_pos, fun δ _ _ M _ _ _ _ _ _ _ _ _ μ _ _ p _ _ x hx ↦ ?_⟩
    exfalso
    have hx1 : edist p x ≠ ⊤ := ne_top_of_lt (mem_eball'.1 hx.1)
    have := eq_of_edist_ne_top_of_dim_zero hx1
    subst this
    exact hx.2 (mem_eball_self (ENNReal.ofReal_pos.2 hε))
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨δ₀, hδ₀, hmain⟩ := colding_37_connected.{u} m hν hε hτ
  refine ⟨δ₀, hδ₀, fun δ hδ hδδ₀ M _ _ _ _ _ _ _ _ _ μ hμ hRic p h2' hν1 x hx ↦ ?_⟩
  set U := componentOpens (𝔼 (m + 1)) p with hUdef
  set pU : U := ⟨p, mem_componentOpens _ p⟩ with hpU
  have hball : ∀ r : ℝ, μ.comap Subtype.val (eball pU (ENNReal.ofReal r)) =
      μ (eball p (ENNReal.ofReal r)) := fun r ↦
    comap_eball_component (𝔼 (m + 1)) 𝓘(ℝ, 𝔼 (m + 1)) μ p _
  have hxU : x ∈ (U : Set M) :=
    mem_connectedComponent_of_edist_ne_top (I := 𝓘(ℝ, 𝔼 (m + 1)))
      (ne_top_of_lt (mem_eball'.1 hx.1))
  obtain ⟨y, hy⟩ := hmain δ hδ hδδ₀ U (μ.comap Subtype.val)
    (isRiemannianVolume_comap U hμ) (ricciGE_restrict U hRic) pU
    (by rw [hball]; exact hν1) (by simp only [hball]; exact h2') ⟨x, hxU⟩ hx
  exact ⟨y, hy⟩

end RicciGeometry
