module

public import IntermediateCurvature.Splitting.GHPoints
public import IntermediateCurvature.PDE.H10Calculus

/-!
# Step A of Prop 2.2: almost harmonicity of the half difference

For far points `q₁, q₂`, `d_i := distFn q_i`, the excess `e = d₁ + d₂ - d(q₁, q₂)` and the half
difference `b = (d₂ - d₁)/2 - const` (`excessFn`, `halfDiffFn`). The Laplacian comparison enters
only through the hypothesis `Δ d_i ≤ τ` weakly on `Ω`, i.e.
`IsDistSubsolOn μ Ω (fun y ↦ -distFn q_i y) (-τ)`, supplied for far points by
`isDistSubsolOn_neg_distFn_of_far` with `τ = splitTau n ε L / r`.

* `abs_integral_inner_rgrad_halfDiffFn_le`: for Lipschitz `ψ` with compact support in `Ω`,
  `|∫⟪∇b, ∇ψ⟫| ≤ τ ∫|ψ| + ∫ ‖∇e‖/2 · ‖∇ψ‖`.
The excess energy estimate (test `Δe ≤ 2τ` with `φ²(Ψr - e)`) is in `Splitting/Excess2.lean`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The Laplacian bound `τ r` for the distance functions of far points:
`4 (n - 1) / L + √((n - 1) ε)` (far points at distance `≥ L r / 2`, `Ric ≥ -ε / r²`). -/
def splitTau (n : ℕ) (ε L : ℝ) : ℝ := 4 * ((n : ℝ) - 1) / L + √(((n : ℝ) - 1) * ε)

theorem splitTau_nonneg {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ splitTau n ε L := by
  have : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  unfold splitTau; positivity

/-! ### Metric facts -/

section Metric

variable {M : Type*} [EMetricSpace M] [ConnectedSpace M]

theorem distFn_le_add (x y z : M) : distFn x z ≤ distFn x y + distFn y z := by
  simp only [distFn]
  rw [← ENNReal.toReal_add (edist_ne_top_of_connectedSpace x y)
    (edist_ne_top_of_connectedSpace y z)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨edist_ne_top_of_connectedSpace x y,
    edist_ne_top_of_connectedSpace y z⟩) (edist_triangle x y z)

omit [ConnectedSpace M] in
theorem distFn_comm (x y : M) : distFn x y = distFn y x := by simp only [distFn, edist_comm]

theorem distFn_lt_of_mem_eball {x y : M} {r : ℝ} (hy : y ∈ eball x (ENNReal.ofReal r)) :
    distFn x y < r := by
  rw [mem_eball', ENNReal.lt_ofReal_iff_toReal_lt (edist_ne_top_of_connectedSpace x y)] at hy
  exact hy

theorem distFn_le_of_mem_closedEBall {x y : M} {r : ℝ} (hr : 0 ≤ r)
    (hy : y ∈ closedEBall x (ENNReal.ofReal r)) : distFn x y ≤ r := by
  rw [mem_closedEBall', ENNReal.le_ofReal_iff_toReal_le (edist_ne_top_of_connectedSpace x y) hr]
    at hy
  exact hy

omit [ConnectedSpace M] in
theorem excessFn_eq_distFn (q₁ q₂ : M) :
    excessFn q₁ q₂ = fun y ↦ distFn q₁ y + distFn q₂ y - distFn q₁ q₂ := rfl

omit [ConnectedSpace M] in
theorem halfDiffFn_eq_distFn (q₁ q₂ x : M) : halfDiffFn q₁ q₂ x =
    fun y ↦ (1 / 2 : ℝ) * (distFn q₂ y - distFn q₁ y) - (distFn q₂ x - distFn q₁ x) / 2 := by
  funext y; simp only [halfDiffFn, distFn]; ring

theorem lipschitzWith_excessFn (q₁ q₂ : M) : LipschitzWith 2 (excessFn q₁ q₂) := by
  have h := ((lipschitzWith_distFn q₁).add (lipschitzWith_distFn q₂)).sub
    (LipschitzWith.const (α := M) (distFn q₁ q₂))
  have e : (1 + 1 + 0 : ℝ≥0) = 2 := by norm_num
  rw [e] at h
  exact h

theorem lipschitzWith_halfDiffFn (q₁ q₂ x : M) :
    ∃ K : ℝ≥0, LipschitzWith K (halfDiffFn q₁ q₂ x) := by
  have h := ((lipschitzWith_smul (1 / 2 : ℝ)).comp ((lipschitzWith_distFn q₂).sub
    (lipschitzWith_distFn q₁))).sub
      (LipschitzWith.const (α := M) ((distFn q₂ x - distFn q₁ x) / 2))
  rw [halfDiffFn_eq_distFn]
  exact ⟨_, h⟩

/-- `|b(y)| ≤ d(x, y)`. -/
theorem abs_halfDiffFn_le (q₁ q₂ x y : M) : |halfDiffFn q₁ q₂ x y| ≤ distFn x y := by
  have h1 := distFn_le_add q₁ x y
  have h2 := distFn_le_add q₁ y x
  have h3 := distFn_le_add q₂ x y
  have h4 := distFn_le_add q₂ y x
  rw [distFn_comm y x] at h2 h4
  rw [halfDiffFn_eq_distFn, abs_le]
  constructor <;> linarith

end Metric

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-! ### The distance Laplacian bound for far points -/

/-- **`Δ d_q ≤ τ` weakly on `B_{32r}(x)`** for a far point `q` (`d(x, q) ≥ L r / 2`, `L ≥ 128`)
under `Ric ≥ -ε / r²`, with `τ = splitTau n ε L / r`. -/
theorem isDistSubsolOn_neg_distFn_of_far (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    {ε r L : ℝ} (hε : 0 ≤ ε) (hr : 0 < r) (hL : 128 ≤ L)
    (hRic : RicciGE n M (-(ε / r ^ 2))) {x q : M} (hq : L * r / 2 ≤ distFn x q) :
    IsDistSubsolOn (n := n) μ (eball x (ENNReal.ofReal (32 * r))) (fun y ↦ -distFn q y)
      (-(splitTau n ε L / r)) := by
  intro ψ ⟨K, hψ⟩ hψc hψΩ hψ0
  have hρ : 0 < L * r / 4 := by have : 0 < L := by linarith
                                positivity
  have hsupp : ∀ y ∈ tsupport ψ, L * r / 4 ≤ distFn q y := fun y hy ↦ by
    have h1 := distFn_lt_of_mem_eball (hψΩ hy)
    have h2 := distFn_le_add x y q
    rw [distFn_comm y q] at h2
    nlinarith
  have key := integral_inner_rgrad_distFn_ge_of_le hn hμ (by positivity) hRic q hψ hψc hψ0 hρ
    hsupp
  have hτ : ((n : ℝ) - 1) / (L * r / 4) + √(((n : ℝ) - 1) * (ε / r ^ 2)) =
      splitTau n ε L / r := by
    have e1 : ((n : ℝ) - 1) * (ε / r ^ 2) = (((n : ℝ) - 1) * ε) / r ^ 2 := by ring
    rw [e1, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hr.le, splitTau]
    have : L ≠ 0 := by linarith
    field_simp
  rw [hτ] at key
  have hneg : ∫ y, ⟪rgrad (E := 𝔼 n) (fun y ↦ -distFn q y) y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ =
      -∫ y, ⟪rgrad (E := 𝔼 n) (distFn q) y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [rgrad_neg, inner_neg_left]
  rw [hneg]
  linarith

/-! ### Gradients of the excess and of the half difference -/

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] in
theorem rgrad_excessFn {q₁ q₂ y : M} (h₁ : MDiffAt (distFn q₁) y) (h₂ : MDiffAt (distFn q₂) y) :
    rgrad (E := 𝔼 n) (excessFn q₁ q₂) y =
      rgrad (E := 𝔼 n) (distFn q₁) y + rgrad (E := 𝔼 n) (distFn q₂) y := by
  have h1 := rgrad_sub_const (n := n) (u := fun z ↦ distFn q₁ z + distFn q₂ z) (distFn q₁ q₂)
    (h₁.add h₂)
  have h2 := PDE.rgrad_add (E := 𝔼 n) h₁ h₂
  rw [excessFn_eq_distFn]
  exact h1.trans h2

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] in
theorem rgrad_halfDiffFn {q₁ q₂ x y : M} (h₁ : MDiffAt (distFn q₁) y)
    (h₂ : MDiffAt (distFn q₂) y) : rgrad (E := 𝔼 n) (halfDiffFn q₁ q₂ x) y =
      (1 / 2 : ℝ) • (rgrad (E := 𝔼 n) (distFn q₂) y - rgrad (E := 𝔼 n) (distFn q₁) y) := by
  have h1 := rgrad_sub_const (n := n) (u := fun z ↦ (1 / 2 : ℝ) * (distFn q₂ z - distFn q₁ z))
    ((distFn q₂ x - distFn q₁ x) / 2) (mdifferentiableAt_const.mul (h₂.sub h₁))
  have h2 := rgrad_const_mul (n := n) (1 / 2 : ℝ) (fun z ↦ distFn q₂ z - distFn q₁ z) y
  have h3 := PDE.rgrad_sub (E := 𝔼 n) h₂ h₁
  rw [halfDiffFn_eq_distFn]
  refine h1.trans (h2.trans ?_)
  rw [show (fun z ↦ distFn q₂ z - distFn q₁ z) = distFn q₂ - distFn q₁ from rfl, h3]

/-- `‖∇f‖ ‖∇g‖` is integrable for Lipschitz `f` and Lipschitz `g` with compact support. -/
theorem integrable_norm_rgrad_mul_norm_rgrad (hμ : IsRiemannianVolume n M μ) {f g : M → ℝ}
    {K₁ K₂ : ℝ≥0} (hf : LipschitzWith K₁ f) (hg : LipschitzWith K₂ g) (hgc : HasCompactSupport g) :
    Integrable (fun y ↦ ‖rgrad (E := 𝔼 n) f y‖ * ‖rgrad (E := 𝔼 n) g y‖) μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hint : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) f y‖ * ‖rgrad (E := 𝔼 n) g y‖)
      (tsupport g) μ := by
    refine Measure.integrableOn_of_bounded (M := (K₁ : ℝ) * K₂) hgc.isCompact.measure_ne_top
      ((aestronglyMeasurable_norm_rgrad f).mul (aestronglyMeasurable_norm_rgrad g))
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul (norm_rgrad_le_of_lipschitzWith hf y) (norm_rgrad_le_of_lipschitzWith hg y)
      (norm_nonneg _) K₁.coe_nonneg
  refine hint.integrable_of_forall_notMem_eq_zero fun y hy ↦ ?_
  rw [rgrad_eq_zero_of_notMem_tsupport hy, norm_zero, mul_zero]

variable {x q₁ q₂ : M} {Ω : Set M} {τ : ℝ}

/-- `∫⟪∇e, ∇ψ⟫ = ∫⟪∇d₁, ∇ψ⟫ + ∫⟪∇d₂, ∇ψ⟫`. -/
theorem integral_inner_rgrad_excessFn (hμ : IsRiemannianVolume n M μ) {ψ : M → ℝ} {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hψc : HasCompactSupport ψ) :
    ∫ y, ⟪rgrad (E := 𝔼 n) (excessFn q₁ q₂) y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ =
      ∫ y, ⟪rgrad (E := 𝔼 n) (distFn q₁) y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ +
        ∫ y, ⟪rgrad (E := 𝔼 n) (distFn q₂) y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ := by
  rw [← integral_add (integrable_inner_rgrad_of_lipschitzWith hμ (lipschitzWith_distFn q₁) hψ hψc)
    (integrable_inner_rgrad_of_lipschitzWith hμ (lipschitzWith_distFn q₂) hψ hψc)]
  refine integral_congr_ae ?_
  filter_upwards [ae_mdifferentiableAt_of_lipschitzWith hμ (lipschitzWith_distFn q₁),
    ae_mdifferentiableAt_of_lipschitzWith hμ (lipschitzWith_distFn q₂)] with y h₁ h₂
  rw [rgrad_excessFn h₁ h₂, inner_add_left]

/-- `∫⟪∇b, ∇ψ⟫ = (∫⟪∇d₂, ∇ψ⟫ - ∫⟪∇d₁, ∇ψ⟫) / 2`. -/
theorem integral_inner_rgrad_halfDiffFn (hμ : IsRiemannianVolume n M μ) {ψ : M → ℝ} {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hψc : HasCompactSupport ψ) :
    ∫ y, ⟪rgrad (E := 𝔼 n) (halfDiffFn q₁ q₂ x) y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ =
      (∫ y, ⟪rgrad (E := 𝔼 n) (distFn q₂) y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ -
        ∫ y, ⟪rgrad (E := 𝔼 n) (distFn q₁) y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ) / 2 := by
  rw [← integral_sub (integrable_inner_rgrad_of_lipschitzWith hμ (lipschitzWith_distFn q₂) hψ hψc)
    (integrable_inner_rgrad_of_lipschitzWith hμ (lipschitzWith_distFn q₁) hψ hψc),
    ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [ae_mdifferentiableAt_of_lipschitzWith hμ (lipschitzWith_distFn q₁),
    ae_mdifferentiableAt_of_lipschitzWith hμ (lipschitzWith_distFn q₂)] with y h₁ h₂
  rw [rgrad_halfDiffFn h₁ h₂, real_inner_smul_left, inner_sub_left]
  ring

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] [BorelSpace M] in
/-- The distance Laplacian bound in integrated form: `-∫⟪∇d, ∇ψ⟫ ≤ τ ∫ψ`. -/
theorem neg_integral_inner_rgrad_distFn_le {q : M}
    (hd : IsDistSubsolOn (n := n) μ Ω (fun y ↦ -distFn q y) (-τ)) {ψ : M → ℝ} {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω)
    (hψ0 : ∀ y, 0 ≤ ψ y) :
    -∫ y, ⟪rgrad (E := 𝔼 n) (distFn q) y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ ≤ τ * ∫ y, ψ y ∂μ := by
  have h := hd ψ ⟨K, hψ⟩ hψc hψΩ hψ0
  have e : ∫ y, ⟪rgrad (E := 𝔼 n) (fun y ↦ -distFn q y) y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ =
      -∫ y, ⟪rgrad (E := 𝔼 n) (distFn q) y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [rgrad_neg, inner_neg_left]
  rw [e] at h
  linarith

/-- `|∫⟪∇e, ∇ψ⟫| ≤ ∫ ‖∇e‖ ‖∇ψ‖`. -/
theorem abs_integral_inner_rgrad_excessFn_le (hμ : IsRiemannianVolume n M μ) {ψ : M → ℝ}
    {K : ℝ≥0} (hψ : LipschitzWith K ψ) (hψc : HasCompactSupport ψ) :
    |∫ y, ⟪rgrad (E := 𝔼 n) (excessFn q₁ q₂) y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ| ≤
      ∫ y, ‖rgrad (E := 𝔼 n) (excessFn q₁ q₂) y‖ * ‖rgrad (E := 𝔼 n) ψ y‖ ∂μ := by
  refine (abs_integral_le_integral_abs).trans (integral_mono
    (integrable_inner_rgrad_of_lipschitzWith hμ (lipschitzWith_excessFn q₁ q₂) hψ hψc).abs
    (integrable_norm_rgrad_mul_norm_rgrad hμ (lipschitzWith_excessFn q₁ q₂) hψ hψc)
    fun y ↦ abs_real_inner_le_norm _ _)

/-- (★) for nonnegative test functions. -/
theorem abs_integral_inner_rgrad_halfDiffFn_le_of_nonneg (hμ : IsRiemannianVolume n M μ)
    (hd₁ : IsDistSubsolOn (n := n) μ Ω (fun y ↦ -distFn q₁ y) (-τ))
    (hd₂ : IsDistSubsolOn (n := n) μ Ω (fun y ↦ -distFn q₂ y) (-τ)) {ψ : M → ℝ} {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω)
    (hψ0 : ∀ y, 0 ≤ ψ y) :
    |∫ y, ⟪rgrad (E := 𝔼 n) (halfDiffFn q₁ q₂ x) y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ| ≤
      τ * ∫ y, ψ y ∂μ +
        (∫ y, ‖rgrad (E := 𝔼 n) (excessFn q₁ q₂) y‖ * ‖rgrad (E := 𝔼 n) ψ y‖ ∂μ) / 2 := by
  have h1 := neg_integral_inner_rgrad_distFn_le hd₁ hψ hψc hψΩ hψ0
  have h2 := neg_integral_inner_rgrad_distFn_le hd₂ hψ hψc hψΩ hψ0
  have hJ := integral_inner_rgrad_excessFn (q₁ := q₁) (q₂ := q₂) hμ hψ hψc
  have hN := abs_integral_inner_rgrad_excessFn_le (q₁ := q₁) (q₂ := q₂) hμ hψ hψc
  rw [integral_inner_rgrad_halfDiffFn hμ hψ hψc, abs_le]
  rw [hJ, abs_le] at hN
  constructor <;> linarith [hN.1, hN.2]

/-- **(★) Almost harmonicity of the half difference**: for Lipschitz `ψ` with compact support in
`Ω` (where `Δ d_i ≤ τ` weakly), `|∫⟪∇b, ∇ψ⟫| ≤ τ ∫|ψ| + ∫ ‖∇e‖/2 · ‖∇ψ‖`. -/
theorem abs_integral_inner_rgrad_halfDiffFn_le (hμ : IsRiemannianVolume n M μ)
    (hd₁ : IsDistSubsolOn (n := n) μ Ω (fun y ↦ -distFn q₁ y) (-τ))
    (hd₂ : IsDistSubsolOn (n := n) μ Ω (fun y ↦ -distFn q₂ y) (-τ)) {ψ : M → ℝ} {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω) :
    |∫ y, ⟪rgrad (E := 𝔼 n) (halfDiffFn q₁ q₂ x) y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ| ≤
      τ * ∫ y, |ψ y| ∂μ +
        ∫ y, ‖rgrad (E := 𝔼 n) (excessFn q₁ q₂) y‖ / 2 * ‖rgrad (E := 𝔼 n) ψ y‖ ∂μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set ψp : M → ℝ := fun y ↦ max (ψ y) 0 with hψp
  set ψm : M → ℝ := fun y ↦ max (-ψ y) 0 with hψm
  have hpL : LipschitzWith K ψp := hψ.max_const 0
  have hmL : LipschitzWith K ψm := hψ.neg.max_const 0
  have hpc : HasCompactSupport ψp := hψc.comp_left (g := fun t : ℝ ↦ max t 0) (by simp)
  have hmc : HasCompactSupport ψm := hψc.comp_left (g := fun t : ℝ ↦ max (-t) 0) (by simp)
  have hpΩ : tsupport ψp ⊆ Ω :=
    (tsupport_comp_subset (g := fun t : ℝ ↦ max t 0) (by simp) ψ).trans hψΩ
  have hmΩ : tsupport ψm ⊆ Ω :=
    (tsupport_comp_subset (g := fun t : ℝ ↦ max (-t) 0) (by simp) ψ).trans hψΩ
  have hP := abs_integral_inner_rgrad_halfDiffFn_le_of_nonneg (x := x) hμ hd₁ hd₂ hpL hpc hpΩ
    fun y ↦ le_max_right _ _
  have hM := abs_integral_inner_rgrad_halfDiffFn_le_of_nonneg (x := x) hμ hd₁ hd₂ hmL hmc hmΩ
    fun y ↦ le_max_right _ _
  have hae : ∀ᵐ y ∂μ, rgrad (E := 𝔼 n) ψ y = rgrad (E := 𝔼 n) ψp y - rgrad (E := 𝔼 n) ψm y ∧
      ‖rgrad (E := 𝔼 n) ψ y‖ = ‖rgrad (E := 𝔼 n) ψp y‖ + ‖rgrad (E := 𝔼 n) ψm y‖ := by
    have hneg : ∀ᵐ y ∂μ, rgrad (E := 𝔼 n) ψm y =
        if 0 < -ψ y then -rgrad (E := 𝔼 n) ψ y else 0 := by
      filter_upwards [ae_rgrad_posPart hμ (f := fun z ↦ -ψ z) hψ.continuous.neg] with y hy
      rw [← rgrad_neg]; exact hy
    filter_upwards [ae_rgrad_posPart hμ hψ.continuous, hneg,
      ae_rgrad_eq_zero_of_eq_zero hμ hψ.continuous] with y h1 h2 h3
    rcases lt_trichotomy (ψ y) 0 with h | h | h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt.2 h.le))] at h1
      rw [ite_eq_left_of_eq_true _ _ (eq_true (neg_pos.2 h))] at h2
      rw [h1, h2, zero_sub, neg_neg, norm_zero, zero_add, norm_neg]
      exact ⟨rfl, rfl⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [h]; exact lt_irrefl 0))] at h1
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [h, neg_zero]; exact lt_irrefl 0))] at h2
      rw [h1, h2, h3 h, sub_zero, norm_zero, add_zero]
      exact ⟨rfl, rfl⟩
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)] at h1
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by linarith))] at h2
      rw [h1, h2, sub_zero, norm_zero, add_zero]
      exact ⟨rfl, rfl⟩
  have hb : ∃ Kb : ℝ≥0, LipschitzWith Kb (halfDiffFn q₁ q₂ x) := lipschitzWith_halfDiffFn q₁ q₂ x
  obtain ⟨Kb, hKb⟩ := hb
  have hsplit : ∫ y, ⟪rgrad (E := 𝔼 n) (halfDiffFn q₁ q₂ x) y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ =
      ∫ y, ⟪rgrad (E := 𝔼 n) (halfDiffFn q₁ q₂ x) y, rgrad (E := 𝔼 n) ψp y⟫ ∂μ -
        ∫ y, ⟪rgrad (E := 𝔼 n) (halfDiffFn q₁ q₂ x) y, rgrad (E := 𝔼 n) ψm y⟫ ∂μ := by
    rw [← integral_sub (integrable_inner_rgrad_of_lipschitzWith hμ hKb hpL hpc)
      (integrable_inner_rgrad_of_lipschitzWith hμ hKb hmL hmc)]
    refine integral_congr_ae ?_
    filter_upwards [hae] with y hy
    rw [hy.1, inner_sub_right]
  have habs : ∫ y, |ψ y| ∂μ = ∫ y, ψp y ∂μ + ∫ y, ψm y ∂μ := by
    rw [← integral_add (hpL.continuous.integrable_of_hasCompactSupport hpc)
      (hmL.continuous.integrable_of_hasCompactSupport hmc)]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [hψp, hψm]
    rcases le_total (ψ y) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith), zero_add]
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith), add_zero]
  have hnorm : ∫ y, ‖rgrad (E := 𝔼 n) (excessFn q₁ q₂) y‖ / 2 * ‖rgrad (E := 𝔼 n) ψ y‖ ∂μ =
      (∫ y, ‖rgrad (E := 𝔼 n) (excessFn q₁ q₂) y‖ * ‖rgrad (E := 𝔼 n) ψp y‖ ∂μ) / 2 +
        (∫ y, ‖rgrad (E := 𝔼 n) (excessFn q₁ q₂) y‖ * ‖rgrad (E := 𝔼 n) ψm y‖ ∂μ) / 2 := by
    rw [← add_div, ← integral_add
      (integrable_norm_rgrad_mul_norm_rgrad hμ (lipschitzWith_excessFn q₁ q₂) hpL hpc)
      (integrable_norm_rgrad_mul_norm_rgrad hμ (lipschitzWith_excessFn q₁ q₂) hmL hmc),
      ← integral_div]
    refine integral_congr_ae ?_
    filter_upwards [hae] with y hy
    rw [hy.2]
    ring
  rw [hsplit, habs, hnorm, mul_add]
  rw [abs_le] at hP hM ⊢
  constructor <;> linarith [hP.1, hP.2, hM.1, hM.2]

end IntermediateCurvature
