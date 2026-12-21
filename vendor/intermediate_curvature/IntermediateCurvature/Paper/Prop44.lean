module

public import IntermediateCurvature.Paper.Prop44Residual
public import IntermediateCurvature.Paper.Prop44Cells
public import IntermediateCurvature.Paper.Prop44Maximal

/-!
# Proposition 4.4 at `r = 1`

**`prop44InputUnit : Conditional.Prop44InputUnit.{u} δc44 c44 c₀44 C44`** (paper pp. 9–11) and,
by the rescaling `Conditional.prop44Input_of_unit`, **`prop44Input`** at every scale.

Constants (explicit up to the universe-free choices `cyB`, `geoRad`, `geoTau`; no universe
parameter; `c`, `c₀` depend only on `n`, `C` only on `k`, `δ_c` on `n, k, A, η`, as `Prop44InputUnit` requires):
* `cstar44 n = 10^{-n²}` (the paper's `c_*`), `c₀44 n = c_*/4`;
* `c44 n = 1/(4 D(n) 4ⁿ)`, `D = bgDoublingConst`;
* `C44 n k = 2 · 40ᵏ` (`> 1`, `C(1 - c_*) ≥ 1/2` for `anchored_cell`, `≥ 20ᵏ (1 + 1)ᵏ` for
  `exists_cells` with `‖b‖ ≤ 1` on `B_{1/4}(p)`);
* `theta44 n η = min(η, c_*)/16`, `alphaQS44`/`radQS44` = `qsAlpha`/`qsRad` at `K = CP22 n`,
  radius factor `A + 1`, accuracy `θ`; `alpha44 = α_QS²/((k² + k + 1)² D₂(n))` (maximal-function
  level); `tau44 = 3c_*/(8(R + 1))`; `eta44` (Prop 2.2 accuracy `η₀`);
* `δc44 n k A η = min(harmDelta n k η₀, τ/(2(16·10⁵k + 1)), α_QS, 1/16)`.

Proof:
* `k = 0` (`prop44ConclUnit_zero`): `M = B̄_δ(p)` by a clopen argument, one cell
  `B_{1/4}(p) = M` at scale `t = sup_x d(p,x) ∈ (0, δ]` (`M` has a second point,
  `exists_ne_of_one_le`), `Y = M` with `w ↦ (0, w)`;
* `1 ≤ k` (`prop44ConclUnit_core`, constants as parameters, instantiated in
  `prop44ConclUnit_pos`): the good harmonic map `b`, the maximal good set
  `H = maxGood μ h α p` with `μ(H) ≥ μ(B_{1/4})/2` (Bishop–Gromov), the critical scale
  `ρ(q) = critScale b q c_*` (with `ρ(q)·8(R+1) ≤ 3`), the cells (in `MetricOf M`), the
  anchoring (paper (21), `anchored_cell`), and the residual clause
  (`residualAt_of_critical`).

Note: `C44 = 2·40ᵏ`
(the cell bound only needs `‖b‖ ≤ 1` on the good set, which
follows from the distortion bound and `b(p) = 0`); `δc44` is the explicit minimum above.
-/

@[expose] public section

noncomputable section

open Set Filter Metric MeasureTheory Manifold Bundle
open scoped ENNReal NNReal Manifold ContDiff Topology RealInnerProductSpace

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### Constants -/

/-- The paper's `c_* = 10^{-n²}`. -/
def cstar44 (n : ℕ) : ℝ := (1 / 10) ^ (n ^ 2)

/-- `c₀(n) = c_*/4`. -/
def c₀44 (n : ℕ) : ℝ := cstar44 n / 4

/-- `c(n) = 1/(4 D(n) 4ⁿ)`. -/
def c44 (n : ℕ) : ℝ := 1 / (4 * bgDoublingConst n * 4 ^ n)

/-- `C(n,k) = 2 · 40ᵏ`. -/
def C44 (_n k : ℕ) : ℝ := 2 * 40 ^ k

/-- The QS accuracy `θ = min(η, c_*)/16`. -/
def theta44 (n : ℕ) (η : ℝ) : ℝ := min η (cstar44 n) / 16

/-- The QS Ricci/defect level at `K = CP22 n`, radius factor `A + 1`, accuracy `θ`. -/
def alphaQS44 (n k : ℕ) (A η : ℝ) : ℝ := qsAlpha n k (CP22 n) (A + 1) (theta44 n η)

/-- The QS radius factor. -/
def radQS44 (n k : ℕ) (A η : ℝ) : ℝ := qsRad n k (CP22 n) (A + 1) (theta44 n η)

/-- The maximal-function level `α = α_QS² / ((k² + k + 1)² D₂(n))`. -/
def alpha44 (n k : ℕ) (A η : ℝ) : ℝ :=
  alphaQS44 n k A η ^ 2 / (((k : ℝ) ^ 2 + k + 1) ^ 2 * splitDoubling n)

/-- The bound `τ = 3c_*/(8(R + 1))` for the distortion `ε₁` of the good harmonic map. -/
def tau44 (n k : ℕ) (A η : ℝ) : ℝ := 3 * cstar44 n / (8 * (radQS44 n k A η + 1))

/-- The Prop 2.2 accuracy `η₀`. -/
def eta44 (n k : ℕ) (A η : ℝ) : ℝ :=
  min (tau44 n k A η / (16 * (k + 1)))
    (alpha44 n k A η / (2 * vitaliConst n * bgDoublingConst n ^ 2 * 32 ^ n))

/-- **`δ_c(n,k,A,η)`** of Proposition 4.4. -/
def δc44 (n k : ℕ) (A η : ℝ) : ℝ :=
  min (harmDelta n k (eta44 n k A η))
    (min (tau44 n k A η / (2 * (16 * 10 ^ 5 * k + 1))) (min (alphaQS44 n k A η) (1 / 16)))

section ConstFacts

variable {n k : ℕ} {A η : ℝ}

theorem cstar44_pos (n : ℕ) : 0 < cstar44 n := by unfold cstar44; positivity

theorem cstar44_le (n : ℕ) : cstar44 n ≤ 1 / 10 ^ n ^ 2 := by unfold cstar44; rw [one_div_pow]

theorem cstar44_le_one_tenth {n : ℕ} (hn : 1 ≤ n) : cstar44 n ≤ 1 / 10 := by
  unfold cstar44
  calc (1 / 10 : ℝ) ^ (n ^ 2) ≤ (1 / 10) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
    _ = 1 / 10 := pow_one _

theorem c₀44_pos (n : ℕ) : 0 < c₀44 n := by unfold c₀44; have := cstar44_pos n; positivity

theorem c44_pos (n : ℕ) : 0 < c44 n := by
  unfold c44; have := bgDoublingConst_pos n; positivity

theorem C44_pos (n k : ℕ) : 0 < C44 n k := by unfold C44; positivity

theorem theta44_pos (n : ℕ) (hη : 0 < η) : 0 < theta44 n η := by
  unfold theta44; have := cstar44_pos n; have : 0 < min η (cstar44 n) := lt_min hη this
  positivity

theorem alphaQS44_pos (hA : 0 < A) (hη : 0 < η) : 0 < alphaQS44 n k A η :=
  qsAlpha_pos n k (by linarith [one_le_CP22 n]) (by linarith) (theta44_pos n hη)

theorem radQS44_pos (hA : 0 < A) : 0 < radQS44 n k A η := by
  have hK : (0 : ℝ) ≤ CP22 n := by linarith [one_le_CP22 n]
  have h := qsRp_pos (k := k) hK (show (0 : ℝ) ≤ A + 1 + 1 by linarith)
    (qsRg_nonneg n (show 0 < A + 1 by linarith) (theta44 n η))
  unfold radQS44 qsRad qsRad5; linarith

theorem alpha44_pos (hA : 0 < A) (hη : 0 < η) : 0 < alpha44 n k A η := by
  have := alphaQS44_pos (n := n) (k := k) hA hη
  have := splitDoubling_pos n
  unfold alpha44; positivity

theorem tau44_pos (hA : 0 < A) (_hη : 0 < η) : 0 < tau44 n k A η := by
  have := (radQS44_pos (n := n) (k := k) (η := η) hA).le
  have := cstar44_pos n
  unfold tau44; positivity

theorem eta44_pos (hA : 0 < A) (hη : 0 < η) : 0 < eta44 n k A η := by
  have := tau44_pos (n := n) (k := k) hA hη
  have := alpha44_pos (n := n) (k := k) hA hη
  have := vitaliConst_pos n
  have := bgDoublingConst_pos n
  unfold eta44; exact lt_min (by positivity) (by positivity)

theorem δc44_pos (hA : 0 < A) (hη : 0 < η) : 0 < δc44 n k A η := by
  have h1 := harmDelta_pos (n := n) (k := k) (eta44_pos (n := n) (k := k) hA hη)
  have h2 := tau44_pos (n := n) (k := k) hA hη
  have h3 := alphaQS44_pos (n := n) (k := k) hA hη
  unfold δc44
  exact lt_min h1 (lt_min (by positivity) (lt_min h3 (by norm_num)))

theorem δc44_le_sixteenth : δc44 n k A η ≤ 1 / 16 :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

theorem δc44_le_harmDelta : δc44 n k A η ≤ harmDelta n k (eta44 n k A η) := min_le_left _ _

theorem δc44_le_alphaQS44 : δc44 n k A η ≤ alphaQS44 n k A η :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))

theorem theta44_le (n : ℕ) (hη : 0 < η) :
    6 * theta44 n η ≤ η ∧ 16 * theta44 n η ≤ cstar44 n := by
  have h3 : 0 < min η (cstar44 n) := lt_min hη (cstar44_pos n)
  unfold theta44
  have h1 := min_le_left η (cstar44 n)
  have h2 := min_le_right η (cstar44 n)
  constructor <;> linarith

/-- The distortion `ε₁` of the good harmonic map is at most `τ`. -/
theorem prop44Dis_le_tau44 (hA : 0 < A) (hη : 0 < η) :
    prop44Dis k (eta44 n k A η) (δc44 n k A η) ≤ tau44 n k A η := by
  have hδ := δc44_pos (n := n) (k := k) hA hη
  have hδ1 : δc44 n k A η ≤ 1 := by linarith [δc44_le_sixteenth (n := n) (k := k) (A := A) (η := η)]
  have hE := eucFrameErr_four_le hδ hδ1
  have hη₀ := eta44_pos (n := n) (k := k) hA hη
  have hτ0 := tau44_pos (n := n) (k := k) hA hη
  have hη₀τ : eta44 n k A η ≤ tau44 n k A η / (16 * (k + 1)) := min_le_left _ _
  have hδτ : δc44 n k A η ≤ tau44 n k A η / (2 * (16 * 10 ^ 5 * k + 1)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  rw [prop44Dis]
  generalize eta44 n k A η = η₀ at *
  generalize δc44 n k A η = δ at *
  generalize tau44 n k A η = τ at *
  generalize eucFrameErr 4 δ⁻¹ δ = E at *
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : 8 * k * η₀ ≤ τ / 2 := by
    rw [le_div_iff₀ (by positivity)] at hη₀τ; nlinarith
  have h2 : (16 * 10 ^ 5 * k + 1) * δ ≤ τ / 2 := by
    rw [le_div_iff₀ (by positivity)] at hδτ; nlinarith
  nlinarith

/-- The admissible defect level `β = α · D₂(n)` of the residual step. -/
theorem alpha44_spec :
    ((k : ℝ) ^ 2 + k + 1) ^ 2 * (alpha44 n k A η * splitDoubling n) ≤ alphaQS44 n k A η ^ 2 := by
  have := splitDoubling_pos n
  unfold alpha44
  generalize alphaQS44 n k A η = a
  apply le_of_eq
  field_simp

/-- The weak-(1,1) bound leaves half of `B_{1/4}(p)`. -/
theorem eta44_real (hA : 0 < A) (hη : 0 < η) :
    vitaliConst n / alpha44 n k A η * prop44Def n (eta44 n k A η) *
      (bgDoublingConst n * 4 ^ n) ≤ 1 / 2 := by
  have hα := alpha44_pos (n := n) (k := k) hA hη
  have hη₀α : eta44 n k A η ≤
      alpha44 n k A η / (2 * vitaliConst n * bgDoublingConst n ^ 2 * 32 ^ n) := min_le_right _ _
  have hV := vitaliConst_pos n
  have hD := bgDoublingConst_pos n
  rw [prop44Def]
  generalize eta44 n k A η = η₀ at *
  generalize alpha44 n k A η = α at *
  generalize vitaliConst n = V at *
  generalize bgDoublingConst n = D at *
  have h32 : (8 : ℝ) ^ n * 4 ^ n = 32 ^ n := by rw [← mul_pow]; norm_num
  have : V / α * (η₀ * (D * 8 ^ n)) * (D * 4 ^ n) =
      η₀ * (2 * V * D ^ 2 * 32 ^ n) / (2 * α) := by
    rw [← h32]; field_simp
  rw [this, div_le_iff₀ (by positivity)]
  rw [le_div_iff₀ (by positivity)] at hη₀α
  linarith

theorem c44_mul (n : ℕ) : c44 n * (bgDoublingConst n * 4 ^ n) ≤ 1 / 4 := by
  have := bgDoublingConst_pos n
  unfold c44
  apply le_of_eq
  field_simp

theorem C44_spec (n k : ℕ) (hn : 1 ≤ n) :
    1 < C44 n k ∧ 1 / 2 ≤ C44 n k * (1 - cstar44 n) ∧ (40 : ℝ) ^ k ≤ C44 n k := by
  have h40 : (1 : ℝ) ≤ 40 ^ k := one_le_pow₀ (by norm_num)
  have hc := cstar44_le_one_tenth hn
  unfold C44
  refine ⟨by linarith, by nlinarith, by linarith⟩

end ConstFacts

/-! ### Helpers -/

/-- The distortion is bounded by any pointwise bound on `B̄_s(q)²`. -/
theorem distortionFn_le_of_forall {X V : Type*} [PseudoMetricSpace X] [PseudoMetricSpace V]
    {b : X → V} {q : X} {s e : ℝ} (hs : 0 ≤ s)
    (h : ∀ x ∈ closedBall q s, ∀ y ∈ closedBall q s, |dist x y - dist (b x) (b y)| ≤ e) :
    distortionFn b q s ≤ e := by
  unfold distortionFn
  refine csSup_le ⟨_, ⟨(q, q), ⟨mem_closedBall_self hs, mem_closedBall_self hs⟩, rfl⟩⟩ ?_
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  exact h x hx y hy

theorem eball_subset_eball_of_mem {M : Type*} [EMetricSpace M] {p q : M} {s t r : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hq : q ∈ eball p (ENNReal.ofReal t)) (hr : s + t ≤ r) :
    eball q (ENNReal.ofReal s) ⊆ eball p (ENNReal.ofReal r) := by
  intro x hx
  rw [mem_eball] at hx hq ⊢
  calc edist x p ≤ edist x q + edist q p := edist_triangle _ _ _
    _ < ENNReal.ofReal s + ENNReal.ofReal t := ENNReal.add_lt_add hx hq
    _ = ENNReal.ofReal (s + t) := (ENNReal.ofReal_add hs ht).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hr

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- A manifold of positive dimension has a second point. -/
theorem exists_ne_of_one_le (hn : 1 ≤ n) (p : M) : ∃ x : M, x ≠ p := by
  by_contra h
  push Not at h
  set e := chartAt (𝔼 n) p
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_target _ (mem_chart_target (𝔼 n) p)
  set v : 𝔼 n := PiLp.single 2 (⟨0, hn⟩ : Fin n) (ε / 2)
  have hv : ‖v‖ = ε / 2 := by
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hmem : e p + v ∈ e.target := hball (by
    rw [mem_ball, dist_self_add_left, hv]; linarith)
  have h1 := e.right_inv hmem
  rw [h (e.symm (e p + v))] at h1
  have : v = 0 := by
    have := congrArg (· - e p) h1
    simpa using this.symm
  rw [this, norm_zero] at hv
  linarith

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M] {μ : Measure M}

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- **Prop 4.4, the case `k = 0`** (plan §2.4 step 1): `M = B̄_δ(p)`, one cell `B_{1/4}(p) = M`
at scale `t = sup_x d(p,x) ∈ (0, δ]`, and `Y = M`. -/
theorem prop44ConclUnit_zero (hn : 1 ≤ n) {A η δ cn c0 C : ℝ} (hA : 0 < A) (hη : 0 < η)
    (hδ : 0 < δ) (hδ4 : δ < 1 / 4) (hcn : cn ≤ 1) (hc0 : c0 ≤ 1 / 2) (hC : 1 < C) {p : M}
    {f : MetricOf M → 𝔼 0} (hf : GHClose f (toMetricOf p) 0 δ⁻¹ δ) :
    Conditional.Prop44ConclUnit 0 A η cn c0 C M μ p := by
  have hδi : δ < δ⁻¹ := by
    rw [lt_inv_comm₀ hδ hδ]; nlinarith [inv_pos.2 hδ, mul_inv_cancel₀ hδ.ne']
  -- every point is within `δ` of `p`
  set S : Set M := closedEBall p (ENNReal.ofReal δ) with hS
  have hSo : S = eball p (ENNReal.ofReal δ⁻¹) := by
    ext x
    constructor
    · intro hx
      rw [hS, mem_closedEBall] at hx
      rw [mem_eball]
      exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hδi)
    · intro hx
      have hx' := (mem_eball_iff_toMetricOf (x := p) (y := x)).1 hx
      have hd := hf.distortion (toMetricOf x) (ball_subset_closedBall hx') (toMetricOf p)
        (mem_closedBall_self (by positivity))
      have h0 : dist (f (toMetricOf x)) (f (toMetricOf p)) = 0 := by
        rw [Subsingleton.elim (f (toMetricOf x)) (f (toMetricOf p)), dist_self]
      rw [h0, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at hd
      rw [hS, mem_closedEBall_iff_toMetricOf hδ.le, mem_closedBall]
      exact hd
  have hclopen : IsClopen S := ⟨isClosed_closedEBall, by rw [hSo]; exact isOpen_eball⟩
  have hSu : S = univ := (isClopen_iff.1 hclopen).resolve_left
    (Set.nonempty_iff_ne_empty.1 ⟨p, mem_closedEBall_self⟩)
  have hall : ∀ x : M, dist (toMetricOf x) (toMetricOf p) ≤ δ := by
    intro x
    have hx : x ∈ S := by rw [hSu]; trivial
    rw [hS, mem_closedEBall_iff_toMetricOf hδ.le, mem_closedBall] at hx
    exact hx
  -- the scale `t = sup_x d(x, p)`
  set s := sSup (range fun x : M ↦ dist (toMetricOf x) (toMetricOf p)) with hs
  have hbdd : BddAbove (range fun x : M ↦ dist (toMetricOf x) (toMetricOf p)) :=
    ⟨δ, by rintro _ ⟨x, rfl⟩; exact hall x⟩
  have hle : ∀ x : M, dist (toMetricOf x) (toMetricOf p) ≤ s := fun x ↦
    le_csSup hbdd ⟨x, rfl⟩
  have hsδ : s ≤ δ := csSup_le ⟨_, ⟨p, rfl⟩⟩ (by rintro _ ⟨x, rfl⟩; exact hall x)
  obtain ⟨x₁, hx₁⟩ := exists_ne_of_one_le hn p
  have hs0 : 0 < s := (dist_pos.2 (show toMetricOf x₁ ≠ toMetricOf p from hx₁)).trans_le
    (hle x₁)
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := exists_lt_of_lt_csSup (⟨_, ⟨p, rfl⟩⟩ :
    (range fun x : M ↦ dist (toMetricOf x) (toMetricOf p)).Nonempty) (half_lt_self hs0)
  -- the cell
  set G : Set M := eball p (ENNReal.ofReal (1 / 4)) with hG
  have hGu : ∀ x : M, x ∈ G := by
    intro x
    rw [hG, mem_eball_iff_toMetricOf, mem_ball]
    linarith [hall x]
  have : Subsingleton (𝔼 0) := ⟨fun v w ↦ by ext i; exact i.elim0⟩
  have := properSpace_metricOf 𝓘(ℝ, 𝔼 n) M
  refine ⟨1, G, fun _ ↦ p, fun _ ↦ s, fun _ ↦ G, le_rfl, measurableSet_eball, subset_rfl,
    fun _ ↦ measurableSet_eball, fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
    (iUnion_const G).symm, ?_, ?_, fun _ ↦ ⟨hGu p, hs0, by linarith, ?_, ?_⟩⟩
  · calc ENNReal.ofReal cn * μ (eball p 1) ≤ 1 * μ G := by
          gcongr
          · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hcn
          · exact fun x _ ↦ hGu x
      _ = μ G := one_mul _
  · simp; linarith
  · intro x _
    rw [mem_eball_iff_toMetricOf, mem_ball]
    calc dist (toMetricOf x) (toMetricOf p) ≤ s := hle x
      _ < C * s := by nlinarith
  · refine ⟨MetricOf M, inferInstance, inferInstance,
      (isLengthSpace_metricOf 𝓘(ℝ, 𝔼 n) M).isGeodesicSpace, toMetricOf p, toMetricOf a, ?_,
      fun w ↦ WithLp.toLp 2 ((0 : 𝔼 0), w), ?_⟩
    · rw [dist_comm]; nlinarith
    · exact (isPointedApprox_toLp_subsingleton (0 : 𝔼 0) (toMetricOf p) (A * s) (η * s)
        (by positivity)).ghClose (by positivity)

/-- **Prop 4.4 for `1 ≤ k`, core** (plan §2.4 steps 2–6, §4.6 P6), with the constants as
parameters subject to the explicit inequalities used in the proof (discharged for the explicit
constants in `prop44ConclUnit_pos`). -/
theorem prop44ConclUnit_core (hn : 2 ≤ n) (hμ : IsRiemannianVolume n M μ) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k < n) {A η δ η₀ θ cs α R αq cn c0 C : ℝ} (hA : 0 < A) (hη1 : η ≤ 1)
    (hδ : 0 < δ) (hδ16 : δ ≤ 1 / 16) (hη₀ : 0 < η₀) (hδh : δ ≤ harmDelta n k η₀)
    (hRdef : qsRad n k (CP22 n) (A + 1) θ = R) (hαqdef : qsAlpha n k (CP22 n) (A + 1) θ = αq)
    (hR0 : 0 < R) (hcs0 : 0 < cs) (hcs1 : cs ≤ 1 / 10)
    (hε₁τ : prop44Dis k η₀ δ ≤ 3 * cs / (8 * (R + 1))) (hδα : δ ≤ αq) (hθ : 0 < θ)
    (hθη : 6 * θ ≤ η) (hθc : 16 * θ ≤ cs) (hα0 : 0 < α)
    (hβα : ((k : ℝ) ^ 2 + k + 1) ^ 2 * (α * splitDoubling n) ≤ αq ^ 2)
    (hreal : vitaliConst n / α * prop44Def n η₀ * (bgDoublingConst n * 4 ^ n) ≤ 1 / 2)
    (hcn0 : 0 ≤ cn) (hcn : cn * (bgDoublingConst n * 4 ^ n) ≤ 1 / 4) (hc0 : c0 = cs / 4)
    (hC : 1 < C) (hCc : 1 / 2 ≤ C * (1 - cs)) (hC40 : (40 : ℝ) ^ k ≤ C)
    (hRic : RicciGE n M (-δ)) {p : M} {f : MetricOf M → 𝔼 k}
    (hf : GHClose f (toMetricOf p) 0 δ⁻¹ δ) :
    Conditional.Prop44ConclUnit k A η cn c0 C M μ p := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  have : SFinite μ := by
    have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ; infer_instance
  set K := CP22 n with hKdef
  set D := bgDoublingConst n with hDdef
  set V := vitaliConst n with hVdef
  have hK : 0 < K := by linarith [one_le_CP22 n]
  have hτ38 : 3 * cs / (8 * (R + 1)) ≤ 3 * cs / 8 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have hτ1 : 3 * cs / (8 * (R + 1)) * (8 * (R + 1)) = 3 * cs := by field_simp
  have hαq : 0 < αq := hδ.trans_le hδα
  have hD0 : 0 < D := bgDoublingConst_pos n
  have hV0 : 0 < V := vitaliConst_pos n
  -- F2: the good harmonic map
  obtain ⟨b, hbp, hbs, hbl, hbg, hbdis, hbint⟩ :=
    exists_good_harmonic hn hμ hk hkn hη₀ hδ hδh hRic hf
  set ε₁ := prop44Dis k η₀ δ with hε₁
  set τ := 3 * cs / (8 * (R + 1)) with hτdef
  -- the map into `ℝᵏ`
  set b'' : M → 𝔼 k := fun y ↦ WithLp.toLp 2 fun a ↦ b a y with hb''
  set b' : MetricOf M → 𝔼 k := fun z ↦ b'' (ofMetricOf z) with hb'
  set p' := toMetricOf p with hp'
  have hb'p : b' p' = 0 := by
    ext a
    simp [hb', hb'', p']
    exact hbp a
  -- Lipschitz bound on `B_4(p)`
  set Λ : ℝ≥0 := ⟨k * K, by positivity⟩ with hΛ
  have hcompL : ∀ a, LipschitzOnWith ⟨K, hK.le⟩ (b a) (eball p (ENNReal.ofReal 4)) := by
    intro a
    have e : (2 : ℝ) * 4 = 8 := by norm_num
    refine lipschitzOnWith_of_norm_rgrad_le_on_eball (E := 𝔼 n) ?_ ?_
    · rw [e]
      exact ((hbs a).mono (eball_subset_eball (ENNReal.ofReal_le_ofReal (by norm_num)))).of_le
        (by simp)
    · intro y hy
      rw [e] at hy
      exact hbg a y hy
  have hLip : LipschitzOnWith Λ b' (ball p' 4) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have hL : ∀ a, LipschitzOnWith ⟨K, hK.le⟩ (fun z : MetricOf M ↦ b a (ofMetricOf z))
        (ball p' 4) := fun a z hz w hw ↦
      hcompL a ((mem_eball_iff_toMetricOf).2 hz) ((mem_eball_iff_toMetricOf).2 hw)
    rw [dist_eq_norm]
    refine (norm_le_sum_abs _).trans ?_
    calc ∑ a, |(b' x - b' y) a| ≤ ∑ _a : Fin k, K * dist x y :=
          Finset.sum_le_sum fun a _ ↦ by
            have h' : dist (b a (ofMetricOf x)) (b a (ofMetricOf y)) ≤ K * dist x y :=
              (hL a).dist_le_mul x hx y hy
            simpa [hb', hb'', Real.dist_eq] using h'
      _ = Λ * dist x y := by
          change _ = ((k : ℝ) * K) * dist x y
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- distortion on `B̄_1(p)`
  have hdis1 : ∀ x ∈ closedBall p' 1, ∀ y ∈ closedBall p' 1,
      |dist x y - dist (b' x) (b' y)| ≤ ε₁ := by
    intro x hx y hy
    have hx' : ofMetricOf x ∈ closedEBall p 1 := by
      have := (mem_closedEBall_iff_toMetricOf (x := p) (y := ofMetricOf x) zero_le_one).2 hx
      rwa [ENNReal.ofReal_one] at this
    have hy' : ofMetricOf y ∈ closedEBall p 1 := by
      have := (mem_closedEBall_iff_toMetricOf (x := p) (y := ofMetricOf y) zero_le_one).2 hy
      rwa [ENNReal.ofReal_one] at this
    have := hbdis _ hx' _ hy'
    rw [dist_eq_norm (b' x)]
    exact this
  have hX : HasApproxSegments (MetricOf M) :=
    (isLengthSpace_metricOf 𝓘(ℝ, 𝔼 n) M).hasApproxSegments
  have hdiffq : ∀ q ∈ eball p (ENNReal.ofReal 16), MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 k) b'' q := by
    intro q hq
    have hφ : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, Fin k → ℝ) (fun y a ↦ b a y) q :=
      mdifferentiableAt_pi_space.2 fun a ↦
        ((hbs a).contMDiffAt (isOpen_eball.mem_nhds hq)).mdifferentiableAt (by simp)
    have hL : MDifferentiableAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, 𝔼 k)
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm :
          (Fin k → ℝ) →L[ℝ] 𝔼 k) (fun a ↦ b a q) :=
      (ContinuousLinearMap.contMDiffAt _).mdifferentiableAt (n := 1) one_ne_zero
    exact hL.comp q hφ
  have h14 : ∀ q ∈ eball p (ENNReal.ofReal (1 / 4)), dist (toMetricOf q) p' < 1 / 4 :=
    fun q hq ↦ mem_ball.1 ((mem_eball_iff_toMetricOf).1 hq)
  have h1416 : eball p (ENNReal.ofReal (1 / 4)) ⊆ eball p (ENNReal.ofReal 16) :=
    eball_subset_eball (ENNReal.ofReal_le_ofReal (by norm_num))
  -- the critical scale at points of `B_{1/4}(p)`
  have hcrit : ∀ z : MetricOf M, ofMetricOf z ∈ eball p (ENNReal.ofReal (1 / 4)) →
      0 < critScale b' z cs ∧ critScale b' z cs < 3 / 4 ∧
      distortionFn b' z (critScale b' z cs) = cs * critScale b' z cs ∧
      (∀ r ∈ Ioc (critScale b' z cs) (3 / 4), distortionFn b' z r < cs * r) ∧
      critScale b' z cs * (8 * (R + 1)) ≤ 3 := by
    intro z hz
    have hq' : dist z p' < 1 / 4 := h14 _ hz
    have hsub1 : closedBall z (3 / 4) ⊆ closedBall p' 1 :=
      closedBall_subset_closedBall' (by linarith)
    have hsub4 : closedBall z (3 / 4) ⊆ ball p' 4 :=
      closedBall_subset_ball' (by linarith)
    have hLq := hLip.mono hsub4
    have h34 : distortionFn b' z (3 / 4) < cs * (3 / 4) :=
      (distortionFn_le_of_forall (by norm_num) fun x hx y hy ↦
        hdis1 x (hsub1 hx) y (hsub1 hy)).trans_lt (by linarith)
    have hsmall : ∃ r₀ ∈ Ioo (0 : ℝ) (3 / 4), cs * r₀ < distortionFn b' z r₀ :=
      exists_distortionFn_gt hkn (b := b'') (q := ofMetricOf z) (R := 3 / 4) (by norm_num)
        hLq (hdiffq _ (h1416 hz)) (show cs < 1 by linarith)
    obtain ⟨h1, h2, h3, h4⟩ := critScale_spec hX hLq h34 hsmall
    refine ⟨h1, h2, h3, h4, ?_⟩
    have hD : distortionFn b' z (critScale b' z cs) ≤ ε₁ :=
      distortionFn_le_of_forall h1.le fun x hx y hy ↦
        hdis1 x (hsub1 (closedBall_subset_closedBall h2.le hx)) y
          (hsub1 (closedBall_subset_closedBall h2.le hy))
    rw [h3] at hD
    have e1 := mul_le_mul_of_nonneg_right (hD.trans hε₁τ) (show (0 : ℝ) ≤ 8 * (R + 1) by linarith)
    rw [hτ1] at e1
    exact le_of_mul_le_mul_left (by linarith : cs * (critScale b' z cs * (8 * (R + 1))) ≤ cs * 3)
      hcs0
  -- the integrand and its measurability
  set hraw : M → ℝ := fun y ↦ defectSq (gramField (E := 𝔼 n) b y) +
    ∑ a, hsNormSq (rhess (𝔼 n) (b a) y) with hhraw
  set hfun : M → ℝ := (eball p (ENNReal.ofReal 16)).indicator hraw with hhfun
  have hmeas : Measurable hfun := by
    have := (continuousOn_splitExcessOne isOpen_eball hbs).measurable_piecewise
      (g := (0 : M → ℝ)) continuousOn_const measurableSet_eball
    rwa [Set.piecewise_eq_indicator] at this
  have hfeq : ∀ y ∈ eball p (ENNReal.ofReal 16), hfun y = hraw y := fun y hy ↦
    Set.indicator_of_mem hy _
  -- the good set
  set H := maxGood μ hfun α p with hHdef
  set B14 := eball p (ENNReal.ofReal (1 / 4)) with hB14
  have hHm : MeasurableSet H := measurableSet_maxGood hmeas α p
  have hH14 : H ⊆ B14 := fun q hq ↦ hq.1
  have hB1 : eball p 1 ⊆ eball p (ENNReal.ofReal 16) :=
    eball_subset_eball (ENNReal.one_le_ofReal.2 (by norm_num))
  have hint1 : ∫⁻ y in eball p 1, ENNReal.ofReal (hfun y) ∂μ ≤
      ENNReal.ofReal (prop44Def n η₀) * μ (eball p 1) := by
    rw [setLIntegral_congr_fun measurableSet_eball (fun y hy ↦ by rw [hfeq y (hB1 hy)])]
    exact hbint
  have hdoub : μ (eball p 1) ≤ ENNReal.ofReal (D * 4 ^ n) * μ B14 := by
    have h := measure_eball_le_mul_pow (by omega) hμ hδ.le hRic p (ρ₁ := 1 / 4) (ρ₂ := 1)
      (by norm_num) (by norm_num) (by nlinarith)
    have e : (1 : ℝ) / (1 / 4) = 4 := by norm_num
    rwa [e, ENNReal.ofReal_one] at h
  have hfin : μ B14 ≠ ⊤ := (measure_eball_lt_top hμ p _).ne
  have hbad : μ (B14 \ H) ≤ μ B14 / 2 := by
    calc μ (B14 \ H) ≤ ENNReal.ofReal (V / α) * ∫⁻ y in eball p 1, ENNReal.ofReal (hfun y) ∂μ :=
          measure_diff_maxGood_le hn hμ hδ.le (by linarith) hRic hmeas hα0 p
      _ ≤ ENNReal.ofReal (V / α) * (ENNReal.ofReal (prop44Def n η₀) *
            (ENNReal.ofReal (D * 4 ^ n) * μ B14)) := by
          gcongr; exact hint1.trans (by gcongr)
      _ = ENNReal.ofReal (V / α * prop44Def n η₀ * (D * 4 ^ n)) * μ B14 := by
          have hdef0 : 0 ≤ prop44Def n η₀ := by unfold prop44Def; positivity
          rw [ENNReal.ofReal_mul (mul_nonneg (div_nonneg hV0.le hα0.le) hdef0),
            ENNReal.ofReal_mul (div_nonneg hV0.le hα0.le)]
          ring
      _ ≤ ENNReal.ofReal (1 / 2) * μ B14 := by gcongr
      _ = μ B14 / 2 := by
          rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, div_eq_mul_inv,
            mul_comm]
  have hBH : μ B14 ≤ 2 * μ H := by
    have h1 : μ B14 ≤ μ H + μ B14 / 2 := by
      calc μ B14 ≤ μ (H ∪ (B14 \ H)) := measure_mono fun x hx ↦ by
            by_cases h : x ∈ H
            · exact Or.inl h
            · exact Or.inr ⟨hx, h⟩
        _ ≤ μ H + μ (B14 \ H) := measure_union_le _ _
        _ ≤ _ := by gcongr
    have h2 : μ B14 / 2 ≤ μ H := by
      have h3 : μ B14 / 2 + μ B14 / 2 ≤ μ H + μ B14 / 2 := by rw [ENNReal.add_halves]; exact h1
      exact (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top hfin two_ne_zero)).1 h3
    calc μ B14 = 2 * (μ B14 / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
      _ ≤ 2 * μ H := by gcongr
  have hHpos : μ H ≠ 0 := by
    intro h0
    have := measure_eball_pos hμ p (show (0 : ℝ) < 1 / 4 by norm_num)
    rw [← hB14] at this
    have := hBH.trans_eq (by rw [h0, mul_zero])
    exact (ne_of_gt ‹0 < μ B14›) (le_antisymm this zero_le)
  have hHfin : μ H ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hH14)
  -- cells, in `MetricOf M`
  let : MeasurableSpace (MetricOf M) := ‹MeasurableSpace M›
  have : OpensMeasurableSpace (MetricOf M) := inferInstanceAs (OpensMeasurableSpace M)
  let ν : Measure (MetricOf M) := μ
  let H' : Set (MetricOf M) := H
  have hρH : ∀ z ∈ H', 0 < critScale b' z cs ∧ critScale b' z cs ≤ 1 := fun z hz ↦
    ⟨(hcrit z (hH14 hz)).1, (hcrit z (hH14 hz)).2.1.le.trans (by norm_num)⟩
  have hbH : ∀ z ∈ H', ‖b' z‖ ≤ 1 := by
    intro z hz
    have hz' : dist z p' < 1 / 4 := h14 _ (hH14 hz)
    have := hdis1 z (mem_closedBall.2 (by linarith)) p' (mem_closedBall_self zero_le_one)
    rw [hb'p, dist_zero_right, abs_le] at this
    linarith
  have hHU : H' ⊆ ball p' 1 := fun z hz ↦ by
    have hz' : dist z p' < 1 / 4 := h14 _ (hH14 hz)
    exact mem_ball.2 (by linarith)
  obtain ⟨N, qs, E, hN, hqH, hEm, hdisj, hEsub, hHE, hsum⟩ :=
    exists_cells ν (H := H') hHm hHfin hHpos isOpen_ball hHU
      (hLip.continuousOn.mono (ball_subset_ball (by norm_num))) (ρ := fun z ↦ critScale b' z cs)
      hρH (B := 1) hbH
  refine ⟨N, ⋃ j, E j, fun j ↦ ofMetricOf (qs j), fun j ↦ critScale b' (qs j) cs, E, hN,
    MeasurableSet.iUnion hEm, iUnion_subset fun j x hx ↦ hH14 (hEsub j hx).1, hEm, hdisj, rfl,
    ?_, ?_, fun j ↦ ?_⟩
  · -- the measure of `G`
    have hG : μ H ≤ 2 * μ (⋃ j, E j) := hHE
    calc ENNReal.ofReal cn * μ (eball p 1)
        ≤ ENNReal.ofReal cn * (ENNReal.ofReal (D * 4 ^ n) * μ B14) := by gcongr
      _ ≤ ENNReal.ofReal (1 / 4) * μ B14 := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hcn0]
          exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hcn) zero_le
      _ ≤ ENNReal.ofReal (1 / 4) * (4 * μ (⋃ j, E j)) := by
          gcongr
          calc μ B14 ≤ 2 * μ H := hBH
            _ ≤ 2 * (2 * μ (⋃ j, E j)) := by gcongr
            _ = 4 * μ (⋃ j, E j) := by rw [← mul_assoc]; norm_num
      _ = μ (⋃ j, E j) := by
          rw [← mul_assoc, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp,
            ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
  · -- the sum of the scales
    calc ∑ j, critScale b' (qs j) cs ^ k ≤ 20 ^ k * (1 + 1) ^ k := hsum
      _ = 40 ^ k := by rw [← mul_pow]; norm_num
      _ ≤ C := hC40
  · -- each cell
    have hqB : ofMetricOf (qs j) ∈ B14 := hH14 (hqH j)
    obtain ⟨hρ0, hρ34, hDρ, hmax, hρR⟩ := hcrit (qs j) hqB
    set ρ := critScale b' (qs j) cs with hρ
    have hqj : dist (qs j) p' < 1 / 4 := h14 _ hqB
    refine ⟨hqB, hρ0, by linarith, ?_, ?_⟩
    · intro x hx
      obtain ⟨hxH, hxb⟩ := hEsub j hx
      have hx' : dist (toMetricOf x) p' < 1 / 4 := h14 _ (hH14 hxH)
      have hdx : dist (toMetricOf x) (qs j) ≤ 3 / 4 := by
        have := dist_triangle_right (toMetricOf x) (qs j) p'
        linarith
      have hsub4 : closedBall (qs j) (3 / 4) ⊆ ball p' 4 :=
        closedBall_subset_ball' (by linarith)
      have := anchored_cell (x := toMetricOf x) (hLip.mono hsub4) hρ0 hC hCc hmax hdx (mem_ball.1 hxb)
      exact (mem_eball_iff_toMetricOf).2 (mem_ball.2 this)
    · -- the residual clause
      have hRρ : R * ρ ≤ 3 / 8 := by linarith [hρR, hρ0]
      have hU16 : eball (ofMetricOf (qs j)) (ENNReal.ofReal (R * ρ)) ⊆
          eball p (ENNReal.ofReal 16) :=
        eball_subset_eball_of_mem (mul_pos hR0 hρ0).le (by norm_num) hqB (by linarith)
      have hU8 : eball (ofMetricOf (qs j)) (ENNReal.ofReal (R * ρ)) ⊆
          eball p (ENNReal.ofReal 8) :=
        eball_subset_eball_of_mem (mul_pos hR0 hρ0).le (by norm_num) hqB (by linarith)
      have hRic' : RicciGE n M (-(αq / ρ ^ 2)) := by
        have hle : δ ≤ αq / ρ ^ 2 :=
          hδα.trans (le_div_self hαq.le (pow_pos hρ0 2) (pow_le_one₀ hρ0.le (by linarith)))
        exact fun x e v ↦ le_trans (mul_le_mul_of_nonneg_right (neg_le_neg hle) (sq_nonneg _))
          (hRic x e v)
      have hdef := setLIntegral_le_of_mem_maxGood (by omega) hμ hδ.le (by linarith) hRic
        hα0.le (hqH j) (s := R * ρ) (mul_pos hR0 hρ0) hRρ
      have hdef' : ∫⁻ y in eball (ofMetricOf (qs j)) (ENNReal.ofReal (R * ρ)),
          ENNReal.ofReal (hraw y) ∂μ ≤ ENNReal.ofReal (α * splitDoubling n) *
            μ (eball (ofMetricOf (qs j)) (ENNReal.ofReal (R * ρ))) := by
        refine le_of_eq_of_le ?_ hdef
        exact setLIntegral_congr_fun measurableSet_eball (fun y hy ↦ by rw [hfeq y (hU16 hy)])
      rw [← hRdef] at hU16 hU8 hdef'
      rw [← hαqdef] at hRic' hβα
      rw [hc0]
      exact residualAt_of_critical hn hμ (K := K) (A := A) (η := η) (θ := θ) (c := cs)
        (ρ := ρ) (β := α * splitDoubling n) hK hA hθ hθη hη1 hθc hρ0 (by linarith) hRic'
        (fun a ↦ (hbs a).mono hU16) (fun a y hy ↦ hbl a y (hU16 hy))
        (fun a y hy ↦ hbg a y (hU8 hy)) (by have := splitDoubling_pos n; positivity) hβα hdef'
        hDρ

/-- **Prop 4.4 for `1 ≤ k`** with the explicit universe-free constants. -/
theorem prop44ConclUnit_pos (hn : 2 ≤ n) (hμ : IsRiemannianVolume n M μ) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k < n) {A η : ℝ} (hA : 0 < A) (hη : 0 < η) (hη1 : η < 1)
    (hRic : RicciGE n M (-δc44 n k A η)) {p : M} {f : MetricOf M → 𝔼 k}
    (hf : GHClose f (toMetricOf p) 0 (δc44 n k A η)⁻¹ (δc44 n k A η)) :
    Conditional.Prop44ConclUnit k A η (c44 n) (c₀44 n) (C44 n k) M μ p := by
  obtain ⟨hC1, hC2, hC3⟩ := C44_spec n k (by omega)
  obtain ⟨hθη, hθc⟩ := theta44_le n hη
  exact prop44ConclUnit_core hn hμ hk hkn (θ := theta44 n η) (cs := cstar44 n)
    (α := alpha44 n k A η) hA hη1.le (δc44_pos hA hη) δc44_le_sixteenth (eta44_pos hA hη)
    δc44_le_harmDelta rfl rfl (radQS44_pos hA) (cstar44_pos n)
    (cstar44_le_one_tenth (by omega)) (prop44Dis_le_tau44 hA hη) δc44_le_alphaQS44
    (theta44_pos n hη) hθη hθc (alpha44_pos hA hη) alpha44_spec (eta44_real hA hη)
    (c44_pos n).le (c44_mul n) rfl hC1 hC2 hC3 hRic hf

/-! ### Proposition 4.4 -/

/-- **Proposition 4.4 at `r = 1`** (paper pp. 9–11), with the explicit universe-free constants `δc44`,
`c44`, `c₀44`, `C44`. -/
theorem prop44InputUnit : Conditional.Prop44InputUnit.{u} δc44 c44 c₀44 C44 := by
  intro n k hn hkn A η hA hη hη1
  refine ⟨δc44_pos hA hη, by linarith [δc44_le_sixteenth (n := n) (k := k) (A := A) (η := η)],
    c44_pos n, C44_pos n k, c₀44_pos n, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ _ μ hμ p hRic hGH
  obtain ⟨f, hf⟩ := hGH
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine prop44ConclUnit_zero (n := n) (by omega) hA hη (δc44_pos hA hη)
      (by linarith [δc44_le_sixteenth (n := n) (k := 0) (A := A) (η := η)]) ?_ ?_ ?_ hf
    · unfold c44
      have := one_le_bgDoublingConst n
      have : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
      rw [div_le_one (by positivity)]; nlinarith
    · unfold c₀44; have := cstar44_le_one_tenth (n := n) (by omega); linarith
    · unfold C44; norm_num
  · exact prop44ConclUnit_pos hn hμ hk hkn hA hη hη1 hRic hf

/-- **Proposition 4.4 at every scale** (rescaling, `prop44Input_of_unit`). -/
theorem prop44Input : Conditional.Prop44Input.{u} δc44 c44 c₀44 C44 :=
  Conditional.prop44Input_of_unit prop44InputUnit

end IntermediateCurvature
