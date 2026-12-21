module

public import IntermediateCurvature.Splitting.AbreschGromoll
public import IntermediateCurvature.Splitting.SegmentFar
public import IntermediateCurvature.Splitting.Frame

/-!
# A split frame from a long segment (part 2)

Setting of Lemma 4.1: `GHClose f q (0, z₀) ℓ δ` into `ℝᵏ × Z` (`ℓ²`), `γ` isometric on
`[-ℓ, ℓ]` with `γ 0 = z₀`, `Ric ≥ -κ`. With `S₀ = ℓ/4`, the `k + 1` coordinate directions are
`(S₀ eₐ, 0)` (`a < k`) and `(0, S₀)` (`a = k`, along `γ`) (`segDirW`, `segDirS`), and the diagonal
direction of `a < b` is `(W a + W b, S a + S b)` at scale `√2 S₀`. For each direction,
`exists_far_pair_of_segment` gives far points, the Abresch–Gromoll estimate
(`excessFn_le_of_abreschGromoll`, `ρ = 40r`, far distance `ℓ/16`, `η = 9δ`) bounds the excess on
`B̄_{40r}(q)` by `121 ϑ r`, and the half differences are `ϑr/5`-close to the normalised
coordinates `segMu/T`. Since `S a = 0` for `a < b`, `segMu` is exactly additive
(`segMu_add_zero`), so the polarization relation holds with error `3ϑr/5`
(**`exists_splitFrame_of_segment`**: `IsSplitFrame (k + 1) (121 ϑ) (ℓ/(8r)) r q …`).

Hypotheses (in units of `r`, `0 < ϑ ≤ 1`): `100 δ ≤ ϑ r`, `10⁶ r ≤ ϑ ℓ`,
`(n - 1) κ (80 r)² ≤ 1` and the Abresch–Gromoll smallness
`2^{n+2} (agTau n (ℓ/16) κ (40r)² + 9δ) ≤ n ϑ^{n+1} 40 r` (the requirement in the
form of `excessFn_le_of_abreschGromoll`).

Note: the error is parametrised by `ϑ` (frame error
`121 ϑ`, far scale `L = ℓ/(8r)`) instead of an implicit `segFrameErr n r ℓ δ κ`; the hypotheses
`1280 r + 8δ ≤ ℓ`, `16 δ ≤ ℓ` are implied by the ones above. `Z` need not be proper or geodesic.
The `(k+1)`-st direction uses the far points `(0, γ(±S₀))` and the diagonal ones `(S₀ eₐ, γ(±S₀))`
at scale `√2 S₀`, so all directions along `γ` share `S₀` and no scale-consistency estimate for
`β_S` is needed.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### The directions -/

/-- The `ℝᵏ` part of the `a`-th direction: `S₀ eₐ` for `a < k`, `0` for `a = k`. -/
def segDirW (k : ℕ) (S₀ : ℝ) (a : Fin (k + 1)) : 𝔼 k :=
  if h : (a : ℕ) < k then S₀ • EuclideanSpace.single (⟨a, h⟩ : Fin k) (1 : ℝ) else 0

/-- The segment part of the `a`-th direction: `0` for `a < k`, `S₀` for `a = k`. -/
def segDirS (k : ℕ) (S₀ : ℝ) (a : Fin (k + 1)) : ℝ := if (a : ℕ) < k then 0 else S₀

lemma segDirS_nonneg {k : ℕ} {S₀ : ℝ} (h : 0 ≤ S₀) (a : Fin (k + 1)) : 0 ≤ segDirS k S₀ a := by
  unfold segDirS; split_ifs <;> simp [h]

lemma segDirS_of_lt {k : ℕ} (S₀ : ℝ) {a b : Fin (k + 1)} (hab : a < b) : segDirS k S₀ a = 0 := by
  have : (a : ℕ) < k := by have := b.isLt; have : (a : ℕ) < b := hab; omega
  simp [segDirS, this]

lemma segDir_norm {k : ℕ} {S₀ : ℝ} (h : 0 ≤ S₀) (a : Fin (k + 1)) :
    ‖segDirW k S₀ a‖ ^ 2 + segDirS k S₀ a ^ 2 = S₀ ^ 2 := by
  unfold segDirW segDirS
  split_ifs with ha
  · simp [norm_smul, PiLp.norm_single, abs_of_nonneg h]
  · simp

lemma inner_segDirW {k : ℕ} (S₀ : ℝ) {a b : Fin (k + 1)} (hab : a ≠ b) :
    ⟪segDirW k S₀ a, segDirW k S₀ b⟫ = 0 := by
  unfold segDirW
  split_ifs with ha hb
  · have hne : (⟨a, ha⟩ : Fin k) ≠ ⟨b, hb⟩ := fun h ↦ hab (Fin.ext (by simpa using h))
    rw [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left]
    simp [Ne.symm hne]
  · simp
  · simp
  · simp

lemma segDir_pair_norm {k : ℕ} {S₀ : ℝ} (h : 0 ≤ S₀) {a b : Fin (k + 1)} (hab : a < b) :
    ‖segDirW k S₀ a + segDirW k S₀ b‖ ^ 2 + (segDirS k S₀ a + segDirS k S₀ b) ^ 2 =
      (√2 * S₀) ^ 2 := by
  have h1 := segDir_norm h a
  have h2 := segDir_norm h b
  rw [segDirS_of_lt S₀ hab] at h1 ⊢
  rw [norm_add_sq_real, inner_segDirW S₀ hab.ne, mul_pow, Real.sq_sqrt (by norm_num)]
  linarith

/-! ### Arithmetic -/

/-- The error of one half difference: `Λ (X + 4Λ²/T)/T + 2δ ≤ ϑr/10`, `Λ = 3(40r + 2δ)`. -/
lemma seg_err_arith {r ϑ δ T X : ℝ} (hr : 0 < r) (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1) (hδ : 0 ≤ δ)
    (hδr : 100 * δ ≤ ϑ * r) (hT : 250000 * r ≤ ϑ * T) (hX : X ≤ 122 * ϑ * r) :
    3 * (40 * r + 2 * δ) * (X + 4 * (3 * (40 * r + 2 * δ)) ^ 2 / T) / T + 2 * δ ≤
      ϑ * r / 10 := by
  have hT0 : 0 < T := by
    by_contra h; push Not at h; nlinarith
  set Λ := 3 * (40 * r + 2 * δ) with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hϑr : ϑ * r ≤ r := by nlinarith
  have hΛr : Λ ≤ 121 * r := by rw [hΛ]; nlinarith
  have h1 : 4 * Λ ^ 2 / T ≤ ϑ * r := by
    rw [div_le_iff₀ hT0]
    have : Λ ^ 2 ≤ (121 * r) ^ 2 := pow_le_pow_left₀ hΛ0 hΛr 2
    nlinarith [mul_le_mul_of_nonneg_left hT hr.le]
  have h2 : Λ * (X + 4 * Λ ^ 2 / T) ≤ 121 * r * (123 * ϑ * r) :=
    (mul_le_mul_of_nonneg_left (by linarith) hΛ0).trans
      (mul_le_mul_of_nonneg_right hΛr (by positivity))
  have h3 : 121 * r * (123 * ϑ * r) / T ≤ ϑ * r / 16 := by
    rw [div_le_iff₀ hT0]
    nlinarith [mul_le_mul_of_nonneg_left hT hr.le, mul_le_mul_of_nonneg_right hϑ1 (sq_nonneg r)]
  have h4 := div_le_div_of_nonneg_right h2 hT0.le
  linarith

/-! ### One direction -/

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **One direction** `(w, S)` at scale `T ∈ [ℓ/4, ℓ]`: far points at distance `≥ ℓ/16`, excess
`≤ 121 ϑ r` on `B̄_{40r}(q)`, and the half difference `ϑr/5`-close to the coordinate. -/
theorem exists_seg_pair (hn : 2 ≤ n) (hμ : IsRiemannianVolume n M μ) {k : ℕ} {Z : Type*}
    [PseudoMetricSpace Z] {z₀ : Z} {γ : ℝ → Z} {q : M} {ℓ δ κ r ϑ : ℝ} (hr : 0 < r)
    (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1) (hδ : 0 ≤ δ) (hδr : 100 * δ ≤ ϑ * r) (hℓ : 10 ^ 6 * r ≤ ϑ * ℓ)
    (hκ : 0 ≤ κ) (hκr : ((n : ℝ) - 1) * κ * (80 * r) ^ 2 ≤ 1)
    (hsmall : 2 ^ (n + 2) * (agTau n (ℓ / 16) κ * (40 * r) ^ 2 + 9 * δ) ≤
      n * ϑ ^ (n + 1) * (40 * r))
    (hRic : RicciGE n M (-κ)) {f : MetricOf M → WithLp 2 ((𝔼 k) × Z)}
    (hf : GHClose f (toMetricOf q) (WithLp.toLp 2 (0, z₀)) ℓ δ) (hγ0 : γ 0 = z₀)
    (hγ : ∀ s ∈ Icc (-ℓ) ℓ, ∀ t ∈ Icc (-ℓ) ℓ, dist (γ s) (γ t) = |s - t|) {w : 𝔼 k} {S T : ℝ}
    (hS : 0 ≤ S) (hwS : ‖w‖ ^ 2 + S ^ 2 = T ^ 2) (hT1 : ℓ / 4 ≤ T) (hT2 : T ≤ ℓ) :
    ∃ q₁ q₂ : M, ℓ / 16 ≤ (edist q q₁).toReal ∧ ℓ / 16 ≤ (edist q q₂).toReal ∧
      ∀ y ∈ closedEBall q (ENNReal.ofReal (40 * r)), excessFn q₁ q₂ y ≤ 121 * ϑ * r ∧
        |halfDiffFn q₁ q₂ q y - (segMu γ w S (f (toMetricOf y)) -
          segMu γ w S (f (toMetricOf q))) / T| ≤ ϑ * r / 5 := by
  have hℓ0 : 0 < ℓ := by
    by_contra h; push Not at h; nlinarith
  have hℓr : 10 ^ 6 * r ≤ ℓ := by nlinarith
  have hδr' : δ ≤ r / 100 := by nlinarith
  have hT0 : 0 < T := by linarith
  have hTϑ : 250000 * r ≤ ϑ * T := by nlinarith
  obtain ⟨q₁, q₂, hf₁, hf₂, hex, hexp⟩ := exists_far_pair_of_segment (ρ := 40 * r) hf hγ0 hγ hT0
    hT2 hS hwS (by linarith) (by linarith)
  have hfar : ∀ q' : MetricOf M, T - 3 * δ ≤ dist (toMetricOf q) q' →
      ℓ / 16 + 3 * (40 * r) ≤ distFn q (ofMetricOf q') := fun q' h ↦ by
    change ℓ / 16 + 3 * (40 * r) ≤ dist (toMetricOf q) q'; linarith
  -- Abresch–Gromoll on `B̄_{40r}(q)`
  have hAG : ∀ y ∈ closedEBall q (ENNReal.ofReal (40 * r)),
      excessFn (ofMetricOf q₁) (ofMetricOf q₂) y ≤ 121 * ϑ * r := by
    intro y hy
    have h := excessFn_le_of_abreschGromoll hn hμ hκ hRic (x := q) (y := y) (ρ := 40 * r)
      (T := ℓ / 16) (η := 9 * δ) (by positivity) (by positivity) hϑ hϑ1
      (by rw [show 2 * (40 * r) = 80 * r by ring]; exact hκr) (hfar q₁ hf₁) (hfar q₂ hf₂) hex
      (distFn_le_of_mem_closedEBall (by positivity) hy)
    have hb : 2 ^ (n + 2) * (agTau n (ℓ / 16) κ * (40 * r) ^ 2 + 9 * δ) / (n * ϑ ^ n) ≤
        ϑ * (40 * r) := by
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hn0 : (0 : ℝ) < n := by linarith
      rw [div_le_iff₀ (by positivity)]
      calc _ ≤ n * ϑ ^ (n + 1) * (40 * r) := hsmall
        _ = ϑ * (40 * r) * (n * ϑ ^ n) := by ring
    linarith
  refine ⟨ofMetricOf q₁, ofMetricOf q₂, ?_, ?_, fun y hy ↦ ⟨hAG y hy, ?_⟩⟩
  · change ℓ / 16 ≤ dist (toMetricOf q) q₁; linarith
  · change ℓ / 16 ≤ dist (toMetricOf q) q₂; linarith
  have hyb : toMetricOf y ∈ closedBall (toMetricOf q) (40 * r) :=
    (mem_closedEBall_iff_toMetricOf (by positivity)).1 hy
  have hqb : toMetricOf q ∈ closedBall (toMetricOf q) (40 * r) :=
    mem_closedBall_self (by positivity)
  have hqe : q ∈ closedEBall q (ENNReal.ofReal (40 * r)) := mem_closedEBall_self
  have ey := hexp _ hyb
  have eq := hexp _ hqb
  have hXy : dist q₁ (toMetricOf y) + dist q₂ (toMetricOf y) - dist q₁ q₂ + 7 * δ ≤
      122 * ϑ * r := by
    have := hAG y hy; change dist q₁ (toMetricOf y) + dist q₂ (toMetricOf y) - dist q₁ q₂ ≤ _
      at this
    linarith
  have hXq : dist q₁ (toMetricOf q) + dist q₂ (toMetricOf q) - dist q₁ q₂ + 7 * δ ≤
      122 * ϑ * r := by
    have := hAG q hqe; change dist q₁ (toMetricOf q) + dist q₂ (toMetricOf q) - dist q₁ q₂ ≤ _
      at this
    linarith
  have ay := seg_err_arith hr hϑ hϑ1 hδ hδr hTϑ hXy
  have aq := seg_err_arith hr hϑ hϑ1 hδ hδr hTϑ hXq
  change |((dist q₂ (toMetricOf y) - dist q₁ (toMetricOf y)) / 2 -
    (dist q₂ (toMetricOf q) - dist q₁ (toMetricOf q)) / 2) -
      (segMu γ w S (f (toMetricOf y)) - segMu γ w S (f (toMetricOf q))) / T| ≤ ϑ * r / 5
  rw [sub_div (segMu γ w S (f (toMetricOf y))) (segMu γ w S (f (toMetricOf q))) T]
  have ey' := ey.trans ay
  have eq' := eq.trans aq
  rw [abs_le] at ey' eq' ⊢
  constructor <;> linarith

/-! ### The frame -/

/-- **A split frame from a long segment** (F1a): see the module docstring. -/
theorem exists_splitFrame_of_segment (hn : 2 ≤ n) (hμ : IsRiemannianVolume n M μ) {k : ℕ}
    {Z : Type*} [PseudoMetricSpace Z] {z₀ : Z} {γ : ℝ → Z} {q : M} {ℓ δ κ r ϑ : ℝ} (hr : 0 < r)
    (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1) (hδ : 0 ≤ δ) (hδr : 100 * δ ≤ ϑ * r) (hℓ : 10 ^ 6 * r ≤ ϑ * ℓ)
    (hκ : 0 ≤ κ) (hκr : ((n : ℝ) - 1) * κ * (80 * r) ^ 2 ≤ 1)
    (hsmall : 2 ^ (n + 2) * (agTau n (ℓ / 16) κ * (40 * r) ^ 2 + 9 * δ) ≤
      n * ϑ ^ (n + 1) * (40 * r))
    (hRic : RicciGE n M (-κ)) {f : MetricOf M → WithLp 2 ((𝔼 k) × Z)}
    (hf : GHClose f (toMetricOf q) (WithLp.toLp 2 (0, z₀)) ℓ δ) (hγ0 : γ 0 = z₀)
    (hγ : ∀ s ∈ Icc (-ℓ) ℓ, ∀ t ∈ Icc (-ℓ) ℓ, dist (γ s) (γ t) = |s - t|) :
    ∃ (q₁ q₂ : Fin (k + 1) → M) (p₁ p₂ : Fin (k + 1) → Fin (k + 1) → M),
      IsSplitFrame (k + 1) (121 * ϑ) (ℓ / (8 * r)) r q q₁ q₂ p₁ p₂ := by
  have hℓ0 : 0 < ℓ := by
    by_contra h; push Not at h; nlinarith
  set S₀ := ℓ / 4 with hS₀
  have hS₀0 : 0 ≤ S₀ := by positivity
  have hs2 : 1 ≤ √2 := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hs2' : √2 ≤ 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hpair := fun (w : 𝔼 k) (S T : ℝ) ↦ exists_seg_pair (μ := μ) (q := q) hn hμ hr hϑ hϑ1 hδ hδr
    hℓ hκ hκr hsmall hRic hf hγ0 hγ (w := w) (S := S) (T := T)
  have hdir : ∀ a : Fin (k + 1), ∃ q₁ q₂ : M, ℓ / 16 ≤ (edist q q₁).toReal ∧
      ℓ / 16 ≤ (edist q q₂).toReal ∧
      ∀ y ∈ closedEBall q (ENNReal.ofReal (40 * r)), excessFn q₁ q₂ y ≤ 121 * ϑ * r ∧
        |halfDiffFn q₁ q₂ q y - (segMu γ (segDirW k S₀ a) (segDirS k S₀ a) (f (toMetricOf y)) -
          segMu γ (segDirW k S₀ a) (segDirS k S₀ a) (f (toMetricOf q))) / S₀| ≤ ϑ * r / 5 :=
    fun a ↦ hpair _ _ _ (segDirS_nonneg hS₀0 a) (segDir_norm hS₀0 a) le_rfl (by linarith)
  have hdiag : ∀ a b : Fin (k + 1), ∃ p₁ p₂ : M, a < b → ℓ / 16 ≤ (edist q p₁).toReal ∧
      ℓ / 16 ≤ (edist q p₂).toReal ∧
      ∀ y ∈ closedEBall q (ENNReal.ofReal (40 * r)), excessFn p₁ p₂ y ≤ 121 * ϑ * r ∧
        |halfDiffFn p₁ p₂ q y - (segMu γ (segDirW k S₀ a + segDirW k S₀ b)
          (segDirS k S₀ a + segDirS k S₀ b) (f (toMetricOf y)) -
          segMu γ (segDirW k S₀ a + segDirW k S₀ b) (segDirS k S₀ a + segDirS k S₀ b)
            (f (toMetricOf q))) / (√2 * S₀)| ≤ ϑ * r / 5 := by
    intro a b
    by_cases hab : a < b
    · obtain ⟨p₁, p₂, h⟩ := hpair (segDirW k S₀ a + segDirW k S₀ b)
        (segDirS k S₀ a + segDirS k S₀ b) (√2 * S₀)
        (add_nonneg (segDirS_nonneg hS₀0 a) (segDirS_nonneg hS₀0 b)) (segDir_pair_norm hS₀0 hab)
        (by nlinarith) (by nlinarith)
      exact ⟨p₁, p₂, fun _ ↦ h⟩
    · exact ⟨q, q, fun h ↦ absurd h hab⟩
  choose q₁ q₂ hq using hdir
  choose p₁ p₂ hp using hdiag
  have hL : ℓ / (8 * r) * r / 2 = ℓ / 16 := by field_simp; ring
  refine ⟨q₁, q₂, p₁, p₂, ⟨fun a ↦ ?_, fun a b hab ↦ ?_, fun a y hy ↦ ?_,
    fun a b hab y hy ↦ ?_, fun a b hab y hy ↦ ?_⟩⟩
  · rw [hL]; exact ⟨(hq a).1, (hq a).2.1⟩
  · rw [hL]; exact ⟨(hp a b hab).1, (hp a b hab).2.1⟩
  · exact ((hq a).2.2 y hy).1
  · exact ((hp a b hab).2.2 y hy).1
  · have hy40 : y ∈ closedEBall q (ENNReal.ofReal (40 * r)) :=
      closedEBall_subset_closedEBall (ENNReal.ofReal_le_ofReal (by linarith)) hy
    have hA := ((hq a).2.2 y hy40).2
    have hB := ((hq b).2.2 y hy40).2
    have hC := ((hp a b hab).2.2 y hy40).2
    rw [segDirS_of_lt S₀ hab, zero_add, segMu_add_zero, segMu_add_zero] at hC
    rw [segDirS_of_lt S₀ hab] at hA
    set A₁ := segMu γ (segDirW k S₀ a) 0 (f (toMetricOf y))
    set A₂ := segMu γ (segDirW k S₀ a) 0 (f (toMetricOf q))
    set B₁ := segMu γ (segDirW k S₀ b) (segDirS k S₀ b) (f (toMetricOf y))
    set B₂ := segMu γ (segDirW k S₀ b) (segDirS k S₀ b) (f (toMetricOf q))
    have hS₀ : 0 < S₀ := by positivity
    have e : (A₁ + B₁ - (A₂ + B₂)) / (√2 * S₀) = ((A₁ - A₂) / S₀ + (B₁ - B₂) / S₀) / √2 := by
      field_simp; ring
    rw [e] at hC
    have := abs_polar_le hA hB hC
    have : 0 ≤ ϑ * r := by positivity
    linarith

end IntermediateCurvature
