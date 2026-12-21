module

public import IntermediateCurvature.Paper.Split

/-!
# Far points from a split ball (metric only)

From a `(k, ε)`-split ball `B_r(x)` (Definition 2.1,
`IsSplitBall k ε r x`: a pointed `εr`-approximation `f : B̄_{ε⁻¹r}(x) → B̄_{ε⁻¹r}((0,z)) ⊂ ℝᵏ × Z`,
`ℓ²` product) put `P := pr_{ℝᵏ} ∘ f` (so `P x = 0`) and `L := ε^{-1/2}`. For every unit
`v ∈ ℝᵏ` the density clause gives points `q₁, q₂` with `f q₁ ≈ (Lr v, z)`, `f q₂ ≈ (-Lr v, z)`;
on `B̄_{40r}(x)`:
* the **excess** `e = d(q₁,·) + d(q₂,·) - d(q₁,q₂)` satisfies `|e| ≤ splitErr ε · r`;
* the **half difference** `b = (d(q₂,·) - d(q₁,·))/2 - ((d(q₂,·) - d(q₁,·))/2)(x)` satisfies
  `|b - ⟪v, P⟫| ≤ splitErr ε · r`;
* `d(x, q_i) ≥ L r / 2`;

where `splitErr ε = 10⁴ √ε`, for `0 < ε ≤ 10⁻⁸`. The map `P` does not depend on `v`.

Main results:
* `abs_sqrt_norm_smul_sub_sq_add_sq_sub_le` — `√(‖Lamv - p‖² + s²) = Lam - ⟪v,p⟫ + O(R²/Lam)`;
* `exists_far_pair_of_isPointedApprox` — the generic statement for a pointed approximation into
  an `ℓ²` product `V × Z`, with explicit errors `(ρ + δ)²/Lam + 2δ`;
* **`exists_split_points`** — the form used by the Prop 2.2 assembly.

Distances on `M` are written `(edist a b).toReal`; this is definitionally `distFn a b` of
`Analysis/LipCalculus.lean` (not imported here, to keep this file metric only).
-/

@[expose] public section

open Set Metric
open scoped RealInnerProductSpace

noncomputable section

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### Definitions -/

section Defs

variable {M : Type*} [EMetricSpace M]

/-- The **excess function** `e(y) = d(q₁, y) + d(q₂, y) - d(q₁, q₂)` of the pair `(q₁, q₂)`. -/
def excessFn (q₁ q₂ : M) (y : M) : ℝ :=
  (edist q₁ y).toReal + (edist q₂ y).toReal - (edist q₁ q₂).toReal

/-- The **half difference** `b(y) = (d(q₂,y) - d(q₁,y))/2 - (d(q₂,x) - d(q₁,x))/2`, normalised by
`b(x) = 0`. -/
def halfDiffFn (q₁ q₂ x : M) (y : M) : ℝ :=
  ((edist q₂ y).toReal - (edist q₁ y).toReal) / 2 -
    ((edist q₂ x).toReal - (edist q₁ x).toReal) / 2

/-- The error `Ψ₀ = 10⁴ √ε` of Step 0 of the Prop 2.2 proof. -/
def splitErr (ε : ℝ) : ℝ := 10 ^ 4 * √ε

theorem splitErr_nonneg (ε : ℝ) : 0 ≤ splitErr ε := by
  unfold splitErr; positivity

theorem excessFn_nonneg [ConnectedSpace M] (q₁ q₂ y : M) : 0 ≤ excessFn q₁ q₂ y := by
  have h := dist_triangle (toMetricOf q₁) (toMetricOf y) (toMetricOf q₂)
  rw [dist_comm (toMetricOf y)] at h
  unfold excessFn
  simp only [dist_toMetricOf] at h
  linarith

end Defs

/-! ### Elementary estimate -/

section Euclid

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- For a unit vector `v`, `Lam > 0` and `√(‖p‖² + s²) ≤ R ≤ Lam/2`:
`|√(‖Lam v - p‖² + s²) - (Lam - ⟪v, p⟫)| ≤ R²/Lam`. -/
theorem abs_sqrt_norm_smul_sub_sq_add_sq_sub_le {v p : V} (hv : ‖v‖ = 1) {Lam R s : ℝ}
    (hLam : 0 < Lam) (hR : √(‖p‖ ^ 2 + s ^ 2) ≤ R) (hRLam : 2 * R ≤ Lam) :
    |√(‖Lam • v - p‖ ^ 2 + s ^ 2) - (Lam - ⟪v, p⟫)| ≤ R ^ 2 / Lam := by
  have hR0 : 0 ≤ R := (Real.sqrt_nonneg _).trans hR
  have hpsR : ‖p‖ ^ 2 + s ^ 2 ≤ R ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hR 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have hin : |⟪v, p⟫| ≤ ‖p‖ := by
    have := abs_real_inner_le_norm v p
    rwa [hv, one_mul] at this
  have hin2 : ⟪v, p⟫ ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hin 2
  have hpR : ‖p‖ ≤ R := by nlinarith [norm_nonneg p, sq_nonneg s]
  set α := Lam - ⟪v, p⟫ with hα
  have hαLam : Lam / 2 ≤ α := by
    have := (le_abs_self ⟪v, p⟫).trans hin
    linarith
  have hα0 : 0 < α := by linarith
  have hnorm : ‖Lam • v - p‖ ^ 2 = α ^ 2 + (‖p‖ ^ 2 - ⟪v, p⟫ ^ 2) := by
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, Real.norm_eq_abs, abs_of_pos hLam, hv, hα]
    ring
  set D := ‖p‖ ^ 2 - ⟪v, p⟫ ^ 2 + s ^ 2 with hD
  have hD0 : 0 ≤ D := by nlinarith [sq_nonneg s]
  have hDR : D ≤ R ^ 2 := by nlinarith [sq_nonneg ⟪v, p⟫]
  have heq : ‖Lam • v - p‖ ^ 2 + s ^ 2 = α ^ 2 + D := by rw [hnorm, hD]; ring
  rw [heq]
  have hlo : α ≤ √(α ^ 2 + D) := by
    calc α = √(α ^ 2) := (Real.sqrt_sq hα0.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
  have h2 : 2 * α * (D / (2 * α)) = D := by field_simp
  have hhi : √(α ^ 2 + D) ≤ α + D / (2 * α) := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (α + D / (2 * α)) ^ 2 = α ^ 2 + 2 * α * (D / (2 * α)) + (D / (2 * α)) ^ 2 := by ring
    rw [this, h2]
    nlinarith [sq_nonneg (D / (2 * α))]
  have hDα : D / (2 * α) ≤ R ^ 2 / Lam := by
    rw [div_le_div_iff₀ (by positivity) hLam]
    nlinarith [mul_le_mul_of_nonneg_right hDR hLam.le, mul_le_mul_of_nonneg_left hαLam (sq_nonneg R)]
  rw [abs_le]
  constructor <;> linarith

end Euclid

/-! ### Far points of a pointed approximation into `V × Z` -/

section Generic

variable {X V Z : Type*} [PseudoMetricSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [PseudoMetricSpace Z]

/-- Distance to a point `q` whose image is `δ`-close to the far point `(Lam w, z)`. -/
theorem abs_dist_sub_le_of_isPointedApprox {f : X → WithLp 2 (V × Z)} {a : X} {z : Z}
    {T δ Lam ρ : ℝ} (hf : IsPointedApprox f a (WithLp.toLp 2 (0, z)) T δ) (hLam : 0 < Lam)
    (hρT : ρ ≤ T) (hRLam : 2 * (ρ + δ) ≤ Lam) {w : V} (hw : ‖w‖ = 1) {q : X}
    (hq : q ∈ closedBall a T) (hqc : dist (f q) (WithLp.toLp 2 (Lam • w, z)) ≤ δ) {y : X}
    (hy : y ∈ closedBall a ρ) :
    |dist q y - (Lam - ⟪w, (f y).fst⟫)| ≤ (ρ + δ) ^ 2 / Lam + 2 * δ := by
  have hyT : y ∈ closedBall a T := closedBall_subset_closedBall hρT hy
  have h1 := hf.distortion q hq y hyT
  have h2 := abs_dist_sub_le (f q) (WithLp.toLp 2 (Lam • w, z)) (f y)
  have h3 : dist (WithLp.toLp 2 (Lam • w, z)) (f y) =
      √(‖Lam • w - (f y).fst‖ ^ 2 + dist z (f y).snd ^ 2) := by
    rw [dist_withLp_two, WithLp.toLp_fst, WithLp.toLp_snd, dist_eq_norm]
  have h4 : √(‖(f y).fst‖ ^ 2 + dist z (f y).snd ^ 2) ≤ ρ + δ := by
    have ha : a ∈ closedBall a T := mem_closedBall_self ((dist_nonneg.trans hy).trans hρT)
    have h5 := hf.distortion.dist_map_le ha hyT
    rw [hf.map_base, dist_withLp_two, WithLp.toLp_fst, WithLp.toLp_snd, dist_zero_left] at h5
    rw [mem_closedBall, dist_comm] at hy
    linarith
  have hA := abs_sqrt_norm_smul_sub_sq_add_sq_sub_le hw hLam h4 hRLam
  rw [← h3] at hA
  rw [abs_le] at h1 h2 hA ⊢
  constructor <;> linarith

/-- **Far points of a pointed approximation.** If `f` is a pointed `δ`-approximation
`B̄_T(a) → B̄_T((0,z))` into `V × Z` (`ℓ²`), `v` is a unit vector, `0 < Lam ≤ T`, `0 ≤ ρ ≤ T`,
`2(ρ + δ) ≤ Lam`, `4δ ≤ Lam`, then there are `q₁, q₂` with `d(a, qᵢ) ≥ Lam/2`,
`|d(q₁,q₂) - 2Lam| ≤ 3δ` and, on `B̄_ρ(a)`, `d(q₁, ·) ≈ Lam - ⟪v, P⟫`, `d(q₂, ·) ≈ Lam + ⟪v, P⟫`
(`P = (f ·).fst`) up to `(ρ + δ)²/Lam + 2δ`. -/
theorem exists_far_pair_of_isPointedApprox {f : X → WithLp 2 (V × Z)} {a : X} {z : Z}
    {T δ Lam ρ : ℝ} (hf : IsPointedApprox f a (WithLp.toLp 2 (0, z)) T δ) (hLam : 0 < Lam)
    (hLamT : Lam ≤ T) (hρT : ρ ≤ T) (hRLam : 2 * (ρ + δ) ≤ Lam) (hδLam : 4 * δ ≤ Lam) {v : V}
    (hv : ‖v‖ = 1) :
    ∃ q₁ q₂ : X, Lam / 2 ≤ dist a q₁ ∧ Lam / 2 ≤ dist a q₂ ∧ |dist q₁ q₂ - 2 * Lam| ≤ 3 * δ ∧
      ∀ y ∈ closedBall a ρ,
        |dist q₁ y - (Lam - ⟪v, (f y).fst⟫)| ≤ (ρ + δ) ^ 2 / Lam + 2 * δ ∧
        |dist q₂ y - (Lam + ⟪v, (f y).fst⟫)| ≤ (ρ + δ) ^ 2 / Lam + 2 * δ := by
  have hT : 0 ≤ T := hLam.le.trans hLamT
  have hδ : 0 ≤ δ := hf.nonneg hT
  have hv' : ‖-v‖ = 1 := by rw [norm_neg, hv]
  -- the two target points and their distance to the base point
  have hc : ∀ w : V, ‖w‖ = 1 →
      dist (WithLp.toLp 2 ((0 : V), z)) (WithLp.toLp 2 (Lam • w, z)) = Lam := by
    intro w hw
    rw [dist_toLp_same_snd, dist_zero_left, norm_smul, Real.norm_eq_abs, abs_of_pos hLam, hw,
      mul_one]
  have hmem : ∀ w : V, ‖w‖ = 1 →
      WithLp.toLp 2 (Lam • w, z) ∈ closedBall (WithLp.toLp 2 ((0 : V), z)) T := by
    intro w hw
    rw [mem_closedBall, dist_comm, hc w hw]; exact hLamT
  obtain ⟨q₁, hq₁, hd₁⟩ := hf.dense _ (hmem v hv)
  obtain ⟨q₂, hq₂, hd₂⟩ := hf.dense _ (hmem (-v) hv')
  have ha : a ∈ closedBall a T := mem_closedBall_self hT
  have hfar : ∀ w : V, ‖w‖ = 1 → ∀ q ∈ closedBall a T,
      dist (f q) (WithLp.toLp 2 (Lam • w, z)) ≤ δ → Lam / 2 ≤ dist a q := by
    intro w hw q hq hqc
    have h1 := hf.distortion.dist_map_le ha hq
    have h2 := dist_triangle (f a) (f q) (WithLp.toLp 2 (Lam • w, z))
    rw [hf.map_base, hc w hw] at h2
    rw [hf.map_base] at h1
    linarith
  refine ⟨q₁, q₂, hfar v hv q₁ hq₁ hd₁, hfar (-v) hv' q₂ hq₂ hd₂, ?_, fun y hy ↦ ⟨?_, ?_⟩⟩
  · have hcc : dist (WithLp.toLp 2 (Lam • v, z)) (WithLp.toLp 2 (Lam • -v, z)) = 2 * Lam := by
      rw [dist_toLp_same_snd, dist_eq_norm, smul_neg, sub_neg_eq_add, ← two_smul ℝ (Lam • v),
        smul_smul, norm_smul, hv, Real.norm_eq_abs, abs_of_pos (by positivity), mul_one]
    have h1 := hf.distortion q₁ hq₁ q₂ hq₂
    have h2 := dist_triangle4 (WithLp.toLp 2 (Lam • v, z)) (f q₁) (f q₂) (WithLp.toLp 2 (Lam • -v, z))
    have h3 := dist_triangle4 (f q₁) (WithLp.toLp 2 (Lam • v, z)) (WithLp.toLp 2 (Lam • -v, z)) (f q₂)
    rw [hcc] at h2 h3
    have e1 := dist_comm (f q₁) (WithLp.toLp 2 (Lam • v, z))
    have e2 := dist_comm (WithLp.toLp 2 (Lam • -v, z)) (f q₂)
    rw [abs_le] at h1 ⊢
    constructor <;> linarith
  · exact abs_dist_sub_le_of_isPointedApprox hf hLam hρT hRLam hv hq₁ hd₁ hy
  · have h := abs_dist_sub_le_of_isPointedApprox hf hLam hρT hRLam hv' hq₂ hd₂ hy
    rwa [inner_neg_left, sub_neg_eq_add] at h

end Generic

/-! ### Split balls -/

section Split

variable {M : Type u} [EMetricSpace M] [ConnectedSpace M]

/-- Arithmetic of Step 0: with `e = √ε ≤ 10⁻⁴`, the generic error `(40r + εr)²/(e⁻¹r) + 2εr`
plus `3εr` is at most `10⁴ e r`. -/
theorem split_err_arith {e r : ℝ} (he : 0 < e) (he4 : e ≤ 1 / 10 ^ 4) (hr : 0 < r) :
    2 * ((40 * r + e ^ 2 * r) ^ 2 / (e⁻¹ * r) + 2 * (e ^ 2 * r)) + 3 * (e ^ 2 * r) ≤
      10 ^ 4 * e * r := by
  have hE : (40 * r + e ^ 2 * r) ^ 2 / (e⁻¹ * r) = (40 + e ^ 2) ^ 2 * e * r := by
    field_simp
  rw [hE]
  have he1 : e ^ 2 ≤ 1 := by nlinarith
  have hq : (40 + e ^ 2) ^ 2 ≤ 41 ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have key : 2 * ((40 + e ^ 2) ^ 2 * e + 2 * e ^ 2) + 3 * e ^ 2 ≤ 10 ^ 4 * e := by
    nlinarith [mul_le_mul_of_nonneg_right hq he.le]
  nlinarith [mul_le_mul_of_nonneg_right key hr.le]

/-- **Far points from a split ball** (Step 0 of Prop 2.2). If `B_r(x)` is `(k, ε)`-split with
`0 < ε ≤ 10⁻⁸`, there is `P : M → ℝᵏ` with `P x = 0` such that for every unit `v ∈ ℝᵏ` there are
`q₁, q₂ ∈ M` with `d(x, qᵢ) ≥ ε^{-1/2} r / 2` and, on `B̄_{40r}(x)`,
`|excessFn q₁ q₂| ≤ 10⁴ √ε r` and `|halfDiffFn q₁ q₂ x - ⟪v, P⟫| ≤ 10⁴ √ε r`. -/
theorem exists_split_points {k : ℕ} {ε r : ℝ} {x : M} (hε : 0 < ε) (hε1 : ε ≤ 1 / 10 ^ 8)
    (hr : 0 < r) (hsplit : IsSplitBall k ε r x) :
    ∃ P : M → 𝔼 k, P x = 0 ∧ ∀ v : 𝔼 k, ‖v‖ = 1 → ∃ q₁ q₂ : M,
      (√ε)⁻¹ * r / 2 ≤ (edist x q₁).toReal ∧ (√ε)⁻¹ * r / 2 ≤ (edist x q₂).toReal ∧
      ∀ y ∈ closedEBall x (ENNReal.ofReal (40 * r)),
        |excessFn q₁ q₂ y| ≤ splitErr ε * r ∧
        |halfDiffFn q₁ q₂ x y - ⟪v, P y⟫| ≤ splitErr ε * r := by
  obtain ⟨Z, _, _, _, z, f, hf⟩ := hsplit
  set e := √ε with he_def
  have he : 0 < e := Real.sqrt_pos.2 hε
  have hεe : ε = e ^ 2 := (Real.sq_sqrt hε.le).symm
  have he4 : e ≤ 1 / 10 ^ 4 := by
    by_contra h
    push Not at h
    have : (1 / 10 ^ 4 : ℝ) ^ 2 < e ^ 2 := pow_lt_pow_left₀ h (by positivity) two_ne_zero
    rw [← hεe] at this
    norm_num at this hε1
    linarith
  set i := e⁻¹ with hi_def
  have hi : 10 ^ 4 ≤ i := by
    rw [hi_def, le_inv_comm₀ (by positivity) he]
    simpa using he4
  have hT : ε⁻¹ = i ^ 2 := by rw [hεe, hi_def, inv_pow]
  have hδ : ε * r = e ^ 2 * r := by rw [hεe]
  -- the generic statement
  have hLam : 0 < i * r := by positivity
  have hLamT : i * r ≤ ε⁻¹ * r := by rw [hT]; nlinarith
  have hρT : 40 * r ≤ ε⁻¹ * r := by rw [hT]; nlinarith
  have he1 : e ^ 2 ≤ 1 := by nlinarith
  have hRLam : 2 * (40 * r + ε * r) ≤ i * r := by
    rw [hδ]
    have : 2 * (40 + e ^ 2) ≤ i := by linarith
    nlinarith [mul_le_mul_of_nonneg_right this hr.le]
  have hδLam : 4 * (ε * r) ≤ i * r := by
    rw [hδ]
    have : 4 * e ^ 2 ≤ i := by linarith
    nlinarith [mul_le_mul_of_nonneg_right this hr.le]
  have harith := split_err_arith he he4 hr
  rw [← hδ] at harith
  refine ⟨fun y ↦ (f (toMetricOf y)).fst, ?_, fun v hv ↦ ?_⟩
  · simp only
    rw [hf.map_base, WithLp.toLp_fst]
  obtain ⟨q₁, q₂, hq₁, hq₂, hq₁₂, hy⟩ :=
    exists_far_pair_of_isPointedApprox hf hLam hLamT hρT hRLam hδLam hv
  refine ⟨ofMetricOf q₁, ofMetricOf q₂, hq₁, hq₂, fun y hy40 ↦ ?_⟩
  set E := (40 * r + ε * r) ^ 2 / (i * r) + 2 * (ε * r) with hE
  have hE' : 2 * E + 3 * (ε * r) ≤ splitErr ε * r := by
    rw [hE, splitErr, ← he_def]; exact harith
  have hyb : toMetricOf y ∈ closedBall (toMetricOf x) (40 * r) :=
    (mem_closedEBall_iff_toMetricOf (by positivity)).1 hy40
  have hxb : toMetricOf x ∈ closedBall (toMetricOf x) (40 * r) :=
    mem_closedBall_self (by positivity)
  obtain ⟨h1y, h2y⟩ := hy _ hyb
  obtain ⟨h1x, h2x⟩ := hy _ hxb
  have hPx : (f (toMetricOf x)).fst = 0 := by rw [hf.map_base, WithLp.toLp_fst]
  rw [hPx, inner_zero_right, sub_zero] at h1x
  rw [hPx, inner_zero_right, add_zero] at h2x
  have htri := dist_triangle q₁ (toMetricOf y) q₂
  rw [dist_comm (toMetricOf y)] at htri
  have hE0 : 0 ≤ 3 * (ε * r) := by positivity
  constructor
  · unfold excessFn
    change |dist q₁ (toMetricOf y) + dist q₂ (toMetricOf y) - dist q₁ q₂| ≤ _
    rw [abs_le] at h1y h2y hq₁₂ ⊢
    constructor <;> linarith
  · unfold halfDiffFn
    change |(dist q₂ (toMetricOf y) - dist q₁ (toMetricOf y)) / 2 -
      (dist q₂ (toMetricOf x) - dist q₁ (toMetricOf x)) / 2 - ⟪v, (f (toMetricOf y)).fst⟫| ≤ _
    rw [abs_le] at h1y h2y h1x h2x ⊢
    constructor <;> linarith

end Split

end IntermediateCurvature
