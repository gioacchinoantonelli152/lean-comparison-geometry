module

public import IntermediateCurvature.Splitting.Frame

/-!
# Split frames from a pointed approximation into `ℝᵏ × Z`, `Z` an arbitrary metric space

Support for Theorem 16.17 (lecture notes, p. 100).

The intermediate-curvature source builds the far points and the split frame of Proposition 2.2
(`IntermediateCurvature.exists_split_points`, `IntermediateCurvature.exists_isSplitFrame`) from a
`(k, ε)`-split ball (`IsSplitBall`), whose factor `Z` is a *proper length* space of the universe of
`M`. Their proofs only use the pointed approximation itself (the generic far-pair lemma
`exists_far_pair_of_isPointedApprox` works for every metric `Z`). This file restates them with the
pointed approximation as hypothesis, for an arbitrary metric space `Z` in an arbitrary universe
(the notes' `Z` in Theorem 16.17 is only a complete length space):

* `exists_split_points_of_isPointedApprox` (copy of the source proof, hypothesis weakened);
* `exists_isSplitFrame_of_isPointedApprox` (copy of the source proof);
* `IsSplitFrame.castLE`: a split frame restricts to the first `m ≤ k` directions.
-/

@[expose] public section

open Set Metric
open scoped RealInnerProductSpace

noncomputable section

universe u v

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {M : Type u} [EMetricSpace M] [ConnectedSpace M]

/-- **Far points from a pointed approximation** (the source's `exists_split_points`, with the
split ball replaced by its pointed approximation into `ℝᵏ × Z`, `Z` any metric space). -/
theorem exists_split_points_of_isPointedApprox {k : ℕ} {ε r : ℝ} {x : M} (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 10 ^ 8) (hr : 0 < r) {Z : Type v} [MetricSpace Z] {z : Z}
    {f : MetricOf M → WithLp 2 ((𝔼 k) × Z)}
    (hf : IsPointedApprox f (toMetricOf x) (WithLp.toLp 2 (0, z)) (ε⁻¹ * r) (ε * r)) :
    ∃ P : M → 𝔼 k, P x = 0 ∧ ∀ v : 𝔼 k, ‖v‖ = 1 → ∃ q₁ q₂ : M,
      (√ε)⁻¹ * r / 2 ≤ (edist x q₁).toReal ∧ (√ε)⁻¹ * r / 2 ≤ (edist x q₂).toReal ∧
      ∀ y ∈ closedEBall x (ENNReal.ofReal (40 * r)),
        |excessFn q₁ q₂ y| ≤ splitErr ε * r ∧
        |halfDiffFn q₁ q₂ x y - ⟪v, P y⟫| ≤ splitErr ε * r := by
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

/-- **A pointed approximation into `ℝᵏ × Z` carries a split frame** (the source's
`exists_isSplitFrame`, with the split ball replaced by its pointed approximation, `Z` any metric
space): `Ψ = 3 splitErr ε`, `L = ε^{-1/2}`. -/
theorem exists_isSplitFrame_of_isPointedApprox {k : ℕ} {ε r : ℝ} {x : M} (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 10 ^ 8) (hr : 0 < r) {Z : Type v} [MetricSpace Z] {z : Z}
    {f : MetricOf M → WithLp 2 ((𝔼 k) × Z)}
    (hf : IsPointedApprox f (toMetricOf x) (WithLp.toLp 2 (0, z)) (ε⁻¹ * r) (ε * r)) :
    ∃ (q₁ q₂ : Fin k → M) (p₁ p₂ : Fin k → Fin k → M),
      IsSplitFrame k (3 * splitErr ε) (√ε)⁻¹ r x q₁ q₂ p₁ p₂ := by
  obtain ⟨P, -, hP⟩ := exists_split_points_of_isPointedApprox hε hε1 hr hf
  have hP' : ∀ v : 𝔼 k, ∃ q₁ q₂ : M, ‖v‖ = 1 →
      ((√ε)⁻¹ * r / 2 ≤ (edist x q₁).toReal ∧ (√ε)⁻¹ * r / 2 ≤ (edist x q₂).toReal ∧
      ∀ y ∈ closedEBall x (ENNReal.ofReal (40 * r)),
        |excessFn q₁ q₂ y| ≤ splitErr ε * r ∧
        |halfDiffFn q₁ q₂ x y - ⟪v, P y⟫| ≤ splitErr ε * r) := fun v ↦ by
    by_cases hv : ‖v‖ = 1
    · obtain ⟨q₁, q₂, h⟩ := hP v hv
      exact ⟨q₁, q₂, fun _ ↦ h⟩
    · exact ⟨x, x, fun h ↦ absurd h hv⟩
  choose Q₁ Q₂ hQ using hP'
  set e : Fin k → 𝔼 k := fun a ↦ EuclideanSpace.single a 1 with he
  set d : Fin k → Fin k → 𝔼 k := fun a b ↦ (√2)⁻¹ • (e a + e b) with hd
  have he1 : ∀ a, ‖e a‖ = 1 := fun a ↦ by simp [he]
  have hd1 : ∀ a b, a < b → ‖d a b‖ = 1 := fun a b hab ↦ norm_diag_single hab.ne
  have hcoord : ∀ a y, ⟪e a, P y⟫ = P y a := fun a y ↦ by
    simp [he, EuclideanSpace.inner_single_left]
  have hdiag : ∀ a b y, ⟪d a b, P y⟫ = (P y a + P y b) / √2 := fun a b y ↦ by
    rw [hd, real_inner_smul_left, inner_add_left, hcoord, hcoord]
    ring
  refine ⟨fun a ↦ Q₁ (e a), fun a ↦ Q₂ (e a), fun a b ↦ Q₁ (d a b), fun a b ↦ Q₂ (d a b),
    ⟨fun a ↦ ?_, fun a b hab ↦ ?_, fun a y hy ↦ ?_, fun a b hab y hy ↦ ?_,
      fun a b hab y hy ↦ ?_⟩⟩
  · obtain ⟨h1, h2, -⟩ := hQ (e a) (he1 a)
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2, -⟩ := hQ (d a b) (hd1 a b hab)
    exact ⟨h1, h2⟩
  · have h := ((hQ (e a) (he1 a)).2.2 y hy).1
    have := le_abs_self (excessFn (Q₁ (e a)) (Q₂ (e a)) y)
    have := splitErr_nonneg ε
    nlinarith
  · have h := ((hQ (d a b) (hd1 a b hab)).2.2 y hy).1
    have := le_abs_self (excessFn (Q₁ (d a b)) (Q₂ (d a b)) y)
    have := splitErr_nonneg ε
    nlinarith
  · have hA := ((hQ (e a) (he1 a)).2.2 y hy).2
    have hB := ((hQ (e b) (he1 b)).2.2 y hy).2
    have hC := ((hQ (d a b) (hd1 a b hab)).2.2 y hy).2
    rw [hcoord] at hA hB
    rw [hdiag] at hC
    have := abs_polar_le hA hB hC
    linarith

omit [ConnectedSpace M] in
/-- A split frame restricts to the first `m ≤ k` directions. -/
theorem IsSplitFrame.castLE {k m : ℕ} (hmk : m ≤ k) {Ψ L r : ℝ} {x : M} {q₁ q₂ : Fin k → M}
    {p₁ p₂ : Fin k → Fin k → M} (hF : IsSplitFrame k Ψ L r x q₁ q₂ p₁ p₂) :
    IsSplitFrame m Ψ L r x (fun a ↦ q₁ (Fin.castLE hmk a)) (fun a ↦ q₂ (Fin.castLE hmk a))
      (fun a b ↦ p₁ (Fin.castLE hmk a) (Fin.castLE hmk b))
      (fun a b ↦ p₂ (Fin.castLE hmk a) (Fin.castLE hmk b)) :=
  ⟨fun _ ↦ hF.far_q _, fun _ _ hab ↦ hF.far_p _ _ ((Fin.castLE_lt_castLE_iff hmk).2 hab),
    fun _ ↦ hF.excess_q _, fun _ _ hab ↦ hF.excess_p _ _ ((Fin.castLE_lt_castLE_iff hmk).2 hab),
    fun _ _ hab ↦ hF.polar _ _ ((Fin.castLE_lt_castLE_iff hmk).2 hab)⟩

end RicciGeometry
