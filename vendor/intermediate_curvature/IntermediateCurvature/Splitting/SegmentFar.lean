module

public import IntermediateCurvature.Splitting.GHPoints

/-!
# Far points along `V ×` segment (part 1; metric only)

Setting of Lemma 4.1: `f : X → V × Z` (`ℓ²`, `V` a real inner product space) with
`GHClose f a (0, z₀) ℓ δ`, and `γ : ℝ → Z` isometric on `[-ℓ, ℓ]` with `γ 0 = z₀`. For a
"direction" `(w, S)` with `‖w‖² + S² = T²`, `0 ≤ S`, `0 < T ≤ ℓ`, the two far points
`ξ± = (±w, γ(±S))` satisfy `d((0,z₀), ξ±) = T`, `d(ξ₊, ξ₋) = 2T`; density gives `q₁ ≈ ξ₊`,
`q₂ ≈ ξ₋` (**`exists_far_pair_of_segment`**) with
* `d(a, qᵢ) ≥ T - 3δ` and excess `≤ 9δ` at `a`;
* on `B̄_ρ(a)`, `(d(q₂,·) - d(q₁,·))/2 = segMu γ w S (f ·) / T + O(Λ (e + 7δ + 4Λ²/T)/T + 2δ)`,
  `Λ = 3(ρ + 2δ)`, `e` the excess of `(q₁, q₂)` at the point.

Here `segMu γ w S (p, z) = ⟪w, p⟫ + S β + e_Z β / 2` with `β = (d(z,γ(-S)) - d(z,γ S))/2`,
`e_Z = d(z,γ S) + d(z,γ(-S)) - 2S`. The key identity is
`d((p,z), ξ±)² = T² ∓ 2 segMu + Q`, `Q = ‖p‖² + β² + S e_Z + e_Z²/4 ≥ 0`, and the elementary
expansion `abs_half_sub_sub_le`. `segMu` is additive in `w` when one summand has `S = 0`
(`segMu_add_zero`), which gives the exact polarization identity used by the frame.
-/

@[expose] public section

open Set Metric
open scoped RealInnerProductSpace

noncomputable section

namespace IntermediateCurvature

/-! ### The elementary expansion -/

/-- If `d₁² = T² - 2Tl + Q`, `d₂² = T² + 2Tl + Q` (`Q ≥ 0`), `2|l| ≤ T`, `|l| ≤ Λ` and
`d₁ + d₂ - 2T ≤ E` (`E ≥ 0`), then `|(d₂ - d₁)/2 - l| ≤ Λ (E + 4Λ²/T)/T`. -/
theorem abs_half_sub_sub_le {T l Q d₁ d₂ E Λ : ℝ} (hT : 0 < T) (hQ : 0 ≤ Q) (hd₁ : 0 ≤ d₁)
    (hd₂ : 0 ≤ d₂) (h₁ : d₁ ^ 2 = T ^ 2 - 2 * T * l + Q) (h₂ : d₂ ^ 2 = T ^ 2 + 2 * T * l + Q)
    (hlΛ : |l| ≤ Λ) (hΛ : 2 * Λ ≤ T) (hE : d₁ + d₂ - 2 * T ≤ E) (hE0 : 0 ≤ E) :
    |(d₂ - d₁) / 2 - l| ≤ Λ * (E + 4 * Λ ^ 2 / T) / T := by
  set s := d₁ + d₂ with hs
  have hl2 : l ^ 2 ≤ Λ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hlΛ 2
  have hΛ0 : 0 ≤ Λ := (abs_nonneg l).trans hlΛ
  have h4l : 4 * l ^ 2 ≤ T ^ 2 := by nlinarith
  have hss : s ^ 2 = d₁ ^ 2 + d₂ ^ 2 + 2 * (d₁ * d₂) := by rw [hs]; ring
  have hs0' : 0 ≤ s := by rw [hs]; positivity
  have hsT : T ≤ s := by nlinarith [mul_nonneg hd₁ hd₂]
  have hs0 : 0 < s := by linarith
  have hprod : T ^ 2 - 4 * l ^ 2 ≤ d₁ * d₂ := by
    by_contra h
    push Not at h
    have h0 : 0 ≤ d₁ * d₂ := mul_nonneg hd₁ hd₂
    have hsq : (d₁ * d₂) ^ 2 < (T ^ 2 - 4 * l ^ 2) ^ 2 := pow_lt_pow_left₀ h h0 two_ne_zero
    have e : (d₁ * d₂) ^ 2 = (T ^ 2 + Q) ^ 2 - 4 * T ^ 2 * l ^ 2 := by
      rw [mul_pow, h₁, h₂]; ring
    rw [e] at hsq
    nlinarith [mul_le_mul_of_nonneg_right h4l (sq_nonneg l), mul_nonneg hQ (sq_nonneg T),
      sq_nonneg Q]
  have hs2 : 4 * T ^ 2 - 8 * l ^ 2 ≤ s ^ 2 := by rw [hss, h₁, h₂]; nlinarith
  have hlow : 2 * T - s ≤ 4 * l ^ 2 / T := by
    rcases le_or_gt (2 * T) s with h | h
    · have : 0 ≤ 4 * l ^ 2 / T := by positivity
      linarith
    · rw [le_div_iff₀ hT]; nlinarith [mul_nonneg (sub_nonneg.2 h.le) hs0']
  have habs : |2 * T - s| ≤ E + 4 * Λ ^ 2 / T := by
    have : 4 * l ^ 2 / T ≤ 4 * Λ ^ 2 / T := by gcongr
    have : 0 ≤ 4 * l ^ 2 / T := by positivity
    rw [abs_le]; constructor <;> linarith
  have hdiff : (d₂ - d₁) * s = 4 * T * l := by
    have : (d₂ - d₁) * s = d₂ ^ 2 - d₁ ^ 2 := by rw [hs]; ring
    rw [this, h₁, h₂]; ring
  have hd : d₂ - d₁ = 4 * T * l / s := by rw [eq_div_iff hs0.ne']; exact hdiff
  have e : (d₂ - d₁) / 2 - l = l * (2 * T - s) / s := by
    rw [hd]; field_simp; ring
  rw [e, abs_div, abs_mul, abs_of_pos hs0]
  have hX : 0 ≤ E + 4 * Λ ^ 2 / T := by positivity
  calc |l| * |2 * T - s| / s ≤ Λ * (E + 4 * Λ ^ 2 / T) / s := by
        gcongr
    _ ≤ Λ * (E + 4 * Λ ^ 2 / T) / T := by
        gcongr

/-! ### The segment coordinates -/

section Seg

variable {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [PseudoMetricSpace Z]

/-- `β_S(z) = (d(z, γ(-S)) - d(z, γ S))/2`. -/
def segBeta (γ : ℝ → Z) (S : ℝ) (z : Z) : ℝ := (dist z (γ (-S)) - dist z (γ S)) / 2

/-- `e_S(z) = d(z, γ S) + d(z, γ(-S)) - 2S`. -/
def segExc (γ : ℝ → Z) (S : ℝ) (z : Z) : ℝ := dist z (γ S) + dist z (γ (-S)) - 2 * S

/-- The (unnormalised) coordinate of the direction `(w, S)`:
`⟪w, p⟫ + S β_S(z) + e_S(z) β_S(z) / 2` at `P = (p, z)`. -/
def segMu (γ : ℝ → Z) (w : V) (S : ℝ) (P : WithLp 2 (V × Z)) : ℝ :=
  ⟪w, P.fst⟫ + S * segBeta γ S P.snd + segExc γ S P.snd * segBeta γ S P.snd / 2

theorem segBeta_zero (γ : ℝ → Z) (z : Z) : segBeta γ 0 z = 0 := by
  simp [segBeta]

theorem segMu_zero (γ : ℝ → Z) (w : V) (P : WithLp 2 (V × Z)) : segMu γ w 0 P = ⟪w, P.fst⟫ := by
  simp [segMu, segBeta_zero]

/-- Additivity of `segMu` when the first direction has `S = 0`. -/
theorem segMu_add_zero (γ : ℝ → Z) (w w' : V) (S : ℝ) (P : WithLp 2 (V × Z)) :
    segMu γ (w + w') S P = segMu γ w 0 P + segMu γ w' S P := by
  rw [segMu_zero]; simp only [segMu, inner_add_left]; ring

end Seg

/-! ### Far pairs -/

section Far

variable {X V Z : Type*} [PseudoMetricSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [PseudoMetricSpace Z]

/-- **Far points along `V ×` segment**: see the module docstring. -/
theorem exists_far_pair_of_segment {f : X → WithLp 2 (V × Z)} {a : X} {z₀ : Z} {γ : ℝ → Z}
    {ℓ δ ρ T S : ℝ} {w : V} (hf : GHClose f a (WithLp.toLp 2 (0, z₀)) ℓ δ) (hγ0 : γ 0 = z₀)
    (hγ : ∀ s ∈ Icc (-ℓ) ℓ, ∀ t ∈ Icc (-ℓ) ℓ, dist (γ s) (γ t) = |s - t|) (hT : 0 < T)
    (hTℓ : T ≤ ℓ) (hS : 0 ≤ S) (hwS : ‖w‖ ^ 2 + S ^ 2 = T ^ 2) (hρℓ : ρ ≤ ℓ)
    (hΛ : 6 * (ρ + 2 * δ) ≤ T) :
    ∃ q₁ q₂ : X, T - 3 * δ ≤ dist a q₁ ∧ T - 3 * δ ≤ dist a q₂ ∧
      dist q₁ a + dist q₂ a - dist q₁ q₂ ≤ 9 * δ ∧
      ∀ y ∈ closedBall a ρ, |(dist q₂ y - dist q₁ y) / 2 - segMu γ w S (f y) / T| ≤
        3 * (ρ + 2 * δ) * (dist q₁ y + dist q₂ y - dist q₁ q₂ + 7 * δ +
          4 * (3 * (ρ + 2 * δ)) ^ 2 / T) / T + 2 * δ := by
  have hℓ : 0 ≤ ℓ := hT.le.trans hTℓ
  have hδ : 0 ≤ δ := hf.nonneg
  have hST : S ≤ T := by nlinarith [sq_nonneg ‖w‖]
  have hwT : ‖w‖ ≤ T := by nlinarith [norm_nonneg w]
  have hSℓ : S ∈ Icc (-ℓ) ℓ := ⟨by linarith, by linarith⟩
  have hSℓ' : -S ∈ Icc (-ℓ) ℓ := ⟨by linarith, by linarith⟩
  have h0ℓ : (0 : ℝ) ∈ Icc (-ℓ) ℓ := ⟨by linarith, hℓ⟩
  have hγS : dist z₀ (γ S) = S := by rw [← hγ0, hγ 0 h0ℓ S hSℓ]; simp [abs_of_nonneg hS]
  have hγS' : dist z₀ (γ (-S)) = S := by rw [← hγ0, hγ 0 h0ℓ (-S) hSℓ']; simp [abs_of_nonneg hS]
  have hγSS : dist (γ S) (γ (-S)) = 2 * S := by
    rw [hγ S hSℓ (-S) hSℓ', show S - -S = 2 * S by ring, abs_of_nonneg (by linarith)]
  set o : WithLp 2 (V × Z) := WithLp.toLp 2 (0, z₀) with ho
  set ξ₁ : WithLp 2 (V × Z) := WithLp.toLp 2 (w, γ S) with hξ₁
  set ξ₂ : WithLp 2 (V × Z) := WithLp.toLp 2 (-w, γ (-S)) with hξ₂
  have hT2 : √(T ^ 2) = T := Real.sqrt_sq hT.le
  have ho₁ : dist o ξ₁ = T := by
    rw [dist_withLp_two]; simp only [ho, hξ₁, WithLp.toLp_fst, WithLp.toLp_snd, dist_zero_left]
    rw [hγS, hwS, hT2]
  have ho₂ : dist o ξ₂ = T := by
    rw [dist_withLp_two]; simp only [ho, hξ₂, WithLp.toLp_fst, WithLp.toLp_snd, dist_zero_left,
      norm_neg]
    rw [hγS', hwS, hT2]
  have h₁₂ : dist ξ₁ ξ₂ = 2 * T := by
    rw [dist_withLp_two]; simp only [hξ₁, hξ₂, WithLp.toLp_fst, WithLp.toLp_snd]
    rw [hγSS, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ w, norm_smul, Real.norm_two,
      show (2 * ‖w‖) ^ 2 + (2 * S) ^ 2 = (2 * T) ^ 2 by linear_combination 4 * hwS,
      Real.sqrt_sq (by linarith)]
  obtain ⟨q₁, hq₁, hd₁⟩ := hf.dense ξ₁ (by rw [mem_closedBall, dist_comm, ho₁]; exact hTℓ)
  obtain ⟨q₂, hq₂, hd₂⟩ := hf.dense ξ₂ (by rw [mem_closedBall, dist_comm, ho₂]; exact hTℓ)
  have ha : a ∈ closedBall a ℓ := mem_closedBall_self hℓ
  have hfa := hf.dist_base
  -- distances to the base point
  have hbase : ∀ (q : X) (ξ : WithLp 2 (V × Z)), q ∈ closedBall a ℓ → dist (f q) ξ ≤ δ →
      dist o ξ = T → T - 3 * δ ≤ dist a q ∧ dist a q ≤ T + 3 * δ := by
    intro q ξ hq hqξ hoξ
    have h1 := hf.distortion a ha q hq
    have t1 := dist_triangle (f a) o ξ
    have t2 := dist_triangle (f a) ξ (f q)
    have t3 := dist_triangle o (f a) (f q)
    have t4 := dist_triangle o (f q) ξ
    rw [dist_comm ξ (f q)] at t2
    rw [dist_comm o (f a)] at t3
    rw [abs_le] at h1
    constructor <;> linarith
  obtain ⟨hb₁, hb₁'⟩ := hbase q₁ ξ₁ hq₁ hd₁ ho₁
  obtain ⟨hb₂, hb₂'⟩ := hbase q₂ ξ₂ hq₂ hd₂ ho₂
  have hq₁₂ : 2 * T - 3 * δ ≤ dist q₁ q₂ ∧ dist q₁ q₂ ≤ 2 * T + 3 * δ := by
    have h1 := hf.distortion q₁ hq₁ q₂ hq₂
    have t1 := dist_triangle4 ξ₁ (f q₁) (f q₂) ξ₂
    have t2 := dist_triangle4 (f q₁) ξ₁ ξ₂ (f q₂)
    rw [dist_comm ξ₁ (f q₁)] at t1
    rw [dist_comm ξ₂ (f q₂)] at t2
    rw [abs_le] at h1
    constructor <;> linarith
  refine ⟨q₁, q₂, hb₁, hb₂, ?_, fun y hy ↦ ?_⟩
  · rw [dist_comm q₁ a, dist_comm q₂ a]; linarith [hq₁₂.1]
  have hyℓ : y ∈ closedBall a ℓ := closedBall_subset_closedBall hρℓ hy
  set P := f y with hP
  -- transfer of distances
  have htr : ∀ (q : X) (ξ : WithLp 2 (V × Z)), q ∈ closedBall a ℓ → dist (f q) ξ ≤ δ →
      |dist q y - dist P ξ| ≤ 2 * δ := by
    intro q ξ hq hqξ
    have h1 := hf.distortion q hq y hyℓ
    have h2 := abs_dist_sub_le (f q) ξ P
    rw [dist_comm ξ P] at h2
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  have ht₁ := htr q₁ ξ₁ hq₁ hd₁
  have ht₂ := htr q₂ ξ₂ hq₂ hd₂
  -- the size of `P`
  set R := dist P o with hR
  have hRb : R ≤ ρ + 2 * δ := by
    have h1 := hf.distortion y hyℓ a ha
    have t := dist_triangle P (f a) o
    rw [mem_closedBall] at hy
    rw [abs_le] at h1
    linarith
  set p := P.fst with hp
  set z := P.snd with hz
  have hpR : ‖p‖ ≤ R := by
    have h := dist_fst_le_withLp_two P o
    have e : dist P.fst o.fst = ‖p‖ := dist_zero_right p
    linarith
  have hzR : dist z z₀ ≤ R := by
    have h := dist_snd_le_withLp_two P o
    have e : dist P.snd o.snd = dist z z₀ := rfl
    linarith
  set D₁ := dist z (γ S) with hD₁
  set D₂ := dist z (γ (-S)) with hD₂
  have hD₁a : |D₁ - S| ≤ dist z z₀ := by
    have := abs_dist_sub_le z z₀ (γ S); rwa [hγS] at this
  have hD₂a : |D₂ - S| ≤ dist z z₀ := by
    have := abs_dist_sub_le z z₀ (γ (-S)); rwa [hγS'] at this
  have hD₁₂ : 2 * S ≤ D₁ + D₂ := by
    have := dist_triangle (γ S) z (γ (-S))
    rw [hγSS, dist_comm (γ S) z] at this
    linarith
  set β := segBeta γ S z with hβ
  set e := segExc γ S z with he
  have hβD : β = (D₂ - D₁) / 2 := rfl
  have heD : e = D₁ + D₂ - 2 * S := rfl
  have hβb : |β| ≤ R := by
    rw [hβD, abs_le]
    rw [abs_le] at hD₁a hD₂a
    constructor <;> linarith
  have he0 : 0 ≤ e := by rw [heD]; linarith
  have heb : e ≤ 2 * R := by
    rw [heD]
    rw [abs_le] at hD₁a hD₂a
    linarith
  -- the squared distances
  set d₁ := dist P ξ₁ with hd₁'
  set d₂ := dist P ξ₂ with hd₂'
  have hsq₁ : d₁ ^ 2 = ‖p‖ ^ 2 - 2 * ⟪w, p⟫ + ‖w‖ ^ 2 + D₁ ^ 2 := by
    rw [hd₁', dist_withLp_two, Real.sq_sqrt (by positivity)]
    simp only [hξ₁, WithLp.toLp_fst, WithLp.toLp_snd, ← hp, ← hz]
    rw [dist_eq_norm, norm_sub_sq_real, real_inner_comm]
  have hsq₂ : d₂ ^ 2 = ‖p‖ ^ 2 + 2 * ⟪w, p⟫ + ‖w‖ ^ 2 + D₂ ^ 2 := by
    rw [hd₂', dist_withLp_two, Real.sq_sqrt (by positivity)]
    simp only [hξ₂, WithLp.toLp_fst, WithLp.toLp_snd, ← hp, ← hz]
    rw [dist_eq_norm, sub_neg_eq_add, norm_add_sq_real, real_inner_comm]
  set l := segMu γ w S P / T with hl
  have hTl : T * l = ⟪w, p⟫ + S * β + e * β / 2 := by
    rw [hl, mul_div_cancel₀ _ hT.ne']; rfl
  set Q := ‖p‖ ^ 2 + β ^ 2 + S * e + e ^ 2 / 4 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have i₁ : d₁ ^ 2 = T ^ 2 - 2 * T * l + Q := by
    rw [hsq₁, hQ, hβD, heD]
    rw [hβD, heD] at hTl
    linear_combination hwS + 2 * hTl
  have i₂ : d₂ ^ 2 = T ^ 2 + 2 * T * l + Q := by
    rw [hsq₂, hQ, hβD, heD]
    rw [hβD, heD] at hTl
    linear_combination hwS - 2 * hTl
  -- the size of `l`
  have hR0 : 0 ≤ R := dist_nonneg
  have hRT : R ≤ T := by linarith
  have hlb : |l| ≤ 3 * (ρ + 2 * δ) := by
    have hi : |⟪w, p⟫| ≤ T * R :=
      (abs_real_inner_le_norm w p).trans (mul_le_mul hwT hpR (norm_nonneg _) hT.le)
    have hTl' : T * |l| ≤ T * (3 * R) := by
      rw [show T * |l| = |T * l| by rw [abs_mul, abs_of_pos hT], hTl]
      have h1 : |S * β| ≤ T * R := by
        rw [abs_mul, abs_of_nonneg hS]; exact mul_le_mul hST hβb (abs_nonneg _) hT.le
      have h2 : |e * β / 2| ≤ R * R := by
        rw [abs_div, abs_mul, abs_of_nonneg he0, abs_two]
        have := mul_le_mul heb hβb (abs_nonneg _) (by linarith)
        linarith
      have h3 : R * R ≤ T * R := mul_le_mul_of_nonneg_right hRT hR0
      calc |⟪w, p⟫ + S * β + e * β / 2| ≤ |⟪w, p⟫| + |S * β| + |e * β / 2| :=
            abs_add_three _ _ _
        _ ≤ T * (3 * R) := by linarith
    have := le_of_mul_le_mul_left hTl' hT
    linarith
  -- the excess bound and conclusion
  have hex0 : 0 ≤ dist q₁ y + dist q₂ y - dist q₁ q₂ := by
    have := dist_triangle q₁ y q₂
    rw [dist_comm y q₂] at this
    linarith
  have hE : d₁ + d₂ - 2 * T ≤ dist q₁ y + dist q₂ y - dist q₁ q₂ + 7 * δ := by
    rw [abs_le] at ht₁ ht₂
    linarith [hq₁₂.2]
  have key := abs_half_sub_sub_le hT hQ0 dist_nonneg dist_nonneg i₁ i₂ hlb (by linarith) hE
    (by linarith)
  have hmain : |(dist q₂ y - dist q₁ y) / 2 - (d₂ - d₁) / 2| ≤ 2 * δ := by
    rw [abs_le] at ht₁ ht₂ ⊢
    constructor <;> linarith
  calc |(dist q₂ y - dist q₁ y) / 2 - l|
      ≤ |(dist q₂ y - dist q₁ y) / 2 - (d₂ - d₁) / 2| + |(d₂ - d₁) / 2 - l| :=
        abs_sub_le _ _ _
    _ ≤ _ := by linarith

end Far

end IntermediateCurvature
