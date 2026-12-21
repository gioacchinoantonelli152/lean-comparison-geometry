module

public import RicciGeometry.Comparison.SeparatedNet

/-!
# Separated nets at scale `r`: packing, covering and bounded overlap (proof of Theorem 5.16)

Scale-`r` versions of `Comparison/SeparatedNet.lean` (lecture notes, proof of Theorem 5.16,
pp. 29–30). Setting: `M` complete (not necessarily connected), `Ric ≥ (n − 1)k`, `k ≤ 0`, `n ≥ 1`,
`μ` the Riemannian volume, balls `B_ρ(x) = eball x ρ`. A finset `F` is `r`-separated if
`ofReal r ≤ edist s s'` for distinct `s, s' ∈ F`.

* `exists_finset_separated_eball_cover`: a separated finset of maximal cardinality covers
  (any pseudo-extended-metric space);
* `card_le_of_edist_separated` (packing): if `edist x y ≤ D` for all `x, y` and `0 < r ≤ 2D`,
  every `r`-separated finset has `card ≤ cosh(√(−k (2D)²))ⁿ⁻¹ (4D/r)ⁿ`;
* `card_le_of_overlap_scale` (overlap): `r`-separated centres `s` with `x ∈ B_{2r}(s)` number at most
  `9ⁿ cosh(√(−k (9r/2)²))ⁿ⁻¹`;
* `sum_setLIntegral_eball_le_of_overlap`: finite-sum overlap bound for integrals over the balls
  `B_{2r}(y)`;
* `exists_separated_cover_scale`: the combination (cover by `B_r(y)`, packing and overlap bounds).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Cover

variable {X : Type*} [PseudoEMetricSpace X]

/-- A finite `ρ`-separated set of maximal cardinality is a cover by open `ρ`-balls, provided
the cardinalities of `ρ`-separated finsets are bounded by `K` (`0 < ρ`). -/
theorem exists_finset_separated_eball_cover {ρ : ℝ≥0∞} (hρ : 0 < ρ) (K : ℝ)
    (hK : ∀ F : Finset X, (F : Set X).Pairwise (fun s s' ↦ ρ ≤ edist s s') →
      (F.card : ℝ) ≤ K) :
    ∃ S : Finset X, (S : Set X).Pairwise (fun s s' ↦ ρ ≤ edist s s') ∧
      (∀ x : X, ∃ y ∈ S, x ∈ eball y ρ) ∧ (S.card : ℝ) ≤ K := by
  classical
  let P : Finset X → Prop := fun F ↦ (F : Set X).Pairwise (fun s s' ↦ ρ ≤ edist s s')
  let N : Set ℕ := {k | ∃ F, P F ∧ F.card = k}
  have hN0 : N.Nonempty := ⟨0, ∅, by simp [P], rfl⟩
  have hNb : BddAbove N := by
    refine ⟨⌈K⌉₊, ?_⟩
    rintro k ⟨F, hF, rfl⟩
    exact_mod_cast (hK F hF).trans (Nat.le_ceil K)
  obtain ⟨F, hF, hcard⟩ := Nat.sSup_mem hN0 hNb
  have hmax : ∀ G, P G → G.card ≤ F.card := fun G hG ↦ hcard ▸ le_csSup hNb ⟨G, hG, rfl⟩
  refine ⟨F, hF, fun x ↦ ?_, hK F hF⟩
  by_contra hcon
  push Not at hcon
  have hfar : ∀ w ∈ F, ρ ≤ edist x w := fun w hw ↦ by
    have := hcon w hw
    rwa [mem_eball, not_lt] at this
  have hxF : x ∉ F := fun h ↦ by
    have := hfar x h
    rw [edist_self] at this
    exact absurd hρ (not_lt.2 (nonpos_iff_eq_zero.2 (le_antisymm this zero_le)))
  have hP : P (insert x F) := by
    show ((insert x F : Finset X) : Set X).Pairwise _
    rw [Finset.coe_insert]
    exact hF.insert fun w hw _ ↦ ⟨hfar w hw, by rw [edist_comm]; exact hfar w hw⟩
  have := hmax _ hP
  rw [Finset.card_insert_of_notMem hxF] at this
  omega

end Cover

section Packing

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] in
/-- The balls `B_{r/2}(s)`, `s ∈ F`, of an `r`-separated finset are pairwise disjoint. -/
theorem pairwiseDisjoint_eball_half {r : ℝ} {F : Finset M}
    (hF : (F : Set M).Pairwise fun s s' ↦ ENNReal.ofReal r ≤ edist s s') :
    (F : Set M).PairwiseDisjoint fun s ↦ eball s (ENNReal.ofReal (r / 2)) := by
  intro s hs s' hs' hne
  refine Set.disjoint_left.2 fun z hz hz' ↦ ?_
  have h1 := hF hs hs' hne
  have hr : 0 < r / 2 := ENNReal.ofReal_pos.1 (zero_le.trans_lt (mem_eball.1 hz))
  have : edist s s' < ENNReal.ofReal r := by
    calc edist s s' ≤ edist s z + edist z s' := edist_triangle _ _ _
      _ < ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) := by
        rw [edist_comm s z]
        exact ENNReal.add_lt_add (mem_eball.1 hz) (mem_eball.1 hz')
      _ = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
  exact absurd h1 (not_le.2 this)

/-- **Packing at scale `r`.** If all distances are `≤ D` and `0 < r ≤ 2D`, every `r`-separated
finset has at most `cosh(√(−k (2D)²))ⁿ⁻¹ (4D/r)ⁿ` points. -/
theorem card_le_of_edist_separated [CompleteSpace M] (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {D r : ℝ} (hdiam : ∀ x y : M, edist x y ≤ ENNReal.ofReal D) (hr : 0 < r) (hrD : r ≤ 2 * D)
    {F : Finset M} (hF : (F : Set M).Pairwise fun s s' ↦ ENNReal.ofReal r ≤ edist s s') :
    (F.card : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.cosh √(-k * (2 * D) ^ 2) ^ (n - 1) * (4 * D / r) ^ n) := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨y0, hy0⟩
  · simp
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hD : 0 < D := by linarith
  have huniv : ∀ s : M, eball s (ENNReal.ofReal (2 * D)) = univ := fun s ↦ by
    refine eq_univ_of_forall fun z ↦ ?_
    rw [mem_eball]
    calc edist z s ≤ ENNReal.ofReal D := hdiam z s
      _ < ENNReal.ofReal (2 * D) := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  set m := μ univ with hm
  have hm0 : m ≠ 0 := by
    rw [hm, ← huniv y0]; exact (measure_eball_pos hμ y0 (by linarith)).ne'
  have hmt : m ≠ ⊤ := by
    rw [hm, ← huniv y0]
    exact ((measure_mono eball_subset_closedEBall).trans_lt
      (isCompact_closedEBall_of_complete n y0 ENNReal.ofReal_ne_top).measure_lt_top).ne
  have hlow : ∀ s ∈ F, m ≤ ENNReal.ofReal (Real.cosh √(-k * (2 * D) ^ 2) ^ (n - 1) *
      (4 * D / r) ^ n) * μ (eball s (ENNReal.ofReal (r / 2))) := by
    intro s hs
    have h := measure_eball_le_mul_measure_eball_of_edist_le hn hk hRic hμ (x := s) (y := s)
      (s := 2 * D) (d := 0) (r := r / 2) (by linarith) le_rfl (by simp) (by linarith)
      (by linarith)
    rw [huniv s] at h
    have e : (2 * D + 0) / (r / 2) = 4 * D / r := by field_simp; ring
    rw [add_zero] at e
    simpa only [add_zero, e] using h
  have hdisj := pairwiseDisjoint_eball_half hF
  have hsum : ∑ s ∈ F, μ (eball s (ENNReal.ofReal (r / 2))) ≤ m := by
    rw [← measure_biUnion_finset hdisj fun s _ ↦ isOpen_eball.measurableSet]
    exact measure_mono (subset_univ _)
  set C := ENNReal.ofReal (Real.cosh √(-k * (2 * D) ^ 2) ^ (n - 1) * (4 * D / r) ^ n) with hC
  calc (F.card : ℝ≥0∞) = (F.card : ℝ≥0∞) * m / m := by
        rw [ENNReal.mul_div_cancel_right hm0 hmt]
    _ = (∑ s ∈ F, m) / m := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (∑ s ∈ F, C * μ (eball s (ENNReal.ofReal (r / 2)))) / m := by
        gcongr with s hs; exact hlow s hs
    _ = C * (∑ s ∈ F, μ (eball s (ENNReal.ofReal (r / 2)))) / m := by
        rw [← Finset.mul_sum]
    _ ≤ C * m / m := by gcongr
    _ = C := ENNReal.mul_div_cancel_right hm0 hmt

/-- **Bounded overlap at scale `r`.** If `F` is `r`-separated and `x ∈ B_{2r}(s)` for all
`s ∈ F`, then `#F ≤ 9ⁿ cosh(√(−k (9r/2)²))ⁿ⁻¹`. -/
theorem card_le_of_overlap_scale [CompleteSpace M] (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {r : ℝ} (hr : 0 < r) (x : M) {F : Finset M}
    (hF : (F : Set M).Pairwise fun s s' ↦ ENNReal.ofReal r ≤ edist s s')
    (hx : ∀ s ∈ F, x ∈ eball s (ENNReal.ofReal (2 * r))) :
    (F.card : ℝ≥0∞) ≤
      ENNReal.ofReal (9 ^ n * Real.cosh √(-k * (9 * r / 2) ^ 2) ^ (n - 1)) := by
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set m := μ (eball x (ENNReal.ofReal (5 * r / 2))) with hm
  have hm0 : m ≠ 0 := (measure_eball_pos hμ x (by positivity)).ne'
  have hmt : m ≠ ⊤ :=
    ((measure_mono eball_subset_closedEBall).trans_lt
      (isCompact_closedEBall_of_complete n x ENNReal.ofReal_ne_top).measure_lt_top).ne
  have hlow : ∀ s ∈ F, m ≤ ENNReal.ofReal (9 ^ n * Real.cosh √(-k * (9 * r / 2) ^ 2) ^
      (n - 1)) * μ (eball s (ENNReal.ofReal (r / 2))) := by
    intro s hs
    have h := measure_eball_le_mul_measure_eball_of_edist_le hn hk hRic hμ (x := x) (y := s)
      (s := 5 * r / 2) (d := 2 * r) (r := r / 2) (by positivity) (by positivity)
      (mem_eball.1 (hx s hs)).le (by positivity) (by linarith)
    have e1 : 5 * r / 2 + 2 * r = 9 * r / 2 := by ring
    have e2 : (9 * r / 2) / (r / 2) = 9 := by field_simp
    rw [e1, e2] at h
    rw [mul_comm (9 ^ n : ℝ)]
    exact h
  have hdisj := pairwiseDisjoint_eball_half hF
  have hsub : ∀ s ∈ F, eball s (ENNReal.ofReal (r / 2)) ⊆ eball x (ENNReal.ofReal (5 * r / 2)) := by
    intro s hs z hz
    have h2 : edist x s < ENNReal.ofReal (2 * r) := mem_eball.1 (hx s hs)
    rw [mem_eball] at hz ⊢
    calc edist z x ≤ edist z s + edist s x := edist_triangle _ _ _
      _ < ENNReal.ofReal (r / 2) + ENNReal.ofReal (2 * r) := by
        rw [edist_comm s x]; exact ENNReal.add_lt_add hz h2
      _ = ENNReal.ofReal (5 * r / 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have hsum : ∑ s ∈ F, μ (eball s (ENNReal.ofReal (r / 2))) ≤ m := by
    rw [← measure_biUnion_finset hdisj fun s _ ↦ isOpen_eball.measurableSet]
    exact measure_mono (iUnion₂_subset hsub)
  set C := ENNReal.ofReal (9 ^ n * Real.cosh √(-k * (9 * r / 2) ^ 2) ^ (n - 1)) with hC
  calc (F.card : ℝ≥0∞) = (F.card : ℝ≥0∞) * m / m := by
        rw [ENNReal.mul_div_cancel_right hm0 hmt]
    _ = (∑ s ∈ F, m) / m := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (∑ s ∈ F, C * μ (eball s (ENNReal.ofReal (r / 2)))) / m := by
        gcongr with s hs; exact hlow s hs
    _ = C * (∑ s ∈ F, μ (eball s (ENNReal.ofReal (r / 2)))) / m := by
        rw [← Finset.mul_sum]
    _ ≤ C * m / m := by gcongr
    _ = C := ENNReal.mul_div_cancel_right hm0 hmt

open scoped Classical in
/-- **Finite-sum overlap bound.** If every point lies in at most `K` of the balls `B_{2r}(y)`,
`y ∈ s`, then `∑_{y ∈ s} ∫_{B_{2r}(y)} g ≤ K ∫ g` for measurable `g : M → ℝ≥0∞`. -/
theorem sum_setLIntegral_eball_le_of_overlap {μ : Measure M} {r K : ℝ} (s : Finset M)
    {g : M → ℝ≥0∞} (hg : Measurable g)
    (hK : ∀ x : M, ((s.filter fun y ↦ x ∈ eball y (ENNReal.ofReal (2 * r))).card : ℝ) ≤ K) :
    ∑ y ∈ s, ∫⁻ x in eball y (ENNReal.ofReal (2 * r)), g x ∂μ ≤
      ENNReal.ofReal K * ∫⁻ x, g x ∂μ := by
  have h1 : ∀ y ∈ s, ∫⁻ x in eball y (ENNReal.ofReal (2 * r)), g x ∂μ =
      ∫⁻ x, (eball y (ENNReal.ofReal (2 * r))).indicator g x ∂μ := fun y _ ↦
    (lintegral_indicator isOpen_eball.measurableSet g).symm
  rw [Finset.sum_congr rfl h1, ← lintegral_finsetSum _ fun y _ ↦
    hg.indicator isOpen_eball.measurableSet, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x ↦ ?_
  have e : ∑ y ∈ s, (eball y (ENNReal.ofReal (2 * r))).indicator g x =
      ((s.filter fun y ↦ x ∈ eball y (ENNReal.ofReal (2 * r))).card : ℝ≥0∞) * g x := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    exact Finset.sum_congr rfl fun y _ ↦ by
      by_cases h : x ∈ eball y (ENNReal.ofReal (2 * r))
      · rw [Set.indicator_of_mem h]; simp only [h, ↓reduceIte]
      · rw [Set.indicator_of_notMem h]; simp only [h, ↓reduceIte]
  rw [e]
  gcongr
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (hK x)

open scoped Classical in
/-- **Covering by a separated net at scale `r`, with packing and overlap bounds.** If all
distances are `≤ D` and `0 < r ≤ 2D`, there is a finset `S` with `M = ⋃_{y ∈ S} B_r(y)`,
`#S ≤ cosh(√(−k (2D)²))ⁿ⁻¹ (4D/r)ⁿ`, and every point lies in at most
`9ⁿ cosh(√(−k (9r/2)²))ⁿ⁻¹` balls `B_{2r}(y)`, `y ∈ S`. -/
theorem exists_separated_cover_scale [CompleteSpace M] (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {D r : ℝ} (hdiam : ∀ x y : M, edist x y ≤ ENNReal.ofReal D) (hr : 0 < r) (hrD : r ≤ 2 * D) :
    ∃ S : Finset M,
      (S.card : ℝ) ≤ Real.cosh √(-k * (2 * D) ^ 2) ^ (n - 1) * (4 * D / r) ^ n ∧
      (∀ x : M, ∃ y ∈ S, x ∈ eball y (ENNReal.ofReal r)) ∧
      ∀ x : M, ((S.filter fun y ↦ x ∈ eball y (ENNReal.ofReal (2 * r))).card : ℝ) ≤
        9 ^ n * Real.cosh √(-k * (9 * r / 2) ^ 2) ^ (n - 1) := by
  have hD : 0 < D := by linarith
  have hK0 : 0 ≤ Real.cosh √(-k * (2 * D) ^ 2) ^ (n - 1) * (4 * D / r) ^ n := by positivity
  have hcard : ∀ F : Finset M, (F : Set M).Pairwise (fun s s' ↦ ENNReal.ofReal r ≤ edist s s') →
      (F.card : ℝ) ≤ Real.cosh √(-k * (2 * D) ^ 2) ^ (n - 1) * (4 * D / r) ^ n := fun F hF ↦ by
    have h := card_le_of_edist_separated hn hk hRic hμ hdiam hr hrD hF
    have := (ENNReal.le_ofReal_iff_toReal_le (by simp) hK0).1 h
    simpa using this
  obtain ⟨S, hS, hcov, hSc⟩ := exists_finset_separated_eball_cover
    (ρ := ENNReal.ofReal r) (ENNReal.ofReal_pos.2 hr) _ hcard
  refine ⟨S, hSc, hcov, fun x ↦ ?_⟩
  have hK1 : 0 ≤ 9 ^ n * Real.cosh √(-k * (9 * r / 2) ^ 2) ^ (n - 1) := by positivity
  have h := card_le_of_overlap_scale hn hk hRic hμ hr x
    (F := S.filter fun y ↦ x ∈ eball y (ENNReal.ofReal (2 * r)))
    (hS.mono (by intro a ha; exact (Finset.mem_filter.1 ha).1))
    (fun s hs ↦ (Finset.mem_filter.1 hs).2)
  have := (ENNReal.le_ofReal_iff_toReal_le (by simp) hK1).1 h
  simpa using this

end Packing

end RicciGeometry
