module

public import RicciGeometry.Comparison.LimitVolumeBoundsUpper

/-!
# Packing bounds for the limit space

* `card_le_of_separated` — in a metric measure space where balls `B_s(a)`, `a ∈ B̄_R(base)`, have
  measure `≥ c sⁿ` and `B_{R+1}(base)` has measure `≤ U`, a `2s`-separated finite subset of
  `B̄_R(base)` has at most `U/(c sⁿ)` points (`s ≤ 1`);
* `card_le_of_separated_limit` — transfer to the limit space `X` through the realization:
  an `ε`-separated finite subset of `B̄_R(x)` has at most `K ε⁻ⁿ` points (`0 < ε ≤ 4`).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u v w

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Abstract

variable {A : Type u} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]

/-- **Packing in a space with the ball bounds.** -/
theorem card_le_of_separated (m : Measure A) (base : A) {n : ℕ} {R c U s : ℝ}
    (hU : 0 ≤ U) (hup : m (ball base (R + 1)) ≤ ENNReal.ofReal U)
    (hlow : ∀ a ∈ closedBall base R, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ENNReal.ofReal (c * t ^ n) ≤ m (ball a t))
    (F : Finset A) (hF : ↑F ⊆ closedBall base R) (hs : 0 < s) (hs1 : s ≤ 1)
    (hsep : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → 2 * s < dist a b) :
    (F.card : ℝ) * (c * s ^ n) ≤ U := by
  have hdisj : (↑F : Set A).PairwiseDisjoint fun a ↦ ball a s := fun a ha b hb hab ↦
    ball_disjoint_ball (by linarith [hsep a ha b hb hab])
  have hsum : F.card • ENNReal.ofReal (c * s ^ n) ≤ ∑ a ∈ F, m (ball a s) :=
    Finset.card_nsmul_le_sum _ _ _ fun a ha ↦ hlow a (hF ha) s hs hs1
  rw [← measure_biUnion_finset hdisj fun a _ ↦ measurableSet_ball] at hsum
  have hsub : (⋃ a ∈ F, ball a s) ⊆ ball base (R + 1) := by
    intro y hy
    obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 hy
    have h1 := mem_closedBall.1 (hF ha)
    rw [mem_ball] at hya ⊢
    have := dist_triangle y a base
    linarith
  have h := hsum.trans ((measure_mono hsub).trans hup)
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff hU] at h
  exact h

end Abstract

section Transfer

variable {Ai : ℕ → Type u} [∀ i, MetricSpace (Ai i)] [∀ i, ProperSpace (Ai i)]
  {X : Type v} [MetricSpace X] {Z : Type w} [MetricSpace Z]

/-- **Near points in a ball.** From the third clause of Definition 9.6: for `R, ε > 0` and large
`i`, every point `Ψ z`, `z ∈ B̄_R(x)`, is within `ε` of `Ψi i b` with `b ∈ B̄_{R+ε}(a i)`. -/
theorem exists_near_ball_of_clause {a : ∀ i, Ai i} {x : X} {Ψi : ∀ i, Ai i → Z} {Ψ : X → Z}
    (hΨi : ∀ i, Isometry (Ψi i))
    (hclause : ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
        dist (Ψi i (a i)) (Ψ x) ≤ ε ∧
        Ψi i '' closedBall (a i) R ⊆ cthickening ε (Ψ '' closedBall x (R + ε)) ∧
        Ψ '' closedBall x R ⊆ cthickening ε (Ψi i '' closedBall (a i) (R + ε)))
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ z ∈ closedBall x R,
      ∃ b ∈ closedBall (a i) (R + ε), dist (Ψi i b) (Ψ z) ≤ ε := by
  obtain ⟨i₀, hi₀⟩ := hclause ε hε R hR
  refine eventually_atTop.2 ⟨i₀, fun i hi z hz ↦ ?_⟩
  obtain ⟨-, -, h3⟩ := hi₀ i hi
  have hmem : Ψ z ∈ cthickening ε (Ψi i '' closedBall (a i) (R + ε)) := h3 ⟨z, hz, rfl⟩
  rw [((isCompact_closedBall _ _).image (hΨi i).continuous).cthickening_eq_biUnion_closedBall
    hε.le] at hmem
  obtain ⟨w, ⟨b, hb, rfl⟩, hw⟩ := mem_iUnion₂.1 hmem
  exact ⟨b, hb, by rw [dist_comm]; exact mem_closedBall.1 hw⟩

variable [∀ i, MeasurableSpace (Ai i)] [∀ i, BorelSpace (Ai i)]

/-- **Transfer of the packing bound to the limit.** Suppose the ball hypotheses of
`card_le_of_separated` hold in every `Ai i` with measure `m i` and base point `a i`
(radius `R + 1`, constants `c, U` independent of `i`). Then an `ε`-separated finite subset of
`B̄_R(x)` (`0 < ε ≤ 4`) has `card · c (ε/4)ⁿ ≤ U`. -/
theorem card_le_of_separated_limit {a : ∀ i, Ai i} {x : X} {Ψi : ∀ i, Ai i → Z} {Ψ : X → Z}
    (hΨi : ∀ i, Isometry (Ψi i)) (hΨ : Isometry Ψ)
    (hclause : ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
        dist (Ψi i (a i)) (Ψ x) ≤ ε ∧
        Ψi i '' closedBall (a i) R ⊆ cthickening ε (Ψ '' closedBall x (R + ε)) ∧
        Ψ '' closedBall x R ⊆ cthickening ε (Ψi i '' closedBall (a i) (R + ε)))
    (m : ∀ i, Measure (Ai i)) {n : ℕ} {R c U : ℝ} (hR : 0 < R) (hU : 0 ≤ U)
    (hup : ∀ i, m i (ball (a i) (R + 1 + 1)) ≤ ENNReal.ofReal U)
    (hlow : ∀ i, ∀ b ∈ closedBall (a i) (R + 1), ∀ t : ℝ, 0 < t → t ≤ 1 →
      ENNReal.ofReal (c * t ^ n) ≤ m i (ball b t))
    {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 4) (F : Finset X) (hF : ↑F ⊆ closedBall x R)
    (hsep : ∀ y ∈ F, ∀ y' ∈ F, y ≠ y' → ε < dist y y') :
    (F.card : ℝ) * (c * (ε / 4) ^ n) ≤ U := by
  classical
  have hτ : 0 < ε / 4 := by positivity
  obtain ⟨i, hi⟩ := (exists_near_ball_of_clause hΨi hclause hR hτ).exists
  have : Nonempty (Ai i) := ⟨a i⟩
  choose! b hbmem hbd using hi
  have hbR : ∀ y ∈ F, b y ∈ closedBall (a i) (R + 1) := fun y hy ↦
    closedBall_subset_closedBall (by linarith) (hbmem y (hF hy))
  have hbsep : ∀ y ∈ F, ∀ y' ∈ F, y ≠ y' → 2 * (ε / 4) < dist (b y) (b y') := by
    intro y hy y' hy' hne
    have h1 := hsep y hy y' hy' hne
    have e1 := hbd y (hF hy)
    have e2 := hbd y' (hF hy')
    have e0 := (hΨi i).dist_eq (b y) (b y')
    have e3 := hΨ.dist_eq y y'
    have := dist_triangle4 (Ψ y) (Ψi i (b y)) (Ψi i (b y')) (Ψ y')
    rw [dist_comm (Ψ y) (Ψi i (b y))] at this
    linarith
  have hinj : Set.InjOn b (↑F : Set X) := fun y hy y' hy' h ↦ by
    by_contra hne
    have := hbsep y hy y' hy' hne
    rw [h, dist_self] at this
    linarith
  have hcard : (F.image b).card = F.card := Finset.card_image_of_injOn hinj
  have key := card_le_of_separated (m i) (a i) (n := n) (R := R + 1) (c := c) (U := U)
    (s := ε / 4) hU (hup i) (hlow i) (F.image b)
    (by intro y hy; obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy; exact hbR y' hy')
    hτ (by linarith)
    (by
      intro u hu v hv huv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hv
      exact hbsep y hy y' hy' (fun h ↦ huv (h ▸ rfl)))
  rwa [hcard] at key

end Transfer

end RicciGeometry
