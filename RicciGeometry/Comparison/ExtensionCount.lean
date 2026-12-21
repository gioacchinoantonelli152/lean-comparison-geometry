module

public import RicciGeometry.Comparison.ExtensionCountVolume

/-!
# Counting non-extendable points in a Ricci limit

Cheeger–Colding I, Proposition 3.2 / Dai–Pan–Guo, Lemma 3.4: in a (possibly collapsed) Ricci limit
`(C, o)`, a `τη`-separated finite subset of `deepNoExtSet o a b η τ` has at most
`K τ^{-n} η^{1-n}` points, with `K = K(n, a, b)`.

* `eventually_not_hasExtension_of_deep` (transfer): if `z` is deep, then eventually every
  point `u` of the approximating manifold with `Ψi u` within `τη/2` of `Ψ z` lies in the
  annulus `[a/2, 2b]` around the base point and has no `2η`-extension (compactness of closed
  balls of the limit; no limit of geodesics is needed);
* (`ExtensionCountVolume`) `card_mul_le_of_disjoint_balls`: volume count in one manifold, from
  the cut-window estimate and relative Bishop-Gromov;
* `card_le_of_separated_deepNoExtSet`: the main count.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u v w

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local instance instLocallyConnectedSpaceEuclideanEC (n : ℕ) :
    LocallyConnectedSpace (𝔼 n) := inferInstance

section Transfer

variable {X : Type v} [MetricSpace X] [ProperSpace X] {Z : Type w} [MetricSpace Z]

/-- A point of the image of `B̄_R(c)` is within `δ` of the image of `B̄_{R+δ}(o)`, as a point. -/
theorem exists_near_of_subset_cthickening {A : Type*} [MetricSpace A] {Ψi : A → Z} {Ψ : X → Z}
    (hΨ : Isometry Ψ) {c : A} {o : X} {R δ : ℝ} (hδ : 0 < δ)
    (hc : Ψi '' closedBall c R ⊆ cthickening δ (Ψ '' closedBall o (R + δ))) {u : A}
    (hu : dist c u ≤ R) : ∃ x ∈ closedBall o (R + δ), dist (Ψi u) (Ψ x) ≤ δ := by
  have hmem : Ψi u ∈ cthickening δ (Ψ '' closedBall o (R + δ)) :=
    hc ⟨u, by rwa [mem_closedBall, dist_comm], rfl⟩
  rw [((isCompact_closedBall _ _).image hΨ.continuous).cthickening_eq_biUnion_closedBall
    hδ.le] at hmem
  obtain ⟨w, ⟨x, hx, rfl⟩, hw⟩ := mem_iUnion₂.1 hmem
  exact ⟨x, hx, mem_closedBall.1 hw⟩

variable {Ai : ℕ → Type u} [∀ i, MetricSpace (Ai i)]

/-- **Transfer to the approximating spaces.** If `z ∈ deepNoExtSet o a₀ b η τ` in a geodesic
proper limit space, then for large `i`, every `u ∈ Ai i` with `Ψi u` within `τη/2` of `Ψ z`
satisfies `a₀/2 ≤ d(a_i, u) ≤ 2b` and has no `2η`-extension from `a_i`. -/
theorem eventually_not_hasExtension_of_deep (hX : IsGeodesicSpace X) {a : ∀ i, Ai i} {o : X}
    {Ψi : ∀ i, Ai i → Z} {Ψ : X → Z} (hΨi : ∀ i, Isometry (Ψi i)) (hΨ : Isometry Ψ)
    (hclause : ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
        dist (Ψi i (a i)) (Ψ o) ≤ ε ∧
        Ψi i '' closedBall (a i) R ⊆ cthickening ε (Ψ '' closedBall o (R + ε)) ∧
        Ψ '' closedBall o R ⊆ cthickening ε (Ψi i '' closedBall (a i) (R + ε)))
    {a₀ b η τ : ℝ} (ha₀ : 0 < a₀) (hη : 0 < η) (hτ : 0 < τ) {z : X}
    (hz : z ∈ deepNoExtSet o a₀ b η τ) :
    ∀ᶠ i in atTop, ∀ u : Ai i, dist (Ψi i u) (Ψ z) ≤ τ * η / 2 →
      a₀ / 2 ≤ dist (a i) u ∧ dist (a i) u ≤ 2 * b ∧ ¬ HasExtension (a i) u (2 * η) := by
  have hτη : 0 < τ * η := mul_pos hτ hη
  have hz0 := hz z (by rw [dist_self]; exact hτη.le)
  have hb : 0 ≤ b := by
    by_contra hb
    push Not at hb
    have h1 := hz0.1
    have h2 := hz0.2.1
    rw [ENNReal.ofReal_of_nonpos hb.le] at h2
    have h3 := h1.trans h2
    simp only [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h3
    linarith
  have key : ∀ x ∈ closedBall z (τ * η), a₀ ≤ dist o x ∧ dist o x ≤ b ∧
      ¬ ∃ v, dist o v = dist o x + 2 * η ∧ dist x v = 2 * η := by
    intro x hx
    have hxm := hz x (by rw [dist_comm]; exact mem_closedBall.1 hx)
    have hxm' := (mem_noExtSet_iff_dist hb hη.le).1 hxm
    have hxm2 := (mem_noExtSet_iff_dist hb (by positivity : (0 : ℝ) ≤ 2 * η)).1
      (noExtSet_subset_two_mul hX hη.le hxm)
    exact ⟨hxm'.1, hxm'.2.1, hxm2.2.2⟩
  obtain ⟨ε, hε, hεk⟩ := exists_pos_forall_not_approxExtension o z (r := τ * η) (θ := 2 * η)
    (fun x hx ↦ (key x hx).2.2)
  have hkz := key z (mem_closedBall_self hτη.le)
  set δ : ℝ := min (min (ε / 4) (τ * η / 2)) (min (a₀ / 4) 1) with hδdef
  have hδ : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) one_pos)
  have hδ1 : δ ≤ ε / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ τ * η / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ a₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  set R : ℝ := b + τ * η + 2 * η + 2 with hRdef
  have hR : 0 < R := by linarith
  obtain ⟨i₀, hi₀⟩ := hclause δ hδ R hR
  refine eventually_atTop.2 ⟨i₀, fun i hi u hu ↦ ?_⟩
  obtain ⟨h0, hc1, -⟩ := hi₀ i hi
  have dΨ : ∀ x y, dist (Ψ x) (Ψ y) = dist x y := hΨ.dist_eq
  have dΨi : ∀ x y, dist (Ψi i x) (Ψi i y) = dist x y := (hΨi i).dist_eq
  have hdu : dist (a i) u ≤ b + τ * η / 2 + δ := by
    rw [← dΨi]
    have t1 := dist_triangle (Ψi i (a i)) (Ψ o) (Ψi i u)
    have t2 := dist_triangle (Ψ o) (Ψ z) (Ψi i u)
    rw [dΨ] at t2
    linarith [hkz.2.1, dist_comm (Ψi i u) (Ψ z)]
  obtain ⟨x, -, hx⟩ := exists_near_of_subset_cthickening hΨ hδ hc1 (u := u) (by linarith)
  have hxz : x ∈ closedBall z (τ * η) := by
    rw [mem_closedBall, ← dΨ]
    have := dist_triangle (Ψ x) (Ψi i u) (Ψ z)
    linarith [dist_comm (Ψi i u) (Ψ x)]
  have hr1 : |dist (a i) u - dist o x| ≤ 2 * δ := by
    have := abs_dist_sub_dist_le_ext (Ψi i (a i)) (Ψi i u) (Ψ o) (Ψ x)
    rw [dΨi, dΨ] at this
    linarith
  have hr2 := abs_le.1 hr1
  obtain ⟨k1, k2, -⟩ := key x hxz
  refine ⟨by linarith, by linarith [hkz.1], fun hext ↦ ?_⟩
  rw [hasExtension_iff_dist (by positivity)] at hext
  obtain ⟨v, hv1, hv2⟩ := hext
  have hdv : dist (a i) v ≤ R := by linarith
  obtain ⟨y, -, hy⟩ := exists_near_of_subset_cthickening hΨ hδ hc1 (u := v) hdv
  refine hεk x hxz y ?_ ?_
  · have := abs_dist_sub_dist_le_ext (Ψ o) (Ψ y) (Ψi i (a i)) (Ψi i v)
    rw [dΨi, dΨ, dist_comm (Ψ o) (Ψi i (a i))] at this
    rw [dist_comm (Ψ y) (Ψi i v)] at this
    rw [abs_le] at this ⊢
    constructor <;> linarith [this.1, this.2]
  · have := abs_dist_sub_dist_le_ext (Ψ x) (Ψ y) (Ψi i u) (Ψi i v)
    rw [dΨi, dΨ, dist_comm (Ψ x) (Ψi i u)] at this
    rw [dist_comm (Ψ y) (Ψi i v), hv2] at this
    rw [abs_le] at this ⊢
    constructor <;> linarith [this.1, this.2]

end Transfer


section Main

/-- `HasExtension` in the pointed component descends from `HasExtension` in the manifold. -/
theorem hasExtension_base_of_hasExtension {n : ℕ} {M : Type u} [EMetricSpace M]
    [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] {p : M} {u : PointedComponent n p} {η : ℝ}
    (h : HasExtension p (pcVal u) η) : HasExtension (PointedComponent.base n p) u η := by
  obtain ⟨v, hv1, hv2⟩ := h
  have hvne : edist p v ≠ ⊤ := by
    rw [hv1]
    exact ENNReal.add_ne_top.2 ⟨edist_pc_ne_top (PointedComponent.base n p) u,
      ENNReal.ofReal_ne_top⟩
  refine ⟨toPC (n := n) (p := p) hvne, ?_, ?_⟩
  · change edist p (pcVal (toPC (n := n) (p := p) hvne)) = edist p (pcVal u) + _
    rw [pcVal_toPC]
    exact hv1
  · change edist (pcVal u) (pcVal (toPC (n := n) (p := p) hvne)) = _
    rw [pcVal_toPC]
    exact hv2

/-- **Count in a Ricci limit** (CB-E; Cheeger-Colding I, Prop. 3.2, Dai-Pan-Guo, Lemma 3.4).
For `n ≥ 2` and `0 < a < b` there is `K = K(n, a, b)` such that for every pointed Ricci limit
`(X, o)` (`IsRicciLimit`, collapsed or not), every `0 < η ≤ a/4`, `0 < τ ≤ 1`, and every finite
`τη`-separated (pairwise `dist ≥ τ η`) `F ⊆ deepNoExtSet o a b η τ`:
`|F| · τⁿ η^{n-1} ≤ K`, i.e. `|F| ≤ K τ^{-n} η^{1-n}`. -/
theorem card_le_of_separated_deepNoExtSet (n : ℕ) (hn : 2 ≤ n) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) :
    ∃ K : ℝ, ∀ {X : Type w} [MetricSpace X] [ProperSpace X] (o : X),
      IsRicciLimit.{u, w} n X o → ∀ η τ : ℝ, 0 < η → η ≤ a / 4 → 0 < τ → τ ≤ 1 →
        ∀ F : Finset X, ↑F ⊆ deepNoExtSet o a b η τ →
          (∀ y ∈ F, ∀ y' ∈ F, y ≠ y' → τ * η ≤ dist y y') →
          (F.card : ℝ) * (τ ^ n * η ^ (n - 1)) ≤ K := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hb : 0 < b := ha.trans hab
  have hV0 : 0 < volModel (m + 1) 0 1 := volModel_pos (by omega) (le_refl (0 : ℝ)) one_pos
  have hVD : 0 < volModel (m + 1) (-1) (2 * b) :=
    volModel_pos (by omega) (by norm_num : (-1 : ℝ) ≤ 0) (by positivity)
  refine ⟨max (2 * cutWindowConst m (a / 2) (2 * b) * 3 ^ (m + 1) *
    volModel (m + 1) (-1) (2 * b) / volModel (m + 1) 0 1) 0, ?_⟩
  intro X _ _ o h η τ hη hηa hτ hτ1 F hF hsep
  have hX : IsGeodesicSpace X := h.isGeodesicSpace
  have hτη : 0 < τ * η := mul_pos hτ hη
  obtain ⟨M, _, _, _, _, _, _, _, _, _, hRic, p, hconv⟩ := h
  obtain ⟨Z, _, hc, hsep', Ψi, Ψ, hΨi, hΨ, hclause⟩ := id hconv
  -- transfer and approximation, eventually in `i`
  have hdist : ∀ f ∈ F, dist o f ≤ b := fun f hf ↦
    ((mem_noExtSet_iff_dist hb.le hη.le).1 (hF hf f (by rw [dist_self]; exact hτη.le))).2.1
  have hT : ∀ f ∈ F, ∀ᶠ i in atTop, ∀ u : PointedComponent (m + 1) (p i),
      dist (Ψi i u) (Ψ f) ≤ τ * η / 2 →
      a / 2 ≤ dist (PointedComponent.base (m + 1) (p i)) u ∧
        dist (PointedComponent.base (m + 1) (p i)) u ≤ 2 * b ∧
        ¬ HasExtension (PointedComponent.base (m + 1) (p i)) u (2 * η) := fun f hf ↦
    eventually_not_hasExtension_of_deep hX
      (a := fun i ↦ PointedComponent.base (m + 1) (p i)) hΨi hΨ hclause ha hη hτ (hF hf)
  have hN := exists_near_ball_of_clause (a := fun i ↦ PointedComponent.base (m + 1) (p i))
    hΨi hclause (R := b) (ε := τ * η / 6) hb (by positivity)
  obtain ⟨i, hTi, hnear⟩ := (((eventually_all_finset F).2 hT).and hN).exists
  have : Nonempty (PointedComponent (m + 1) (p i)) := ⟨PointedComponent.base (m + 1) (p i)⟩
  have hex : ∀ f ∈ F, ∃ b' ∈ closedBall (PointedComponent.base (m + 1) (p i)) (b + τ * η / 6),
      dist (Ψi i b') (Ψ f) ≤ τ * η / 6 := fun f hf ↦ hnear f (mem_closedBall.2 (by rw [dist_comm]; exact hdist f hf))
  choose! bf hbfm hbfd using hex
  -- the balls
  set s : ℝ := τ * η / 3 with hs
  have hs0 : 0 < s := by positivity
  have hηb : η < b := by linarith
  have hsη : s ≤ η := by nlinarith
  have hdb : ∀ f ∈ F, dist (PointedComponent.base (m + 1) (p i)) (bf f) ≤ b + τ * η / 6 :=
    fun f hf ↦ by rw [dist_comm]; exact mem_closedBall.1 (hbfm f hf)
  have hsepb : ∀ f ∈ F, ∀ f' ∈ F, f ≠ f' → 2 * s ≤ dist (bf f) (bf f') := by
    intro f hf f' hf' hne
    have h1 := hsep f hf f' hf' hne
    have h2 := abs_dist_sub_dist_le_ext (Ψi i (bf f)) (Ψi i (bf f')) (Ψ f) (Ψ f')
    rw [(hΨi i).dist_eq, hΨ.dist_eq] at h2
    have := (abs_le.1 h2).1
    linarith [hbfd f hf, hbfd f' hf']
  have hdisj : (↑F : Set X).PairwiseDisjoint
      fun f ↦ eball (pcVal (bf f)) (ENNReal.ofReal s) := by
    intro f hf f' hf' hne
    have hsp := hsepb f hf f' hf' hne
    refine Set.disjoint_left.2 fun w hw hw' ↦ ?_
    rw [mem_eball] at hw hw'
    have h1 : edist (pcVal (bf f)) (pcVal (bf f')) < ENNReal.ofReal (2 * s) := by
      calc edist (pcVal (bf f)) (pcVal (bf f'))
          ≤ edist (pcVal (bf f)) w + edist w (pcVal (bf f')) := edist_triangle _ _ _
        _ < ENNReal.ofReal s + ENNReal.ofReal s :=
            ENNReal.add_lt_add (by rw [edist_comm]; exact hw) hw'
        _ = ENNReal.ofReal (2 * s) := by
            rw [← ENNReal.ofReal_add hs0.le hs0.le, two_mul]
    rw [← edist_pc, edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h1
    linarith
  have hsub : (⋃ f ∈ F, eball (pcVal (bf f)) (ENNReal.ofReal s)) ⊆
      noExtSet (p i) (a / 2) (2 * b) (2 * η) := by
    intro w hw
    obtain ⟨f, hf, hwf⟩ := mem_iUnion₂.1 hw
    rw [mem_eball] at hwf
    have hfinw : edist (p i) w ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2
        ⟨edist_pc_ne_top (PointedComponent.base (m + 1) (p i)) (bf f), ?_⟩)
        (edist_triangle (p i) (pcVal (bf f)) w)
      rw [edist_comm]
      exact (hwf.trans ENNReal.ofReal_lt_top).ne
    set u : PointedComponent (m + 1) (p i) := toPC (n := m + 1) (p := p i) hfinw with hu
    have hpu : pcVal u = w := pcVal_toPC hfinw
    have hdu : dist u (bf f) ≤ s := by
      rw [dist_pc, hpu]
      exact ENNReal.toReal_le_of_le_ofReal hs0.le hwf.le
    have hdΨ : dist (Ψi i u) (Ψ f) ≤ τ * η / 2 := by
      have := dist_triangle (Ψi i u) (Ψi i (bf f)) (Ψ f)
      rw [(hΨi i).dist_eq] at this
      linarith [hbfd f hf]
    obtain ⟨h1, h2, h3⟩ := hTi f hf u hdΨ
    have e : edist (p i) w = ENNReal.ofReal (dist (PointedComponent.base (m + 1) (p i)) u) := by
      rw [← hpu]
      exact edist_dist (PointedComponent.base (m + 1) (p i)) u
    refine ⟨?_, ?_, fun hext ↦ h3 ?_⟩
    · rw [e]; exact ENNReal.ofReal_le_ofReal h1
    · rw [e]; exact ENNReal.ofReal_le_ofReal h2
    · rw [← hpu] at hext
      exact hasExtension_base_of_hasExtension hext
  have hcount := card_mul_le_of_disjoint_balls (m := m) (hRic i) (by omega) F
    (fun f ↦ pcVal (bf f)) (p i) (a := a / 2) (b := 2 * b) (η := 2 * η) (s := s)
    (by positivity) (by linarith) (by positivity) hs0 (by linarith)
    (fun f hf ↦ edist_pc_ne_top (bf f) (PointedComponent.base (m + 1) (p i)))
    (fun f hf ↦ by
      have e : (edist (pcVal (bf f)) (p i)).toReal =
          dist (bf f) (PointedComponent.base (m + 1) (p i)) :=
        (dist_pc (bf f) (PointedComponent.base (m + 1) (p i))).symm
      rw [e, dist_comm]
      have := hdb f hf
      have : τ * η ≤ a / 4 := by nlinarith
      linarith)
    hdisj hsub
  -- arithmetic
  refine le_trans ?_ (le_max_left _ _)
  have hT3 : 0 < (3 : ℝ) ^ (m + 1) := by positivity
  have hpow : (τ * η / 3) ^ (m + 1) = τ ^ (m + 1) * η ^ m * η / 3 ^ (m + 1) := by
    rw [div_pow, mul_pow]; ring
  rw [hs, hpow] at hcount
  have h1 : (F.card : ℝ) * volModel (m + 1) 0 1 * (τ ^ (m + 1) * η ^ m) * η /
      (3 ^ (m + 1) * volModel (m + 1) (-1) (2 * b)) ≤ cutWindowConst m (a / 2) (2 * b) * (2 * η) := by
    have e : (F.card : ℝ) * (volModel (m + 1) 0 1 * (τ ^ (m + 1) * η ^ m * η / 3 ^ (m + 1)) /
        volModel (m + 1) (-1) (2 * b)) = (F.card : ℝ) * volModel (m + 1) 0 1 *
        (τ ^ (m + 1) * η ^ m) * η / (3 ^ (m + 1) * volModel (m + 1) (-1) (2 * b)) := by
      field_simp
    linarith [hcount, e]
  have h2 := (div_le_iff₀ (by positivity)).1 h1
  have hring : cutWindowConst m (a / 2) (2 * b) * (2 * η) *
      (3 ^ (m + 1) * volModel (m + 1) (-1) (2 * b)) = 2 * cutWindowConst m (a / 2) (2 * b) *
      3 ^ (m + 1) * volModel (m + 1) (-1) (2 * b) * η := by ring
  have h3 : (F.card : ℝ) * volModel (m + 1) 0 1 * (τ ^ (m + 1) * η ^ m) ≤
      2 * cutWindowConst m (a / 2) (2 * b) * 3 ^ (m + 1) * volModel (m + 1) (-1) (2 * b) :=
    le_of_mul_le_mul_right (by linarith [h2, hring]) hη
  rw [Nat.add_sub_cancel, le_div_iff₀ hV0]
  linarith [h3]

end Main

end RicciGeometry
