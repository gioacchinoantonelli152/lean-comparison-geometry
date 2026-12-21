module

public import RicciGeometry.GromovHausdorff.LimitGeodesic
public import RicciGeometry.GromovHausdorff.LimitProduct
public import RicciGeometry.GromovHausdorff.Line
public import RicciGeometry.GromovHausdorff.Precompactness
public import RicciGeometry.Splitting.RicciLimitCover
public import IntermediateCurvature.Splitting.Lemma41

/-!
# Theorem 16.2 (splitting of Ricci limits) for `n ≥ 2`

Route for `n ≥ 2`:
1. the limit `X` is geodesic (`isGeodesicSpace_of_pointedGHCloseConverges`), so Definition 9.6
   gives strong pointed approximations (`PointedGHCloseConverges.pointedConverges`), which are
   recentred at `γ(0)` (`PointedConverges.exists_recenter`);
2. Lemma 4.1 of arXiv:2608.14507 (`IntermediateCurvature.lemma41Input`, `k = 0`, scale `s = 1`,
   residual space a copy of `X` in the universe of the manifolds, segment `γ`) splits the unit
   balls `B_1(q i)`: for each `ε ∈ (0,1)`, for all large `i`, there is a pointed
   `ε`-approximation `B̄_{1/ε}(q i) → B̄_{1/ε}((0, z i)) ⊂ ℝ¹ × Z i` with `Z i` proper length
   (`eventually_isSplitBall_of_pointedConverges`; this replaces step (1) of p. 96);
3. a diagonal choice `ε = 1/(m i + 2)`, `m i → ∞`; covering numbers of the `Z i` from those of the
   components (Theorem 9.5(ii) through the approximations); Gromov precompactness gives
   `(Z i, z i) → (W, w)` along a subsequence;
4. composing (quasi-inverse) approximations `X → M i → ℝ¹ × Z i → ℝ¹ × W` shows that the constant
   sequence `(X, γ 0)` converges to `(ℝ¹ × W, (0, w))`, hence `X ≃ᵢ ℝ¹ × W`
   (`exists_isometryEquiv_of_pointedConverges`);
5. `Y` is the fibre over `0`, in the universe of `X` (`exists_isometryEquiv_withLp_real`).
-/

@[expose] public section

noncomputable section

open Set Metric Manifold Bundle Filter
open scoped ENNReal Manifold ContDiff Topology

universe u v

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Euclidean space is locally connected (a shortcut for instance search on the model space). -/
local instance instLocallyConnectedSpaceEuclidean'' (n : ℕ) : LocallyConnectedSpace (𝔼 n) :=
  inferInstance

section High

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]

/-- **Splitting of unit balls near a line of the limit** (Lemma 4.1 with `k = 0`, `s = 1`). If the
pointed components `(M i, q i)` converge strongly to a proper geodesic space `X` pointed at
`γ 0`, `γ` a line of `X`, and `Ric ≥ -(n-1)δ i` with `δ i → 0`, then for every `ε ∈ (0,1)` the
balls `B_1(q i)` are `(1, ε)`-split for all large `i`. -/
theorem eventually_isSplitBall_of_pointedConverges (hn : 2 ≤ n) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hRic : ∀ i, RicciGE n (M i) (-(((n : ℝ) - 1) * δ i)))
    (p : ∀ i, M i) {X : Type v} [MetricSpace X] [ProperSpace X] (hX : IsGeodesicSpace X)
    {γ : ℝ → X} (hγ : IsLine γ) (q : ∀ i, PointedComponent n (p i))
    (hq : PointedConverges q (γ 0)) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ i in atTop, IsSplitBall 1 ε 1 (ofMetricOf (q i) : componentOpens (𝔼 n) (p i)) := by
  obtain ⟨hL, hδs0, hδs1, H⟩ := lemma41Input.{u} n 0 hn (by omega) ε hε hε1
  obtain ⟨X', _, ⟨e⟩⟩ : ∃ (X' : Type u) (_ : MetricSpace X'), Nonempty (X ≃ᵢ X') :=
    exists_isometryEquiv_univ X
  have : ProperSpace X' := ProperSpace.of_isometryEquiv e
  have hX' : IsGeodesicSpace X' := hX.of_isometryEquiv e
  obtain ⟨S, η, h, hS, hη, hh⟩ := hq
  have hL0 : 0 ≤ L41 n 0 ε := le_trans (inv_pos.2 hε).le hL.le
  have hδlim : Tendsto (fun i ↦ ((n : ℝ) - 1) * δ i) atTop (𝓝 (((n : ℝ) - 1) * 0)) :=
    hδ.const_mul _
  filter_upwards [hh, hS.eventually_ge_atTop (L41 n 0 ε + 1),
    hη.eventually (ge_mem_nhds (show (0 : ℝ) < δs41 n 0 ε / 6 by positivity)),
    hδlim.eventually (ge_mem_nhds (show ((n : ℝ) - 1) * 0 < δs41 n 0 ε by
      rw [mul_zero]; exact hδs0))] with i hi hSi hηi hδi
  have hη0 : 0 ≤ η i := hi.nonneg (by linarith)
  have hc : GHClose (h i) (q i) (γ 0) (L41 n 0 ε) (δs41 n 0 ε) :=
    ((hi.ghClose (by linarith)).restrict hX.hasApproxSegments hL0 (by linarith)).mono
      (by unfold recenterConst; linarith)
  have hc' := (hc.isometryEquiv_comp e).isometryEquiv_comp (isometryEquivWithLpZero X')
  have hRic' : RicciGE n (componentOpens (𝔼 n) (p i)) (-(δs41 n 0 ε / 1 ^ 2)) :=
    ricciGE_restrict _ (ricciGE_mono_l41 (hRic i) (by rw [one_pow, div_one]; linarith))
  exact H (componentOpens (𝔼 n) (p i)) (ofMetricOf (q i)) 1 one_pos hRic' X' inferInstance hX'
    (e (γ 0)) ⟨fun c ↦ WithLp.toLp 2 (0, e (h i c)), by rw [mul_one, mul_one]; exact hc'⟩
    ⟨fun t ↦ e (γ t), rfl, fun a _ b _ ↦ by rw [e.dist_eq]; exact hγ a b⟩

/-- `1/(m+2) → 0`. -/
theorem tendsto_one_div_add_two_atTop :
    Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)

/-- **Theorem 16.2 for `n ≥ 2`** (see `ricciLimit_splitting` for the statement in the notes'
generality). -/
theorem ricciLimit_splitting_of_two_le (hn : 2 ≤ n) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i, RicciGE n (M i) (-(((n : ℝ) - 1) * δ i))) (p : ∀ i, M i)
    {X : Type v} [MetricSpace X] [ProperSpace X] {x : X}
    (hconv : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x)
    {γ : ℝ → X} (hγ : IsLine γ) :
    ∃ (Y : Type v) (_ : MetricSpace Y), ProperSpace Y ∧ CompleteSpace Y ∧ IsLengthSpace Y ∧
      Nonempty (X ≃ᵢ WithLp 2 (ℝ × Y)) := by
  classical
  -- 1. geodesy of the limit, strong approximations, recentring at `γ 0`
  have hX : IsGeodesicSpace X := isGeodesicSpace_of_pointedGHCloseConverges
    (fun i ↦ isGeodesicSpace_pointedComponent (p i)) hconv.pointedGHCloseConverges
  obtain ⟨q, hq, hqb⟩ := PointedConverges.exists_recenter hX
    (hconv.pointedGHCloseConverges.pointedConverges hX) (γ 0)
  -- 2. splittings at the scales `εs m = 1/(m+2)`, diagonal choice `m i → ∞`
  set εs : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 2) with hεs
  have hεs0 : ∀ m, 0 < εs m := fun m ↦ by positivity
  have hεs1 : ∀ m, εs m < 1 := fun m ↦ by
    simp only [hεs]
    rw [div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hsplit : ∀ m, ∀ᶠ i in atTop,
      IsSplitBall 1 (εs m) 1 (ofMetricOf (q i) : componentOpens (𝔼 n) (p i)) :=
    fun m ↦ eventually_isSplitBall_of_pointedConverges hn hδ hRic p hX hγ q hq (hεs0 m) (hεs1 m)
  obtain ⟨mm, hmm, hmmP⟩ := exists_tendsto_atTop_eventually hsplit
  -- 3. residual factors
  have hZ : ∀ i, ∃ (Z : Type u) (_ : MetricSpace Z) (z : Z)
      (F : PointedComponent n (p i) → WithLp 2 ((𝔼 1) × Z)), ProperSpace Z ∧ IsGeodesicSpace Z ∧
      (IsSplitBall 1 (εs (mm i)) 1 (ofMetricOf (q i) : componentOpens (𝔼 n) (p i)) →
        IsPointedApprox F (q i) (WithLp.toLp 2 (0, z)) ((mm i : ℝ) + 2) (εs (mm i))) := by
    intro i
    by_cases hi : IsSplitBall 1 (εs (mm i)) 1 (ofMetricOf (q i) : componentOpens (𝔼 n) (p i))
    · obtain ⟨Z, _, hZp, hZl, z, F, hF⟩ := hi
      have e1 : (εs (mm i))⁻¹ * 1 = (mm i : ℝ) + 2 := by simp [hεs]
      rw [e1, mul_one] at hF
      exact ⟨Z, inferInstance, z, F, hZp, hZl.isGeodesicSpace, fun _ ↦ hF⟩
    · exact ⟨PointedComponent n (p i), inferInstance, q i, fun c ↦ WithLp.toLp 2 (0, c),
        inferInstance, isGeodesicSpace_pointedComponent (p i), fun h' ↦ absurd h' hi⟩
  choose Z instZ z F hZp hZg hF using hZ
  -- covering numbers of the components (Theorem 9.5(ii), uniform Ricci bound)
  obtain ⟨B, hB⟩ := hδ.bddAbove_range
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hRicB : ∀ i, RicciGE n (M i) (((n : ℝ) - 1) * (-B)) := fun i ↦
    ricciGE_mono_l41 (hRic i) (by
      have : δ i ≤ B := hB ⟨i, rfl⟩
      nlinarith)
  obtain ⟨N₀, hN₀⟩ := exists_uniform_cover_pointedComponent (by omega : 1 ≤ n) hRicB p
  have hεmm : Tendsto (fun i ↦ εs (mm i)) atTop (𝓝 0) := tendsto_one_div_add_two_atTop.comp hmm
  have hmm2 : Tendsto (fun i ↦ (mm i : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop.comp hmm)
  set D' := dist x (γ 0) + 1 with hD'
  have hD'0 : 0 ≤ D' := by positivity
  have hcov : ∀ R θ : ℝ, 0 < R → 0 < θ → ∃ N : ℕ, ∀ᶠ i in atTop, ∃ s : Finset (Z i),
      s.card ≤ N ∧ closedBall (z i) R ⊆ ⋃ w ∈ s, closedBall w θ := by
    intro R θ hR hθ
    refine ⟨N₀ (R + 1 + D') (θ / 2), ?_⟩
    filter_upwards [hmmP, hqb,
      hεmm.eventually (ge_mem_nhds (show (0 : ℝ) < min (θ / 4) (1 / 2) by positivity)),
      hmm2.eventually_ge_atTop (R + 1 + θ)] with i hi hqi hεi hTi
    obtain ⟨s₀, hs₀, hcov₀⟩ := hN₀ i (R + 1 + D') (θ / 2) (by positivity) (by positivity)
    refine ⟨s₀.image (fun c ↦ (F i c).snd), Finset.card_image_le.trans hs₀, ?_⟩
    refine subset_cover_of_isPointedApprox (hF i hi) (fun c hc ↦ hcov₀ ?_) hθ hTi
      (hεi.trans (min_le_left _ _)) (hεi.trans (min_le_right _ _))
    rw [mem_closedBall] at hc ⊢
    linarith [dist_triangle c (q i) (PointedComponent.base n (p i))]
  obtain ⟨Nc, hNc⟩ := exists_uniform_cover_of_eventually z hcov
  -- Gromov precompactness for the residual factors
  obtain ⟨φ, W, instW, w, hφ, hWp, hWg, hconvW⟩ := gromovPrecompactness.{u} Z z Nc hZp hZg hNc
  have : ProperSpace W := hWp
  -- 4. composition `X → M i → ℝ¹ × Z i → ℝ¹ × W` along the subsequence
  obtain ⟨S, η, h, hS, hη, hh⟩ := hq
  obtain ⟨T', ε', G, hT', hε', hG⟩ := hconvW
  have hWg' : IsGeodesicSpace (WithLp 2 ((𝔼 1) × W)) :=
    isGeodesicSpace_withLp_of_isGeodesicSpace hWg
  set ρ : ℕ → ℝ := fun j ↦ min (S (φ j)) (min ((mm (φ j) : ℝ) + 2) (T' j - 2 * ε' j)) with hρ
  set κ : ℕ → ℝ := fun j ↦ 7 * (3 * η (φ j)) + 2 * (7 * εs (mm (φ j))) + 2 * (7 * ε' j) with hκ
  have hcomp : ∀ j, ∃ f : X → WithLp 2 ((𝔼 1) × W),
      (IsPointedApprox (h (φ j)) (q (φ j)) (γ 0) (S (φ j)) (η (φ j)) ∧
        IsSplitBall 1 (εs (mm (φ j))) 1
          (ofMetricOf (q (φ j)) : componentOpens (𝔼 n) (p (φ j))) ∧
        IsPointedApprox (G j) (z (φ j)) w (T' j) (ε' j) ∧ 0 ≤ ρ j ∧ 0 ≤ T' j) →
      IsPointedApprox f (γ 0) (WithLp.toLp 2 (0, w)) (ρ j) (κ j) := by
    intro j
    by_cases hj : IsPointedApprox (h (φ j)) (q (φ j)) (γ 0) (S (φ j)) (η (φ j)) ∧
        IsSplitBall 1 (εs (mm (φ j))) 1
          (ofMetricOf (q (φ j)) : componentOpens (𝔼 n) (p (φ j))) ∧
        IsPointedApprox (G j) (z (φ j)) w (T' j) (ε' j) ∧ 0 ≤ ρ j ∧ 0 ≤ T' j
    · obtain ⟨h1, h2, h3, hρ0, hT'0⟩ := hj
      have hρS : ρ j ≤ S (φ j) := min_le_left _ _
      have hρm : ρ j ≤ (mm (φ j) : ℝ) + 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hρT : ρ j ≤ T' j - 2 * ε' j := (min_le_right _ _).trans (min_le_right _ _)
      -- `X → M i`
      obtain ⟨hbar, hbar1, -, -⟩ := h1.exists_quasiInverse
      obtain ⟨A, hA, -⟩ := (hbar1.ghClose (by linarith)).exists_isPointedApprox
        (isGeodesicSpace_pointedComponent (p (φ j))) hρ0 hρS
      -- `M i → ℝ¹ × Z i`
      obtain ⟨B', hB', -⟩ := ((hF (φ j) h2).ghClose (by linarith)).exists_isPointedApprox
        (isGeodesicSpace_withLp_of_isGeodesicSpace (hZg (φ j))) hρ0 hρm
      -- `ℝ¹ × Z i → ℝ¹ × W`
      have hε'0 : 0 ≤ ε' j := h3.nonneg hT'0
      obtain ⟨hP1, hP2, hP3⟩ := h3.prodMap hε'0 (0 : 𝔼 1)
      have hP1' : WithLp.toLp 2 ((WithLp.toLp 2 ((0 : 𝔼 1), z (φ j))).fst,
          G j (WithLp.toLp 2 ((0 : 𝔼 1), z (φ j))).snd) = WithLp.toLp 2 ((0 : 𝔼 1), w) := hP1
      obtain ⟨P, hP, -⟩ := isPointedApprox_of_margin hWg' (by rw [hP1', dist_self]; exact hε'0)
        hP2 hP3 (by linarith) hρ0 hρT
      exact ⟨fun c ↦ P (B' (A c)), fun _ ↦ (hA.comp hB').comp hP⟩
    · exact ⟨fun _ ↦ WithLp.toLp 2 (0, w), fun h' ↦ absurd h' hj⟩
  choose f hf using hcomp
  have hφt := hφ.tendsto_atTop
  have hρt : Tendsto ρ atTop atTop := by
    have h1 : Tendsto (fun j ↦ S (φ j)) atTop atTop := hS.comp hφt
    have h2 : Tendsto (fun j ↦ (mm (φ j) : ℝ) + 2) atTop atTop := hmm2.comp hφt
    have h3 : Tendsto (fun j ↦ T' j - 2 * ε' j) atTop atTop := by
      have := hT'.atTop_add ((hε'.const_mul 2).neg)
      simpa [sub_eq_add_neg] using this
    refine tendsto_atTop.2 fun c ↦ ?_
    filter_upwards [h1.eventually_ge_atTop c, h2.eventually_ge_atTop c,
      h3.eventually_ge_atTop c] with j a b d
    exact le_min a (le_min b d)
  have hκt : Tendsto κ atTop (𝓝 0) := by
    have := ((((hη.comp hφt).const_mul 3).const_mul 7).add
      (((hεmm.comp hφt).const_mul 7).const_mul 2)).add ((hε'.const_mul 7).const_mul 2)
    have h0 : (7 : ℝ) * (3 * 0) + 2 * (7 * 0) + 2 * (7 * 0) = 0 := by norm_num
    rw [h0] at this
    exact this
  have hconst : PointedConverges (Z := fun _ : ℕ ↦ X) (fun _ ↦ γ 0)
      (WithLp.toLp 2 ((0 : 𝔼 1), w)) := by
    refine ⟨ρ, κ, f, hρt, hκt, ?_⟩
    filter_upwards [hφt.eventually hh, hφt.eventually hmmP, hG, hρt.eventually_ge_atTop 0,
      hT'.eventually_ge_atTop 0] with j h1 h2 h3 h4 h5
    exact hf j ⟨h1, h2, h3, h4, h5⟩
  -- 5. rigidity and the factor in the universe of `X`
  have := properSpace_withLp_prod (𝔼 1) W
  obtain ⟨e, -⟩ := exists_isometryEquiv_of_pointedConverges hconst
  obtain ⟨Y, _, ⟨eWY⟩, ⟨eX⟩⟩ := exists_isometryEquiv_withLp_real e
  have : ProperSpace Y := ProperSpace.of_isometryEquiv eWY
  exact ⟨Y, inferInstance, inferInstance, inferInstance,
    isLengthSpace_of_isGeodesicSpace (hWg.of_isometryEquiv eWY), ⟨eX⟩⟩

end High

end RicciGeometry
