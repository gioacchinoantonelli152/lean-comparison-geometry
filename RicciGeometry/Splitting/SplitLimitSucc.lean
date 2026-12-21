module

public import RicciGeometry.GromovHausdorff.LimitGeodesic
public import RicciGeometry.GromovHausdorff.LimitProduct
public import RicciGeometry.GromovHausdorff.ProductLine
public import RicciGeometry.GromovHausdorff.Precompactness
public import RicciGeometry.Splitting.SplitLimitSuccCover
public import IntermediateCurvature.Splitting.Lemma41
public import IntermediateCurvature.Paper.Split

/-!
# Limits of `(k+1, ε_j)`-split sequences

Abstract version of steps 3-5 of `ricciLimit_splitting_of_two_le`: if `(A j, a j) → (X, x)` in the
weak pointed sense, `X` proper geodesic, and the unit balls `B_1(a j)` are `(k+1, ε_j)`-split with
`ε_j → 0` (`ε_j > 0` eventually), then `X ≃ᵢ ℝ^{k+1} × W'` with `W'` proper geodesic in the
universe of `X`. No Ricci bound is used: the covering numbers of the residual factors come from
those of `X` through the approximations.
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped Topology

universe u v

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **Limits of `(k+1, ε_j)`-split sequences.** The hypothesis `0 < ε j`
(eventually) is the standing range of Definition 2.1. -/
theorem isometryEquiv_withLp_succ_of_eventually_isSplit {k : ℕ} {A : ℕ → Type u}
    [∀ j, MetricSpace (A j)] [∀ j, ProperSpace (A j)] (hA : ∀ j, IsGeodesicSpace (A j))
    {a : ∀ j, A j} {X : Type v} [MetricSpace X] [ProperSpace X] (hX : IsGeodesicSpace X) {x : X}
    (h : PointedGHCloseConverges a x) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hε0 : ∀ᶠ j in atTop, 0 < ε j) (hs : ∀ᶠ j in atTop, IsSplit (k + 1) (ε j) 1 (a j)) :
    ∃ (W : Type v) (_ : MetricSpace W), ProperSpace W ∧ IsGeodesicSpace W ∧
      Nonempty (X ≃ᵢ WithLp 2 ((𝔼 (k + 1)) × W)) := by
  classical
  have hq := h.pointedConverges hX
  -- residual factors
  have hZ : ∀ j, ∃ (Z : Type u) (_ : MetricSpace Z) (z : Z)
      (F : A j → WithLp 2 ((𝔼 (k + 1)) × Z)), ProperSpace Z ∧ IsGeodesicSpace Z ∧
      (IsSplit (k + 1) (ε j) 1 (a j) →
        IsPointedApprox F (a j) (WithLp.toLp 2 (0, z)) (ε j)⁻¹ (ε j)) := by
    intro j
    by_cases hj : IsSplit (k + 1) (ε j) 1 (a j)
    · obtain ⟨Z, _, hZp, hZl, z, F, hF⟩ := hj
      rw [mul_one, mul_one] at hF
      exact ⟨Z, inferInstance, z, F, hZp, hZl.isGeodesicSpace, fun _ ↦ hF⟩
    · exact ⟨A j, inferInstance, a j, fun c ↦ WithLp.toLp 2 (0, c),
        inferInstance, hA j, fun h' ↦ absurd h' hj⟩
  choose Z instZ z F hZp hZg hF using hZ
  have hε0' : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hε, hε0⟩
  have hinv : Tendsto (fun j ↦ (ε j)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp hε0'
  -- covering numbers
  have hcov : ∀ R θ : ℝ, 0 < R → 0 < θ → ∃ N : ℕ, ∀ᶠ j in atTop, ∃ s : Finset (Z j),
      s.card ≤ N ∧ closedBall (z j) R ⊆ ⋃ w ∈ s, closedBall w θ := by
    intro R θ hR hθ
    obtain ⟨N, hN⟩ := h.eventually_cover (show 0 < R + 1 by linarith) (show 0 < θ / 2 by positivity)
    refine ⟨N, ?_⟩
    filter_upwards [hN, hs, hε.eventually (ge_mem_nhds
      (show (0 : ℝ) < min (θ / 4) (1 / 2) by positivity)),
      hinv.eventually_ge_atTop (R + 1 + θ)] with j ⟨s₀, hs₀, hcov₀⟩ hj hεj hTj
    exact ⟨s₀.image (fun c ↦ (F j c).snd), Finset.card_image_le.trans hs₀,
      subset_cover_of_isPointedApprox (hF j hj) hcov₀ hθ hTj
        (hεj.trans (min_le_left _ _)) (hεj.trans (min_le_right _ _))⟩
  obtain ⟨Nc, hNc⟩ := exists_uniform_cover_of_eventually z hcov
  obtain ⟨φ, W, instW, w, hφ, hWp, hWg, hconvW⟩ := gromovPrecompactness.{u} Z z Nc hZp hZg hNc
  have : ProperSpace W := hWp
  -- composition `X → A j → ℝ^{k+1} × Z j → ℝ^{k+1} × W`
  obtain ⟨S, η, g, hS, hη, hh⟩ := hq
  obtain ⟨T', ε', G, hT', hε', hG⟩ := hconvW
  have hWg' : IsGeodesicSpace (WithLp 2 ((𝔼 (k + 1)) × W)) :=
    isGeodesicSpace_withLp_of_isGeodesicSpace hWg
  set ρ : ℕ → ℝ := fun j ↦ min (S (φ j)) (min ((ε (φ j))⁻¹) (T' j - 2 * ε' j)) with hρ
  set κ : ℕ → ℝ := fun j ↦ 7 * (3 * η (φ j)) + 2 * (7 * ε (φ j)) + 2 * (7 * ε' j) with hκ
  have hcomp : ∀ j, ∃ f : X → WithLp 2 ((𝔼 (k + 1)) × W),
      (IsPointedApprox (g (φ j)) (a (φ j)) x (S (φ j)) (η (φ j)) ∧
        IsSplit (k + 1) (ε (φ j)) 1 (a (φ j)) ∧
        IsPointedApprox (G j) (z (φ j)) w (T' j) (ε' j) ∧ 0 ≤ ρ j ∧ 0 ≤ T' j) →
      IsPointedApprox f x (WithLp.toLp 2 (0, w)) (ρ j) (κ j) := by
    intro j
    by_cases hj : IsPointedApprox (g (φ j)) (a (φ j)) x (S (φ j)) (η (φ j)) ∧
        IsSplit (k + 1) (ε (φ j)) 1 (a (φ j)) ∧
        IsPointedApprox (G j) (z (φ j)) w (T' j) (ε' j) ∧ 0 ≤ ρ j ∧ 0 ≤ T' j
    · obtain ⟨h1, h2, h3, hρ0, hT'0⟩ := hj
      have hρS : ρ j ≤ S (φ j) := min_le_left _ _
      have hρm : ρ j ≤ (ε (φ j))⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
      have hρT : ρ j ≤ T' j - 2 * ε' j := (min_le_right _ _).trans (min_le_right _ _)
      obtain ⟨hbar, hbar1, -, -⟩ := h1.exists_quasiInverse
      obtain ⟨A', hA', -⟩ := (hbar1.ghClose (by linarith)).exists_isPointedApprox
        (hA (φ j)) hρ0 hρS
      obtain ⟨B', hB', -⟩ := ((hF (φ j) h2).ghClose (by linarith)).exists_isPointedApprox
        (isGeodesicSpace_withLp_of_isGeodesicSpace (hZg (φ j))) hρ0 hρm
      have hε'0 : 0 ≤ ε' j := h3.nonneg hT'0
      obtain ⟨hP1, hP2, hP3⟩ := h3.prodMap hε'0 (0 : 𝔼 (k + 1))
      have hP1' : WithLp.toLp 2 ((WithLp.toLp 2 ((0 : 𝔼 (k + 1)), z (φ j))).fst,
          G j (WithLp.toLp 2 ((0 : 𝔼 (k + 1)), z (φ j))).snd) =
          WithLp.toLp 2 ((0 : 𝔼 (k + 1)), w) := hP1
      obtain ⟨P, hP, -⟩ := isPointedApprox_of_margin hWg' (by rw [hP1', dist_self]; exact hε'0)
        hP2 hP3 (by linarith) hρ0 hρT
      exact ⟨fun c ↦ P (B' (A' c)), fun _ ↦ (hA'.comp hB').comp hP⟩
    · exact ⟨fun _ ↦ WithLp.toLp 2 (0, w), fun h' ↦ absurd h' hj⟩
  choose f hf using hcomp
  have hφt := hφ.tendsto_atTop
  have hρt : Tendsto ρ atTop atTop := by
    have h1 : Tendsto (fun j ↦ S (φ j)) atTop atTop := hS.comp hφt
    have h2 : Tendsto (fun j ↦ (ε (φ j))⁻¹) atTop atTop := hinv.comp hφt
    have h3 : Tendsto (fun j ↦ T' j - 2 * ε' j) atTop atTop := by
      have := hT'.atTop_add ((hε'.const_mul 2).neg)
      simpa [sub_eq_add_neg] using this
    refine tendsto_atTop.2 fun c ↦ ?_
    filter_upwards [h1.eventually_ge_atTop c, h2.eventually_ge_atTop c,
      h3.eventually_ge_atTop c] with j a b d
    exact le_min a (le_min b d)
  have hκt : Tendsto κ atTop (𝓝 0) := by
    have := ((((hη.comp hφt).const_mul 3).const_mul 7).add
      (((hε.comp hφt).const_mul 7).const_mul 2)).add ((hε'.const_mul 7).const_mul 2)
    have h0 : (7 : ℝ) * (3 * 0) + 2 * (7 * 0) + 2 * (7 * 0) = 0 := by norm_num
    rw [h0] at this
    exact this
  have hconst : PointedConverges (Z := fun _ : ℕ ↦ X) (fun _ ↦ x)
      (WithLp.toLp 2 ((0 : 𝔼 (k + 1)), w)) := by
    refine ⟨ρ, κ, f, hρt, hκt, ?_⟩
    filter_upwards [hφt.eventually hh, hφt.eventually hs, hG, hρt.eventually_ge_atTop 0,
      hT'.eventually_ge_atTop 0] with j h1 h2 h3 h4 h5
    exact hf j ⟨h1, h2, h3, h4, h5⟩
  -- rigidity and the factor in the universe of `X`
  have := properSpace_withLp_prod (𝔼 (k + 1)) W
  obtain ⟨e, -⟩ := exists_isometryEquiv_of_pointedConverges hconst
  obtain ⟨Y, _, ⟨eWY⟩, ⟨eX⟩⟩ := exists_isometryEquiv_withLp_euclidean e
  have : ProperSpace Y := ProperSpace.of_isometryEquiv eWY
  exact ⟨Y, inferInstance, inferInstance, hWg.of_isometryEquiv eWY, ⟨eX⟩⟩

end RicciGeometry
