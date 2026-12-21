module

public import RicciGeometry.Splitting.Thm171Seq
public import RicciGeometry.Splitting.Thm171Pass
public import RicciGeometry.Splitting.SplitLimitBall
public import RicciGeometry.Splitting.RicciLimit
public import RicciGeometry.Cone.AnnulusSup
public import RicciGeometry.Cone.PointedBalls

/-!
# Theorem 17.1 (splitting map ⇒ splitting space, `Ric ≥ -(n - 1)`)

Lecture notes, Theorem 17.1 (p. 102): *For every `ε > 0`, there exists `δ > 0` such that the
following holds. If `(M, g)` satisfies `Ric ≥ -(n - 1)` and `u : B_16(p) → ℝᵏ` is a
`(k, δ)`-splitting map, then there exists a complete length metric space `Z` such that
`d_pGH((B_1(p), p), (B_1((z, 0ᵏ)), (z, 0ᵏ))) < ε`.*

Formal reading (as ruled by the author, the printed
`Ric ≥ -(n - 1)` is kept; `δ = δ(n, ε)` uniform in `k`; `d_pGH` is `pghEDist` of
the open unit balls with their centers; `ℓ²` product `Z × ℝᵏ`, base `(z, 0)`; no
connectedness; `Z` complete length space, in the universe of `M`): `M` complete,
`IsRiemannianVolume n M μ`, `RicciGE n M (-(n - 1))`, every `k ∈ ℕ`, every `n`.

Proof (pp. 110–112): by contradiction a sequence with `δ_j → 0`;
`u_j(p_j) = 0`; Corollary 9.8 gives a pointed proper geodesic limit `(Y, y)`; the maps converge
(`GHApproxSeq.exists_limit_map`); Lemmas 17.2 (for `u` and each coordinate) and 17.3 pass to the
limit (`GHApproxSeq.splitLimitHyp_of_seq`); the limit unit ball is isometric to the unit ball of
`Z × ℝᵏ` with `Z` complete length (`SplitLimitHyp.exists_isometryEquiv_eball`); the open balls
converge (`tendsto_pghEDist_eball_of_pointedGHConverges`). `k > n`: no `(k, δ)`-splitting map for
`δ < 1/(n+1)²` (rank lemma); `n = 0`: `B_1(p) = {p}`.

* `exists_close_of_seq` — the sequential form;
* `theorem_17_1_of_k` — Theorem 17.1 for fixed `k` and `n ≥ 1`;
* `splitting_space_dim_zero` — `n = 0`;
* **`theorem_17_1`** — Theorem 17.1 as printed.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

section Sequence

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]

/-- **The sequential form of Theorem 17.1** (pp. 110–112). -/
theorem exists_close_of_seq (hn : 1 ≤ n) (k : ℕ) {ε : ℝ} (hε : 0 < ε) (μ : ∀ j, Measure (M j))
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) (hδ0 : ∀ j, 0 ≤ δ j) (hδ1 : ∀ j, δ j ≤ 1)
    (hμ : ∀ j, IsRiemannianVolume n (M j) (μ j)) (hRic : ∀ j, RicciGE n (M j) (-((n : ℝ) - 1)))
    (p : ∀ j, M j) (u : ∀ j, Fin k → M j → ℝ)
    (hu : ∀ j, IsSplittingMap n (μ j) k (δ j) 16 (p j) (u j)) (hu0 : ∀ j i, u j i (p j) = 0) :
    ∃ j, ∃ (Z : Type u) (_ : MetricSpace Z), CompleteSpace Z ∧ IsLengthSpace Z ∧ ∃ z : Z,
      pghEDist (EBall (p j) 1) (EBall (WithLp.toLp 2 (z, (0 : 𝔼 k))) 1)
        (EBall.center (p j) one_pos) (EBall.center _ one_pos) < ENNReal.ofReal ε := by
  have hRic1 : ∀ j, RicciGE n (M j) (((n : ℝ) - 1) * (-1)) := fun j ↦ by
    have := hRic j
    rwa [show ((n : ℝ) - 1) * (-1) = -((n : ℝ) - 1) by ring]
  obtain ⟨φ, hφ, Y, _, _, y, hYg, hconv⟩ :=
    exists_subseq_pointedGHConverges_of_ricciGE_geodesic hn (-1) hRic1 p
  obtain ⟨T, e, F, hT, he, hev⟩ := hconv.pointedGHCloseConverges
  have G : GHApproxSeq (fun j ↦ PointedComponent.base n (p (φ j))) y T e F := ⟨hT, he, hev⟩
  set U : ∀ j, PointedComponent n (p (φ j)) → 𝔼 k := fun j ↦ splitU (p (φ j)) (u (φ j))
    with hUdef
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hUL : ∀ j a b, dist (PointedComponent.base n (p (φ j))) a < 8 →
      dist (PointedComponent.base n (p (φ j))) b < 8 → ‖U j a - U j b‖ ≤ (2 * k) * dist a b := by
    intro j a b ha hb
    refine (norm_splitU_sub_le (hδ0 _) (hu (φ j)) a b ha hb).trans ?_
    have h1 := hδ1 (φ j)
    exact mul_le_mul_of_nonneg_right (by nlinarith) dist_nonneg
  have hU0 : ∀ j, U j (PointedComponent.base n (p (φ j))) = 0 := by
    intro j
    ext i
    simp [hUdef, splitU, hu0]
  obtain ⟨ψ, hψ, uℓ, hcv⟩ := G.exists_limit_map U (by positivity) hUL hU0
  have hLC : LiftConv (X := fun j ↦ PointedComponent n (p (φ (ψ j))))
      (fun j ↦ PointedComponent.base n (p (φ (ψ j)))) y (fun j ↦ F (ψ j)) (fun j ↦ U (ψ j)) uℓ :=
    hcv
  have hρ : StrictMono (φ ∘ ψ) := hφ.comp hψ
  have hδρ : Tendsto (fun j ↦ δ (φ (ψ j))) atTop (𝓝 0) := hδ.comp hρ.tendsto_atTop
  have hP : ∀ η > 0, ∃ θ > 0, ∀ᶠ j in atTop, ∀ a c e' : PointedComponent n (p (φ (ψ j))),
      dist (PointedComponent.base n (p (φ (ψ j)))) a < 2 →
      dist (PointedComponent.base n (p (φ (ψ j)))) c < 2 →
      dist (PointedComponent.base n (p (φ (ψ j)))) e' < 2 →
      ‖U (ψ j) a - U (ψ j) c‖ ≤ θ → |‖U (ψ j) c - U (ψ j) e'‖ - dist c e'| ≤ θ →
      |dist a c ^ 2 + dist c e' ^ 2 - dist a e' ^ 2| ≤ η := by
    intro η hη
    obtain ⟨θ, hθ, H⟩ := pyth_pc.{u} n hη
    refine ⟨θ, hθ, ?_⟩
    filter_upwards [hδρ.eventually (ge_mem_nhds hθ)] with j hj
    exact H _ (μ _) (hμ _) (hRic _) k _ _ ((hu _).mono hj)
  have hPi : ∀ i : Fin k, ∀ η > 0, ∃ θ > 0, ∀ᶠ j in atTop,
      ∀ a c e' : PointedComponent n (p (φ (ψ j))),
      dist (PointedComponent.base n (p (φ (ψ j)))) a < 2 →
      dist (PointedComponent.base n (p (φ (ψ j)))) c < 2 →
      dist (PointedComponent.base n (p (φ (ψ j)))) e' < 2 →
      |U (ψ j) a i - U (ψ j) c i| ≤ θ → |(|U (ψ j) c i - U (ψ j) e' i| - dist c e')| ≤ θ →
      |dist a c ^ 2 + dist c e' ^ 2 - dist a e' ^ 2| ≤ η := by
    intro i η hη
    obtain ⟨θ, hθ, H⟩ := pythi_pc.{u} n hη
    refine ⟨θ, hθ, ?_⟩
    filter_upwards [hδρ.eventually (ge_mem_nhds hθ)] with j hj
    exact H _ (μ _) (hμ _) (hRic _) k _ _ ((hu _).mono hj) i
  have hS : ∀ η > 0, ∀ᶠ j in atTop, ∀ a : PointedComponent n (p (φ (ψ j))),
      dist (PointedComponent.base n (p (φ (ψ j)))) a < 2 → ∀ v : 𝔼 k, ‖v - U (ψ j) a‖ ≤ 4 →
      ∃ b, dist (PointedComponent.base n (p (φ (ψ j)))) b < 8 ∧
        |‖U (ψ j) a - U (ψ j) b‖ - dist a b| ≤ η ∧ ‖U (ψ j) b - v‖ ≤ η := by
    intro η hη
    obtain ⟨θ, hθ, H⟩ := surj_pc.{u} n hη
    filter_upwards [hδρ.eventually (ge_mem_nhds hθ)] with j hj
    exact H _ (μ _) (hμ _) (hRic _) k _ _ ((hu _).mono hj)
  have H := (G.comp hψ).splitLimitHyp_of_seq hYg hLC (by positivity) (fun j ↦ hUL (ψ j))
    (fun j ↦ hU0 (ψ j)) hP hPi hS
  obtain ⟨Z, _, hZc, hZl, z, eI, heI⟩ := H.exists_isometryEquiv_eball
  have hZ0 : pghEDist (EBall y 1) (EBall (WithLp.toLp 2 (z, (0 : 𝔼 k))) 1)
      (EBall.center y one_pos) (EBall.center _ one_pos) = 0 := by
    have := pghEDist_congr eI (IsometryEquiv.refl (EBall (WithLp.toLp 2 (z, (0 : 𝔼 k))) 1))
      (EBall.center y one_pos) (EBall.center _ one_pos)
    rw [heI] at this
    exact this.symm.trans (pghEDist_self _)
  have hlim := tendsto_pghEDist_eball_of_pointedGHConverges hconv
    (fun j ↦ (isGeodesicSpace_pointedComponent (p (φ j))).hasApproxSegments)
    hYg.hasApproxSegments one_pos
  obtain ⟨j, hj⟩ := ((hlim.comp hψ.tendsto_atTop).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨φ (ψ j), Z, inferInstance, hZc, hZl, z, ?_⟩
  calc pghEDist (EBall (p (φ (ψ j))) 1) (EBall (WithLp.toLp 2 (z, (0 : 𝔼 k))) 1)
        (EBall.center _ one_pos) (EBall.center _ one_pos)
      ≤ pghEDist (EBall (p (φ (ψ j))) 1) (EBall (PointedComponent.base n (p (φ (ψ j)))) 1)
          (EBall.center _ one_pos) (EBall.center _ one_pos) +
        pghEDist (EBall (PointedComponent.base n (p (φ (ψ j)))) 1)
          (EBall (WithLp.toLp 2 (z, (0 : 𝔼 k))) 1) (EBall.center _ one_pos)
          (EBall.center _ one_pos) := pghEDist_triangle _ _ _
    _ ≤ 0 + (pghEDist (EBall (PointedComponent.base n (p (φ (ψ j)))) 1) (EBall y 1)
          (EBall.center _ one_pos) (EBall.center _ one_pos) +
        pghEDist (EBall y 1) (EBall (WithLp.toLp 2 (z, (0 : 𝔼 k))) 1) (EBall.center _ one_pos)
          (EBall.center _ one_pos)) := by
        rw [pghEDist_eball_pointedComponent (n := n) (p (φ (ψ j)))]
        exact add_le_add le_rfl (pghEDist_triangle
          (EBall.center (PointedComponent.base n (p (φ (ψ j)))) one_pos)
          (EBall.center y one_pos) (EBall.center _ one_pos))
    _ < ENNReal.ofReal ε := by rw [hZ0, zero_add, add_zero]; exact hj

end Sequence

/-- **Theorem 17.1 for a fixed `k`** (`n ≥ 1`, `δ` depending on `k`). -/
theorem theorem_17_1_of_k (n : ℕ) (hn : 1 ≤ n) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
        [CompleteSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-((n : ℝ) - 1)) →
        ∀ (p : M) (u : Fin k → M → ℝ), IsSplittingMap n μ k δ 16 p u →
          ∃ (Z : Type u) (_ : MetricSpace Z), CompleteSpace Z ∧ IsLengthSpace Z ∧ ∃ z : Z,
            pghEDist (EBall p 1) (EBall (WithLp.toLp 2 (z, (0 : 𝔼 k))) 1)
              (EBall.center p one_pos) (EBall.center _ one_pos) < ENNReal.ofReal ε := by
  by_contra hcon
  push Not at hcon
  choose M i1 i2 i3 i4 i5 i6 i7 i8 i9 μ hμ hRic p u hu hfar using
    fun j : ℕ ↦ hcon (1 / ((j : ℝ) + 1)) (by positivity)
  have hδ1 : ∀ j : ℕ, 1 / ((j : ℝ) + 1) ≤ 1 := fun j ↦ by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  obtain ⟨j, Z, _, hZc, hZl, z, hlt⟩ := exists_close_of_seq hn k hε μ _
    tendsto_one_div_add_atTop_nhds_zero_nat (fun j ↦ by positivity) hδ1 hμ hRic p
    (fun j i y ↦ u j i y - u j i (p j)) (fun j ↦ (hu j).sub_const _) (fun j i ↦ sub_self _)
  exact absurd (hfar j Z inferInstance hZc hZl z) (not_le.2 hlt)

/-- **Dimension `0`**: `B_1(p) = {p}`, no splitting map with `k ≥ 1`, and for `k = 0` the
model ball of `PUnit × ℝ⁰` is a point. No curvature hypothesis is needed. -/
theorem splitting_space_dim_zero {ε : ℝ} (hε : 0 < ε) (M : Type u) [EMetricSpace M]
    [ChartedSpace (𝔼 0) M] [IsManifold 𝓘(ℝ, 𝔼 0) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 0) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 0) ∞ (𝔼 0) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 0) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 0) M] [MeasurableSpace M] [BorelSpace M]
    [CompleteSpace M] (μ : Measure M) (hμ : IsRiemannianVolume 0 M μ) (k : ℕ) (p : M)
    (u : Fin k → M → ℝ) {δ : ℝ} (hδ : δ < 1) (hu : IsSplittingMap 0 μ k δ 16 p u) :
    ∃ (Z : Type u) (_ : MetricSpace Z), CompleteSpace Z ∧ IsLengthSpace Z ∧ ∃ z : Z,
      pghEDist (EBall p 1) (EBall (WithLp.toLp 2 (z, (0 : 𝔼 k))) 1)
        (EBall.center p one_pos) (EBall.center _ one_pos) < ENNReal.ofReal ε := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨PUnit.{u + 1}, inferInstance, inferInstance, isLengthSpace_punit, PUnit.unit, ?_⟩
    refine lt_of_eq_of_lt ?_ (ENNReal.ofReal_pos.2 hε)
    have hsub : ∀ a b : EBall p 1, a = b := fun a b ↦ by
      have ha : edist p a.1 ≠ ⊤ := ne_top_of_lt (mem_eball'.1 a.2)
      have hb : edist p b.1 ≠ ⊤ := ne_top_of_lt (mem_eball'.1 b.2)
      have := eq_of_edist_ne_top_of_dim_zero ha
      have := eq_of_edist_ne_top_of_dim_zero hb
      exact Subtype.ext (by simp_all)
    have hsub' : ∀ a b : EBall (WithLp.toLp 2 ((PUnit.unit : PUnit.{u + 1}), (0 : 𝔼 0))) 1, a = b := fun a b ↦
      Subtype.ext (by
        apply WithLp.ofLp_injective 2
        exact Prod.ext (Subsingleton.elim _ _) (PiLp.ext fun i ↦ i.elim0))
    let e : EBall p 1 ≃ᵢ EBall (WithLp.toLp 2 ((PUnit.unit : PUnit.{u + 1}), (0 : 𝔼 0))) 1 :=
      { toFun := fun _ ↦ EBall.center _ one_pos
        invFun := fun _ ↦ EBall.center p one_pos
        left_inv := fun a ↦ hsub _ _
        right_inv := fun b ↦ hsub' _ _
        isometry_toFun := fun a b ↦ by rw [hsub a b, edist_self, edist_self] }
    have := pghEDist_congr e
      (IsometryEquiv.refl (EBall (WithLp.toLp 2 ((PUnit.unit : PUnit.{u + 1}), (0 : 𝔼 0))) 1))
      (EBall.center p one_pos) (EBall.center _ one_pos)
    exact this.symm.trans (pghEDist_self _)
  · exact (not_isSplittingMap_of_lt_of_isRiemannianVolume hμ (n := 0) hk (by norm_num [hδ])
      (by norm_num) p u hu).elim

/-- **Theorem 17.1** (lecture notes, p. 102), as printed: for every `n` and `ε > 0` there is
`δ > 0` (uniform in `k`) such that for every complete Riemannian `n`-manifold `M` with
Riemannian volume `μ` and `Ric ≥ -(n - 1)` (not necessarily connected), every `k`, `p` and every
`(k, δ)`-splitting map `u` on `B_16(p)`, there are a complete length metric space `Z` and
`z ∈ Z` with `d_pGH((B_1(p), p), (B_1((z, 0)), (z, 0))) < ε`, the model ball in the `ℓ²` product
`Z × ℝᵏ`. -/
theorem theorem_17_1 (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
        [CompleteSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-((n : ℝ) - 1)) →
        ∀ (k : ℕ) (p : M) (u : Fin k → M → ℝ), IsSplittingMap n μ k δ 16 p u →
          ∃ (Z : Type u) (_ : MetricSpace Z), CompleteSpace Z ∧ IsLengthSpace Z ∧ ∃ z : Z,
            pghEDist (EBall p 1) (EBall (WithLp.toLp 2 (z, (0 : 𝔼 k))) 1)
              (EBall.center p one_pos) (EBall.center _ one_pos) < ENNReal.ofReal ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1 / 2, by norm_num, fun M _ _ _ _ _ _ _ _ _ μ hμ _ k p u hu ↦
      splitting_space_dim_zero hε M μ hμ k p u (by norm_num) hu⟩
  choose δk hδk H using fun k : Fin (n + 1) ↦ theorem_17_1_of_k.{u} n hn k hε
  set δ₀ := Finset.univ.inf' Finset.univ_nonempty δk with hδ₀
  have hδ₀pos : 0 < δ₀ := (Finset.lt_inf'_iff _).2 fun k _ ↦ hδk k
  set r : ℝ := 1 / (2 * ((n : ℝ) + 1) ^ 2) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 / ((n : ℝ) + 1) ^ 2 := by
    rw [hr]
    apply one_div_lt_one_div_of_lt (by positivity)
    have : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    linarith
  refine ⟨min r δ₀, lt_min hr0 hδ₀pos, fun M _ _ _ _ _ _ _ _ _ μ hμ hRic k p u hu ↦ ?_⟩
  by_cases hk : k ≤ n
  · have hle : min r δ₀ ≤ δk ⟨k, by omega⟩ :=
      (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ _))
    exact H ⟨k, by omega⟩ M μ hμ hRic p u (hu.mono hle)
  · exact (not_isSplittingMap_of_lt_of_isRiemannianVolume hμ (by omega)
      ((min_le_left _ _).trans_lt hr1) (by norm_num) p u hu).elim

end RicciGeometry
