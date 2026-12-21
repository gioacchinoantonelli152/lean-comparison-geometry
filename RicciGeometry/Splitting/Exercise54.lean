module

public import RicciGeometry.Splitting.BettiOne

/-!
# Exercise 5.4 (lecture notes, §5)

If `M` is a compact connected manifold with `Ric ≥ 0` and `b₁(M) = k`, then its simply connected
Riemannian cover splits isometrically as `ℝ^k × N`.  By Theorem 12.15, `M' ≅ N₀ × ℝ^d` with
`N₀` compact, and `k ≤ d` by `rank_h1Hom_le_of_splitting`; the factor `ℝ^d` is regrouped as
`ℝ^k × ℝ^{d-k}` (`prodEuclideanSplitIsometry`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u v

section Regroup

variable {α : Type v} [PseudoEMetricSpace α] {k m : ℕ}

theorem edist_sq_withLp_prod {β : Type*} [PseudoEMetricSpace β] (x y : WithLp 2 (α × β)) :
    edist x y ^ 2 = edist x.fst y.fst ^ 2 + edist x.snd y.snd ^ 2 := by
  rw [WithLp.prod_edist_eq_add (by norm_num), ENNReal.toReal_ofNat]
  simp only [ENNReal.rpow_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem eq_of_sq_eq {x y : ℝ≥0∞} (h : x ^ 2 = y ^ 2) : x = y := by
  have key : ∀ z : ℝ≥0∞, (z ^ 2) ^ (1 / 2 : ℝ) = z := fun z ↦ by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  rw [← key x, ← key y, h]

theorem edist_sq_euclideanSpace {m : ℕ} (a b : 𝔼 m) :
    edist a b ^ 2 = ∑ i, edist (a i) (b i) ^ 2 := by
  rw [EuclideanSpace.edist_eq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The regrouping equivalence `N × ℝ^{k+m} ≃ ℝ^k × (N × ℝ^m)` (coordinatewise). -/
def prodEuclideanSplitEquiv (α : Type v) (k m : ℕ) :
    WithLp 2 (α × (𝔼 (k + m))) ≃ WithLp 2 ((𝔼 k) × WithLp 2 (α × (𝔼 m))) where
  toFun p := WithLp.toLp 2 (WithLp.toLp 2 (fun i : Fin k ↦ p.snd (Fin.castAdd m i)),
    WithLp.toLp 2 (p.fst, WithLp.toLp 2 (fun j : Fin m ↦ p.snd (Fin.natAdd k j))))
  invFun q := WithLp.toLp 2 (q.snd.fst,
    WithLp.toLp 2 (Fin.append (fun i : Fin k ↦ q.fst i) (fun j : Fin m ↦ q.snd.snd j)))
  left_inv p := by
    refine WithLp.ofLp_injective 2 (Prod.ext rfl (PiLp.ext fun i ↦ ?_))
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i <;> simp
  right_inv q := by
    refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i ↦ ?_) ?_)
    · simp
    · refine WithLp.ofLp_injective 2 (Prod.ext rfl (PiLp.ext fun j ↦ ?_))
      simp

theorem prodEuclideanSplitEquiv_edist (p q : WithLp 2 (α × (𝔼 (k + m)))) :
    edist (prodEuclideanSplitEquiv α k m p) (prodEuclideanSplitEquiv α k m q) = edist p q := by
  refine eq_of_sq_eq ?_
  simp [edist_sq_withLp_prod, edist_sq_euclideanSpace, prodEuclideanSplitEquiv, Fin.sum_univ_add]
  ring

/-- The isometry `N ×_{ℓ²} ℝ^{k+m} ≃ᵢ ℝ^k ×_{ℓ²} (N ×_{ℓ²} ℝ^m)`. -/
def prodEuclideanSplitIsometry (α : Type v) [PseudoEMetricSpace α] (k m : ℕ) :
    WithLp 2 (α × (𝔼 (k + m))) ≃ᵢ WithLp 2 ((𝔼 k) × WithLp 2 (α × (𝔼 m))) where
  toEquiv := prodEuclideanSplitEquiv α k m
  isometry_toFun := prodEuclideanSplitEquiv_edist

end Regroup

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

/-- **Exercise 5.4**: if `b₁(M) = k` (rank of `Hom(π₁, ℝ)`), the simply connected
Riemannian cover splits isometrically as `ℝ^k × N`. -/
theorem exercise_5_4 [CompactSpace M] [ConnectedSpace M] (hRic : RicciGE n M 0)
    {M' : Type v} [EMetricSpace M'] [ChartedSpace (𝔼 n) M'] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M']
    [RiemannianBundle (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M'] [SimplyConnectedSpace M'] {pr : M' → M}
    (hpr : IsRiemannianCover (n := n) pr) (x : M) (k : ℕ)
    (hk : Module.rank ℝ (H1Hom M x) = k) :
    ∃ (N : Type v) (_ : EMetricSpace N), Nonempty (M' ≃ᵢ WithLp 2 ((𝔼 k) × N)) := by
  obtain ⟨-, d, hd, u, -, -, -, -, -, hcpt, ι, -⟩ := theorem_12_15 hRic hpr
  have : CompactSpace {x : M' | ∀ i, u i x = 0} := isCompact_iff_compactSpace.mp hcpt
  have hkd : k ≤ d := by
    have h := rank_h1Hom_le_of_splitting hpr d _ ι x
    rw [hk] at h
    exact_mod_cast h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkd
  exact ⟨WithLp 2 ({x : M' | ∀ i, u i x = 0} × (𝔼 m)), inferInstance,
    ⟨ι.trans (prodEuclideanSplitIsometry _ k m)⟩⟩

end RicciGeometry
