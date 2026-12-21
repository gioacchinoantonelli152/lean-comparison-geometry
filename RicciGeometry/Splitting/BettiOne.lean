module

public import RicciGeometry.Covering.FirstCohomology
public import RicciGeometry.Covering.DeckMonodromy
public import RicciGeometry.Covering.HomLattice
public import RicciGeometry.Metric.ProductPacking
public import RicciGeometry.Splitting.CGTheorem1215
public import RicciGeometry.BV.Subadditive

/-!
# Theorem 5.3 (b): `b₁ ≤ n` (lecture notes, §5)

For a simply connected Riemannian cover `M' ≅ N ×_{ℓ²} ℝ^d` of a connected Riemannian manifold `M`
with `N` compact, the rank of `H1Hom M x = Hom(π₁(M, x), ℝ)` is at most `d`
(`rank_h1Hom_le_of_splitting`): independent homomorphisms give `(2R+1)^b` distinct, uniformly
separated orbit points within distance `R L` of the base point, which contradicts the polynomial
growth `R^d` of `δ`-separated sets in `N × ℝ^d`.  With Theorem 12.15 (`d ≤ n`) this gives
`theorem_5_3_b`.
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

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

section Displacement

variable {M' : Type v} [EMetricSpace M'] [ChartedSpace (𝔼 n) M'] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M']
  [RiemannianBundle (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M'] [SimplyConnectedSpace M'] {pr : M' → M}

/-- The displacement of a list product is at most the sum of the displacements. -/
theorem IsRiemannianCover.edist_orbitPoint_list_prod_le (hpr : IsRiemannianCover (n := n) pr)
    {x : M} (e : pr ⁻¹' {x}) (l : List (FundamentalGroup M x)) :
    edist (e : M') (hpr.isCoveringMap.orbitPoint e l.prod) ≤
      (l.map fun g ↦ edist (e : M') (hpr.isCoveringMap.orbitPoint e g)).sum := by
  induction l with
  | nil => simp [hpr.isCoveringMap.orbitPoint_one]
  | cons a l ih =>
    rw [List.prod_cons, List.map_cons, List.sum_cons, add_comm]
    exact (hpr.edist_orbitPoint_mul_le e a l.prod).trans (add_le_add_left ih _)

/-- The displacement of `γ ^ m` is at most `m` times that of `γ`. -/
theorem IsRiemannianCover.edist_orbitPoint_pow_le (hpr : IsRiemannianCover (n := n) pr)
    {x : M} (e : pr ⁻¹' {x}) (γ : FundamentalGroup M x) (m : ℕ) :
    edist (e : M') (hpr.isCoveringMap.orbitPoint e (γ ^ m)) ≤
      m * edist (e : M') (hpr.isCoveringMap.orbitPoint e γ) := by
  induction m with
  | zero => simp [hpr.isCoveringMap.orbitPoint_one]
  | succ m ih =>
    rw [pow_succ', Nat.cast_succ, add_mul, one_mul, add_comm]
    exact (hpr.edist_orbitPoint_mul_le e γ (γ ^ m)).trans (add_le_add_left ih _) |>.trans_eq
      (by ring)

/-- The displacement of `γ ^ k` (`k ∈ ℤ`) is at most `|k|` times that of `γ`. -/
theorem IsRiemannianCover.edist_orbitPoint_zpow_le (hpr : IsRiemannianCover (n := n) pr)
    {x : M} (e : pr ⁻¹' {x}) (γ : FundamentalGroup M x) (k : ℤ) :
    edist (e : M') (hpr.isCoveringMap.orbitPoint e (γ ^ k)) ≤
      (k.natAbs : ℝ≥0∞) * edist (e : M') (hpr.isCoveringMap.orbitPoint e γ) := by
  rcases Int.natAbs_eq k with h | h
  · rw [h, zpow_natCast, Int.natAbs_natCast]
    exact hpr.edist_orbitPoint_pow_le e γ _
  · rw [h, zpow_neg, zpow_natCast, hpr.edist_orbitPoint_inv, Int.natAbs_neg, Int.natAbs_natCast]
    exact hpr.edist_orbitPoint_pow_le e γ _

/-- The displacement of `γ₁^{k₁} ⋯ γ_b^{k_b}` is at most `∑ |k_j| ℓ(γ_j)`. -/
theorem IsRiemannianCover.edist_orbitPoint_ofFn_zpow_prod_le (hpr : IsRiemannianCover (n := n) pr)
    {x : M} (e : pr ⁻¹' {x}) {b : ℕ} (γ : Fin b → FundamentalGroup M x) (k : Fin b → ℤ) :
    edist (e : M') (hpr.isCoveringMap.orbitPoint e (List.ofFn fun j ↦ γ j ^ k j).prod) ≤
      ∑ j, ((k j).natAbs : ℝ≥0∞) * edist (e : M') (hpr.isCoveringMap.orbitPoint e (γ j)) := by
  refine (hpr.edist_orbitPoint_list_prod_le e _).trans ?_
  rw [List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_le_sum fun j _ ↦ hpr.edist_orbitPoint_zpow_le e (γ j) (k j)

end Displacement

/-- **`b₁ ≤ d`** for an `ℓ²` splitting `M̃ ≅ N × ℝ^d` of a simply connected Riemannian cover with
`N` compact: the rank of `Hom(π₁(M, x), ℝ)` is at most `d`.  (Purely topological-metric: no curvature
hypothesis is used.) -/
theorem rank_h1Hom_le_of_splitting [CompactSpace M] [ConnectedSpace M]
    {M' : Type v} [EMetricSpace M'] [ChartedSpace (𝔼 n) M'] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M']
    [RiemannianBundle (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M'] [SimplyConnectedSpace M'] {pr : M' → M}
    (hpr : IsRiemannianCover (n := n) pr) (d : ℕ) (N : Type v) [EMetricSpace N] [CompactSpace N]
    (ι : M' ≃ᵢ WithLp 2 (N × (𝔼 d))) (x : M) :
    Module.rank ℝ (H1Hom M x) ≤ d := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  have hb : (((d + 1 : ℕ)) : Cardinal.{u}) ≤ Module.rank ℝ (H1Hom M x) := by
    rw [Nat.cast_succ]; exact_mod_cast Cardinal.natCast_add_one_le_iff.mpr hlt
  obtain ⟨γ, hinj⟩ := exists_pow_prod_injective (G := FundamentalGroup M x) (d + 1) hb
  have : Nonempty M' := inferInstance
  obtain ⟨e₀, he₀⟩ := hpr.surjective x
  let e : pr ⁻¹' {x} := ⟨e₀, he₀⟩
  let orb := hpr.isCoveringMap.orbitPoint e
  let g : (Fin (d + 1) → ℤ) → FundamentalGroup M x := fun k ↦ (List.ofFn fun j ↦ γ j ^ k j).prod
  let P : (Fin (d + 1) → ℤ) → WithLp 2 (N × (𝔼 d)) := fun k ↦ ι (orb (g k))
  have hP : Function.Injective P := fun a b h ↦
    hinj (hpr.orbitPoint_injective e (ι.injective h))
  obtain ⟨δ, hδ, hsepM⟩ := hpr.exists_orbitPoint_separation e
  let ℓ : Fin (d + 1) → ℝ≥0∞ := fun j ↦ edist (e : M') (orb (γ j))
  have hℓ : ∀ j, ℓ j ≠ ⊤ := fun j ↦ edist_ne_top_of_connected _ _
  have hS : ∑ j, ℓ j ≠ ⊤ := (ENNReal.sum_lt_top.mpr fun j _ ↦ (hℓ j).lt_top).ne
  let L : ℝ := (∑ j, ℓ j).toReal
  let F : ℕ → Finset (WithLp 2 (N × (𝔼 d))) := fun R ↦
    (Fintype.piFinset fun _ : Fin (d + 1) ↦ Finset.Icc (-(R : ℤ)) R).image P
  have hcard : ∀ R : ℕ, (2 * R + 1) ^ (d + 1) ≤ (F R).card := fun R ↦ by
    rw [Finset.card_image_of_injective _ hP, Fintype.card_piFinset]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    apply le_of_eq
    congr 1
    omega
  have hball : ∀ R : ℕ, ∀ p ∈ F R, ‖p.snd - (ι e).snd‖ ≤ R * L := by
    intro R p hp
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
    have hk' : ∀ j, (k j).natAbs ≤ R := fun j ↦ by
      have := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk j)
      omega
    have h1 : edist (P k).snd (ι e).snd ≤ edist (P k) (ι e) := WithLp.edist_snd_le _ _
    have h2 : edist (P k) (ι e) = edist (e : M') (orb (g k)) := by
      simp only [P, ι.edist_eq]; exact edist_comm _ _
    have h3 : edist (e : M') (orb (g k)) ≤ (R : ℝ≥0∞) * ∑ j, ℓ j := by
      refine (hpr.edist_orbitPoint_ofFn_zpow_prod_le e γ k).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦
        by gcongr; exact_mod_cast hk' j
    have h4 : ENNReal.ofReal ‖(P k).snd - (ι e).snd‖ ≤ ENNReal.ofReal (R * L) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg R), ENNReal.ofReal_natCast,
        ENNReal.ofReal_toReal hS, ofReal_norm, ← edist_eq_enorm_sub]
      exact h1.trans (h2 ▸ h3)
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h4
  have hsep : ∀ R : ℕ, ∀ p ∈ F R, ∀ q ∈ F R, p ≠ q → ENNReal.ofReal δ ≤ edist p q := by
    intro R p hp q hq hpq
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨k', -, rfl⟩ := Finset.mem_image.mp hq
    have hne : orb (g k) ≠ orb (g k') := fun h ↦ hpq (by simp only [P]; rw [h])
    have := hsepM (g k) (g k') hne
    simpa only [P, ι.edist_eq] using this
  have := le_of_separated_growth N d (d + 1) hδ (ι e).snd L ENNReal.toReal_nonneg F hcard hball hsep
  omega

/-- **Theorem 5.3 (b)**: a compact connected Riemannian `n`-manifold with
`Ric ≥ 0` has `b₁ = rank Hom(π₁, ℝ) ≤ n`. -/
theorem theorem_5_3_b [CompactSpace M] [ConnectedSpace M] (hRic : RicciGE n M 0) (x : M) :
    Module.rank ℝ (H1Hom M x) ≤ n := by
  obtain ⟨M', _, _, _, _, _, _, _, pr, hpr⟩ := exists_riemannianUniversalCover.{u} n M
  obtain ⟨-, d, hd, u, -, -, -, -, -, hcpt, ι, -⟩ := theorem_12_15 hRic hpr
  have : CompactSpace {x : M' | ∀ i, u i x = 0} := isCompact_iff_compactSpace.mp hcpt
  exact (rank_h1Hom_le_of_splitting hpr d _ ι x).trans (by exact_mod_cast hd)

end RicciGeometry
