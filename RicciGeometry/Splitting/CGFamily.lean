module

public import RicciGeometry.Splitting.CGFamilyAux

/-!
# Splitting families (iterated Cheeger-Gromoll)

A *splitting family* is a finite family of smooth
harmonic functions with orthonormal gradients (`IsSplittingFamily`).  On a complete connected manifold
with `Ric ≥ 0`:

* `IsSplittingFamily.card_le`: `d ≤ n` (orthonormal vectors in `T_x M`);
* `IsSplittingFamily.exists_isometryEquiv`: `M ≃ᵢ N ×_{l²} ℝ^d`, `N = {u_i = 0 for all i}` with the induced
  distance, whose `ℝ^d` component is `x ↦ (u_i x)_i`.  The isometry is `x ↦ (π x, u x)` with
  `π = cgProj (u_{d-1}) ∘ ⋯ ∘ cgProj (u_0)`; the distance formula is proved by induction from the one-step
  `cgProduct_formula` and the orthogonality (`CGFamilyAux`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

/-- `d` Cheeger-Gromoll time functions with orthonormal gradients. -/
def IsSplittingFamily {d : ℕ} (u : Fin d → M → ℝ) : Prop :=
  (∀ i, CMDiff ∞ (u i)) ∧ (∀ i (x : M), rlap (𝔼 n) (u i) x = 0) ∧
    ∀ i j (x : M), ⟪rgrad (E := 𝔼 n) (u i) x, rgrad (E := 𝔼 n) (u j) x⟫ = if i = j then 1 else 0

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] in
/-- A splitting family has at most `n` members. -/
theorem IsSplittingFamily.card_le {d : ℕ} {u : Fin d → M → ℝ} (hu : IsSplittingFamily (n := n) u) :
    d ≤ n := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  have hon : Orthonormal ℝ (fun i : Fin d ↦ rgrad (E := 𝔼 n) (u i) x) := by
    rw [orthonormal_iff_ite]
    exact fun i j ↦ hu.2.2 i j x
  have h := hon.linearIndependent.fintype_card_le_finrank
  have h2 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) = n := finrank_euclideanSpace_fin
  simpa [h2] using h

/-- **Splitting families give a metric product**: `M ≃ᵢ N ×_{l²} ℝ^d`, `N = {u_i = 0 ∀ i}`. -/
theorem IsSplittingFamily.exists_isometryEquiv (hRic : RicciGE n M 0) {d : ℕ}
    {u : Fin d → M → ℝ} (hu : IsSplittingFamily (n := n) u) :
    ∃ e : M ≃ᵢ WithLp 2 ({x : M | ∀ i, u i x = 0} × 𝔼 d),
      ∀ x, (e x).snd = WithLp.toLp 2 (fun i ↦ u i x) := by
  classical
  set v : ℕ → M → ℝ := fun i ↦ if h : i < d then u ⟨i, h⟩ else fun _ ↦ 0 with hvdef
  have hv' : ∀ i (hi : i < d), v i = u ⟨i, hi⟩ := fun i hi ↦ by simp [hvdef, hi]
  have hv : ∀ i : Fin d, v i = u i := fun i ↦ hv' i i.is_lt
  have hF : CGFamN n d v := by
    refine ⟨fun i hi ↦ ?_, fun i hi x ↦ ?_, fun i hi j hj x ↦ ?_⟩
    · rw [hv' i hi]; exact hu.1 _
    · rw [hv' i hi]; exact hu.2.1 _ x
    · rw [hv' i hi, hv' j hj, hu.2.2]
      simp only [Fin.mk.injEq]
  have hπ : ∀ p : M, ∀ i : Fin d, u i (cgPk n v d p) = 0 := fun p i ↦ by
    rw [← hv]; exact cgPk_level hRic hF d le_rfl i i.is_lt p
  let f : M → WithLp 2 ({x : M | ∀ i, u i x = 0} × 𝔼 d) := fun p ↦
    WithLp.toLp 2 (⟨cgPk n v d p, hπ p⟩, (WithLp.toLp 2 (fun i : Fin d ↦ u i p) : 𝔼 d))
  have hiso : Isometry f := by
    intro p q
    have hdist := cgPk_dist hRic hF d le_rfl p q
    rw [Finset.sum_range (fun i ↦ (v i p - v i q) ^ 2)] at hdist
    simp only [hv] at hdist
    set A := (edist (cgPk n v d p) (cgPk n v d q)).toReal with hA
    set ea : 𝔼 d := WithLp.toLp 2 (fun i : Fin d ↦ u i p) with hea
    set eb : 𝔼 d := WithLp.toLp 2 (fun i : Fin d ↦ u i q) with heb
    have hB : dist ea eb ^ 2 = ∑ i : Fin d, (u i p - u i q) ^ 2 := by
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ by positivity)]
      simp [hea, heb, Real.dist_eq, sq_abs]
    have hkey : (edist p q).toReal ^ 2 = A ^ 2 + dist ea eb ^ 2 := by
      rw [hB, hdist]; ring
    have hE : edist (f p) (f q) =
        (edist (cgPk n v d p) (cgPk n v d q) ^ 2 + edist ea eb ^ 2) ^ (1 / 2 : ℝ) :=
      (WithLp.prod_edist_eq_add (p := 2) (by norm_num) (f p) (f q)).trans (by norm_num; rfl)
    have h1 : edist ea eb = ENNReal.ofReal (dist ea eb) := edist_dist _ _
    have h2 : edist (cgPk n v d p) (cgPk n v d q) = ENNReal.ofReal A :=
      (ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace _ _)).symm
    have h3 : (A ^ 2 + dist ea eb ^ 2) ^ (1 / 2 : ℝ) = (edist p q).toReal := by
      rw [← hkey, ← Real.sqrt_eq_rpow, Real.sqrt_sq ENNReal.toReal_nonneg]
    rw [hE, h1, h2, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_pow dist_nonneg,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num), h3,
      ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace _ _)]
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨p, h1, h2, h3⟩ := cgPk_surj hRic hF
      (fun i ↦ if h : i < d then z.snd ⟨i, h⟩ else 0) d le_rfl z.fst.1 (fun j hj ↦ by
        rw [hv' j hj]; exact z.fst.2 ⟨j, hj⟩)
    refine ⟨p, WithLp.ofLp_injective 2 (Prod.ext (Subtype.ext h3) ?_)⟩
    ext i
    show u i p = z.snd i
    rw [← hv, h1 i i.is_lt]
    simp [i.is_lt]
  exact ⟨⟨Equiv.ofBijective f ⟨hiso.injective, hsurj⟩, hiso⟩, fun x ↦ rfl⟩

end RicciGeometry
