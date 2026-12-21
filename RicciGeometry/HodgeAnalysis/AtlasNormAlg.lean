module

public import RicciGeometry.HodgeAnalysis.AtlasRecon

/-!
# Frame-tuple bounds for covectors

For a `p`-covector `α` at a point of a chart domain and the
orthonormal frame `e_k = orthoFrame x k z`:

* `sq_apply_frame_le`: `(α(e_{t_1}, …, e_{t_p}))² ≤ ⟪α, α⟫` for every index tuple `t`;
* `abs_apply_update_frame_le`: `|α(e_t with the `l`-th slot replaced by `v`)| ≤ n ‖v‖ √⟪α, α⟫`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

universe u

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local notation "emb" => Set.powersetCard.ofFinEmbEquiv.symm

section Generic

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {p n : ℕ}

/-- If the squares of the values of an alternating map on the sorted sub-tuples of a family `e`
are bounded by `B`, so are the squares of its values on all tuples. -/
theorem sq_apply_comp_le (f : V [⋀^Fin p]→L[ℝ] ℝ) (e : Fin n → V) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ s : Set.powersetCard (Fin n) p, (f (fun l ↦ e (emb s l))) ^ 2 ≤ B)
    (t : Fin p → Fin n) : (f (fun l ↦ e (t l))) ^ 2 ≤ B := by
  classical
  by_cases ht : Function.Injective t
  · set S : Finset (Fin n) := Finset.univ.image t with hSdef
    have hS : S.card = p := by
      rw [hSdef, Finset.card_image_of_injective _ ht, Finset.card_univ, Fintype.card_fin]
    set g : Fin p ↪o Fin n := Finset.orderEmbOfFin S hS with hg
    have hrange : ∀ i, ∃ j, g j = t i := fun i ↦ by
      have : t i ∈ Set.range g := by
        rw [hg, Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      exact this
    choose σ hσ using hrange
    have hσi : Function.Injective σ := fun i j hij ↦ ht (by rw [← hσ i, ← hσ j, hij])
    let pm : Equiv.Perm (Fin p) := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσi)
    set s : Set.powersetCard (Fin n) p := Set.powersetCard.ofFinEmbEquiv g with hs
    have hemb : emb s = g := by rw [hs]; exact Equiv.symm_apply_apply _ _
    have key : (fun l ↦ e (t l)) = (fun l ↦ e (emb s l)) ∘ pm := by
      funext l
      simp only [Function.comp, hemb]
      show e (t l) = e (g (σ l))
      rw [hσ]
    have hperm := f.toAlternatingMap.map_perm (fun l ↦ e (emb s l)) pm
    have h1 : f (fun l ↦ e (t l)) = Equiv.Perm.sign pm • f (fun l ↦ e (emb s l)) := by
      rw [key]; exact hperm
    rw [h1]
    have := h s
    rcases Int.units_eq_one_or (Equiv.Perm.sign pm) with h2 | h2 <;> simpa [h2] using this
  · have h0 : f (fun l ↦ e (t l)) = 0 :=
      f.map_eq_zero_of_not_injective _ (fun hi ↦ ht (Function.Injective.of_comp (f := e) hi))
    rw [h0]
    simpa using hB

end Generic

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- **Tuple bound**: for `z` in the chart domain of `x`, `(α(e_{t_1}, …, e_{t_p}))² ≤ ⟪α, α⟫`. -/
theorem sq_apply_frame_le (x : M) {z : M} (hz : z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x).source) {p : ℕ}
    (α : FormAt (𝔼 n) p z) (t : Fin p → Fin n) :
    (α (fun l ↦ orthoFrame x (t l) z)) ^ 2 ≤ formInner α α := by
  refine sq_apply_comp_le α (fun k ↦ orthoFrame x k z) _ (formInner_self_nonneg α)
    (fun s ↦ ?_) t
  rw [formInner_eq_sum_orthoFrame x hz α]
  exact Finset.single_le_sum (f := fun s : Set.powersetCard (Fin n) p ↦
    (α (fun l ↦ orthoFrame x (emb s l) z)) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ s)

/-- The orthonormal frame as an orthonormal basis of the tangent space. -/
def orthoFrameBasis (x : M) {z : M} (hz : z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x).source) :
    OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) :=
  have hfd : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) :=
    inferInstanceAs (FiniteDimensional ℝ (𝔼 n))
  have hcard : Fintype.card (Fin n) = Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) := by
    rw [Fintype.card_fin]
    exact (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm
  have ho := orthonormal_orthoFrame x hz
  OrthonormalBasis.mk ho (ho.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge

theorem orthoFrameBasis_apply (x : M) {z : M} (hz : z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x).source)
    (k : Fin n) : orthoFrameBasis x hz k = orthoFrame x k z := by
  simp [orthoFrameBasis]

/-- **Tuple bound with one free slot**: `|α(e_t[l ↦ v])| ≤ n ‖v‖ √⟪α, α⟫`. -/
theorem abs_apply_update_frame_le (x : M) {z : M} (hz : z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x).source)
    {p : ℕ} (α : FormAt (𝔼 n) p z) (t : Fin p → Fin n) (l : Fin p)
    (v : TangentSpace 𝓘(ℝ, 𝔼 n) z) :
    |α (Function.update (fun l' ↦ orthoFrame x (t l') z) l v)| ≤
      n * ‖v‖ * √(formInner α α) := by
  classical
  set OB := orthoFrameBasis x hz with hOB
  set m : Fin p → TangentSpace 𝓘(ℝ, 𝔼 n) z := fun l' ↦ orthoFrame x (t l') z with hm
  let L : TangentSpace 𝓘(ℝ, 𝔼 n) z →ₗ[ℝ] ℝ := α.toAlternatingMap.toMultilinearMap.toLinearMap m l
  have hL : ∀ w, L w = α (Function.update m l w) := fun w ↦ rfl
  have hv : v = ∑ j, ⟪OB j, v⟫ • OB j := (OB.sum_repr' v).symm
  have h1 : α (Function.update m l v) = ∑ j, ⟪OB j, v⟫ * α (Function.update m l (OB j)) := by
    rw [← hL]
    refine (congrArg L hv).trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hL, smul_eq_mul]
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h2 : ∀ j, |⟪OB j, v⟫ * α (Function.update m l (OB j))| ≤ ‖v‖ * √(formInner α α) := by
    intro j
    rw [abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg _)
    · exact (abs_real_inner_le_norm _ _).trans (by rw [OB.orthonormal.1 j, one_mul])
    · refine Real.abs_le_sqrt ?_
      have : Function.update m l (OB j) = fun l' ↦ orthoFrame x (Function.update t l j l') z := by
        funext l'
        by_cases h : l' = l
        · subst h; simp [orthoFrameBasis_apply x hz, hOB]
        · simp [Function.update_of_ne h, hm]
      rw [this]
      exact sq_apply_frame_le x hz α _
  calc ∑ j, |⟪OB j, v⟫ * α (Function.update m l (OB j))|
      ≤ ∑ _j : Fin n, ‖v‖ * √(formInner α α) := Finset.sum_le_sum fun j _ ↦ h2 j
    _ = n * ‖v‖ * √(formInner α α) := by simp [mul_assoc]

end RicciGeometry
