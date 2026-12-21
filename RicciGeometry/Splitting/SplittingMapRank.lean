module

public import RicciGeometry.Splitting.SplittingMapBridge
public import RicciGeometry.Analysis.Poincare
public import IntermediateCurvature.Analysis.ChartIntegral

/-!
# The rank lemma for splitting maps

The lecture notes quantify
Theorems 16.16, 16.17 over all `k ∈ ℕ`, with `δ = δ(n, ε)`. No premise `k ≤ n` is needed,
because for `k > n` and `ε < 1/(n + 1)²` there is no `(k, ε)`-splitting map at all:

* `one_le_sum_abs_inner_sub_of_finrank_lt` (linear algebra): `m` vectors in an inner product
  space of dimension `< m` have Gram matrix `G` with `Σ_{i,j} |G_ij - δ_ij| ≥ 1` (a nontrivial
  relation `Σ g_i v_i = 0` gives `Σ g_i² = -Σ g_i g_j (G_ij - δ_ij) ≤ (Σ g_i²) Σ |G_ij - δ_ij|`);
* `not_isSplittingMap_of_lt`: if `n < k`, `ε < 1/(n + 1)²` and `0 < Vol(B_r(p)) < ∞`, no
  `(k, ε)`-splitting map on `B_r(p)` exists (integrate the pointwise bound for the first `n + 1`
  components against clause (iii));
* `not_isSplittingMap_of_lt_of_isRiemannianVolume`: the same for the Riemannian volume of a
  complete (not necessarily connected) manifold and `r > 0`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **Rank lemma (linear algebra).** If `dim V < m`, the Gram matrix of any `m` vectors of `V`
is at entrywise `ℓ¹` distance `≥ 1` from the identity. -/
theorem one_le_sum_abs_inner_sub_of_finrank_lt {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {m : ℕ} (hm : Module.finrank ℝ V < m)
    (v : Fin m → V) : 1 ≤ ∑ i, ∑ j, |⟪v i, v j⟫ - if i = j then 1 else 0| := by
  have hnli : ¬ LinearIndependent ℝ v := fun hli ↦ by
    have := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hnli
  set S := ∑ i, g i ^ 2 with hSdef
  have hgS : ∀ i, g i ^ 2 ≤ S := fun i ↦
    Finset.single_le_sum (f := fun l ↦ g l ^ 2) (fun l _ ↦ sq_nonneg (g l)) (Finset.mem_univ i)
  have hS : 0 < S := lt_of_lt_of_le (by positivity) (hgS i₀)
  have hzero : ∑ i, ∑ j, g i * g j * ⟪v i, v j⟫ = 0 := by
    have h0 : ⟪∑ i, g i • v i, ∑ j, g j • v j⟫ = 0 := by rw [hg, inner_zero_left]
    rw [sum_inner] at h0
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hdiag : ∑ i, ∑ j, g i * g j * (if i = j then (1 : ℝ) else 0) = S := by
    simp [hSdef, sq]
  have hsplit : ∑ i, ∑ j, g i * g j * (⟪v i, v j⟫ - if i = j then 1 else 0) = -S := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, hzero, hdiag, zero_sub]
  have hbound : ∀ i j, |g i * g j| ≤ S := fun i j ↦ by
    rw [abs_mul]
    nlinarith [hgS i, hgS j, sq_abs (g i), sq_abs (g j), sq_nonneg (|g i| - |g j|)]
  have hmain : S ≤ S * ∑ i, ∑ j, |⟪v i, v j⟫ - if i = j then 1 else 0| := by
    calc S = |∑ i, ∑ j, g i * g j * (⟪v i, v j⟫ - if i = j then 1 else 0)| := by
          rw [hsplit, abs_neg, abs_of_pos hS]
      _ ≤ ∑ i, ∑ j, |g i * g j * (⟪v i, v j⟫ - if i = j then 1 else 0)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i, ∑ j, S * |⟪v i, v j⟫ - if i = j then 1 else 0| := by
          gcongr with i _ j _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hbound i j) (abs_nonneg _)
      _ = S * ∑ i, ∑ j, |⟪v i, v j⟫ - if i = j then 1 else 0| := by
          simp_rw [Finset.mul_sum]
  exact (le_mul_iff_one_le_right hS).1 hmain

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {k : ℕ} {u : Fin k → M → ℝ}

/-- **Rank lemma (B5).** For `k > n` and `ε < 1/(n + 1)²` there is no `(k, ε)`-splitting map on
a ball of positive finite measure. -/
theorem not_isSplittingMap_of_lt {ε r : ℝ} {p : M} (hk : n < k)
    (hε : ε < 1 / ((n : ℝ) + 1) ^ 2) (h0 : μ (eball p (ENNReal.ofReal r)) ≠ 0)
    (htop : μ (eball p (ENNReal.ofReal r)) ≠ ⊤) : ¬ IsSplittingMap n μ k ε r p u := by
  intro h
  set B := eball p (ENNReal.ofReal r) with hBdef
  have hBm : MeasurableSet B := isOpen_eball.measurableSet
  set ι : Fin (n + 1) → Fin k := Fin.castLE hk with hιdef
  have hι : Injective ι := Fin.castLE_injective hk
  set c := max ε 0 with hcdef
  have hc0 : 0 ≤ c := le_max_right _ _
  have hcn : ((n : ℝ) + 1) ^ 2 * c < 1 := by
    have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    rcases le_total ε 0 with hle | hle
    · rw [hcdef, max_eq_right hle, mul_zero]; exact one_pos
    · rw [hcdef, max_eq_left hle]
      calc ((n : ℝ) + 1) ^ 2 * ε < ((n : ℝ) + 1) ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) :=
            mul_lt_mul_of_pos_left hε hpos
        _ = 1 := by field_simp
  set F : Fin (n + 1) → Fin (n + 1) → M → ℝ≥0∞ := fun i j y ↦
    ENNReal.ofReal |⟪rgrad (E := 𝔼 n) (u (ι i)) y, rgrad (E := 𝔼 n) (u (ι j)) y⟫ -
      if ι i = ι j then 1 else 0| with hFdef
  have hpt : ∀ y, 1 ≤ ∑ i, ∑ j, F i j y := by
    intro y
    have hfr : Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) = n := finrank_euclideanSpace_fin
    have h1 := one_le_sum_abs_inner_sub_of_finrank_lt (V := TangentSpace 𝓘(ℝ, 𝔼 n) y)
      (m := n + 1) (by omega) (fun i ↦ rgrad (E := 𝔼 n) (u (ι i)) y)
    have hnn : ∀ i j, 0 ≤ |⟪rgrad (E := 𝔼 n) (u (ι i)) y, rgrad (E := 𝔼 n) (u (ι j)) y⟫ -
        if ι i = ι j then 1 else 0| := fun _ _ ↦ abs_nonneg _
    calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (∑ i, ∑ j, |⟪rgrad (E := 𝔼 n) (u (ι i)) y,
            rgrad (E := 𝔼 n) (u (ι j)) y⟫ - if ι i = ι j then 1 else 0|) := by
          refine ENNReal.ofReal_le_ofReal (h1.trans (le_of_eq ?_))
          simp only [hι.eq_iff]
      _ = ∑ i, ∑ j, F i j y := by
          rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnn i j]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hnn i j]
  have hmF : ∀ i j, AEMeasurable (F i j) (μ.restrict B) := fun i j ↦
    aemeasurable_ofReal_restrict_eball (h.continuousOn_gram (ι i) (ι j))
  have hIF : ∀ i j, ∫⁻ y in B, F i j y ∂μ ≤ ENNReal.ofReal c * μ B := fun i j ↦
    (h.lintegral_gram_le (ι i) (ι j)).trans (by gcongr; exact le_max_left _ _)
  have hle : μ B ≤ ENNReal.ofReal (((n : ℝ) + 1) ^ 2 * c) * μ B := by
    calc μ B = ∫⁻ _y in B, 1 ∂μ := by rw [setLIntegral_const, one_mul]
      _ ≤ ∫⁻ y in B, ∑ i, ∑ j, F i j y ∂μ := lintegral_mono hpt
      _ ≤ ENNReal.ofReal (∑ _i : Fin (n + 1), ∑ _j : Fin (n + 1), c) * μ B :=
          lintegral_finset_sum_le_ofReal_mul _
            (fun i _ ↦ Finset.aemeasurable_fun_sum _ fun j _ ↦ hmF i j)
            (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hc0)
            (fun i _ ↦ lintegral_finset_sum_le_ofReal_mul _ (fun j _ ↦ hmF i j)
              (fun j _ ↦ hc0) (fun j _ ↦ hIF i j))
      _ = ENNReal.ofReal (((n : ℝ) + 1) ^ 2 * c) * μ B := by
          congr 2
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hfin : ENNReal.ofReal (((n : ℝ) + 1) ^ 2 * c) * μ B ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop
  have hreal := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
  have hpos : 0 < (μ B).toReal := ENNReal.toReal_pos h0 htop
  nlinarith

/-- **Rank lemma, Riemannian form.** On a complete Riemannian `n`-manifold (not necessarily
connected) with its Riemannian volume, for `k > n`, `ε < 1/(n + 1)²` and `r > 0` there is no
`(k, ε)`-splitting map on `B_r(p)`. In particular Theorems 16.16 and 16.17 need no premise
`k ≤ n`. -/
theorem not_isSplittingMap_of_lt_of_isRiemannianVolume [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    [CompleteSpace M] (hμ : IsRiemannianVolume n M μ) {ε r : ℝ} (hk : n < k)
    (hε : ε < 1 / ((n : ℝ) + 1) ^ 2) (hr : 0 < r) (p : M) (u : Fin k → M → ℝ) :
    ¬ IsSplittingMap n μ k ε r p u := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  refine not_isSplittingMap_of_lt hk hε ?_ ?_
  · exact (measure_eball_pos hμ p hr).ne'
  · exact ((measure_mono eball_subset_closedEBall).trans_lt
      (isCompact_closedEBall_of_complete n p ENNReal.ofReal_ne_top).measure_lt_top).ne

end RicciGeometry
