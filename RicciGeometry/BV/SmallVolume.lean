module

public import RicciGeometry.BV.RelativeIsoperimetric
public import RicciGeometry.BV.Overlap
public import RicciGeometry.Comparison.SeparatedNet

/-!
# Theorem 15.12: the isoperimetric inequality for small volumes

Lecture notes, Theorem 15.12 (p. 90): `(Mⁿ, g)`, `n ≥ 2`, complete, `Ric ≥ (n-1)k`, `|B_1(x)| ≥ v > 0`
for all `x`. If `E` has finite perimeter and `|E| ≤ v/2`, then
`P(E) ≥ C(n, k) v^{1/n} |E|^{(n-1)/n}`, with `C(n, k) = smallIsoConst n k`.

Readings: `k` has no sign hypothesis (`Ric ≥ (n-1)k` implies
`Ric ≥ (n-1) min{k,0}`, and the constant is `C(n, min{k, 0})`); "`inf_x |B_1(x)| =: v > 0`" is encoded as
`0 < v ∧ ∀ x, v ≤ |B_1(x)|` (equivalent); `M` is connected (author's convention).

Proof (p. 90): a countable maximal `1`-separated net `S`; on each `B_1(s)` the relative isoperimetric
inequality (Theorem 15.1) applies with `min = |E ∩ B_1(s)|`; `(∑ a_s)^{(n-1)/n} ≤ ∑ a_s^{(n-1)/n}`; the
overlap `∑ χ_{B_1(s)} ≤ N` and `∑ P(E; B_1(s)) ≤ N P(E)` (bounded overlap for the perimeter measure).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace RicciGeometry

/-- The constant of Theorem 15.12: `C(n, k) = (C₁(n, min{k,0}) · N(n, min{k,0}))⁻¹`, with `C₁` the constant of
Theorem 15.1 and `N` the overlap constant. -/
def smallIsoConst (n : ℕ) (k : ℝ) : ℝ := (relIsoConst n (min k 0) * overlapConst n (min k 0))⁻¹

theorem smallIsoConst_pos (n : ℕ) (k : ℝ) : 0 < smallIsoConst n k := by
  unfold smallIsoConst
  have := relIsoConst_pos n (min k 0)
  have := overlapConst_pos n (min k 0)
  positivity

/-- `(∑ a_i)^p ≤ ∑ a_i^p` for `0 < p ≤ 1` in `ℝ≥0∞`. -/
theorem rpow_tsum_le_tsum_rpow {ι : Type*} (a : ι → ℝ≥0∞) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑' i, a i) ^ p ≤ ∑' i, a i ^ p := by
  have hfin : ∀ s : Finset ι, (∑ i ∈ s, a i) ^ p ≤ ∑ i ∈ s, a i ^ p := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [ENNReal.zero_rpow_of_pos hp0]
    | cons j s hj ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact (ENNReal.rpow_add_le_add_rpow _ _ hp0.le hp1).trans (by gcongr)
  have ht : Tendsto (fun s : Finset ι ↦ (∑ i ∈ s, a i) ^ p) atTop (𝓝 ((∑' i, a i) ^ p)) :=
    ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp (CompleteLattice.summable (f := a)).hasSum
  exact le_of_tendsto' ht fun s ↦ (hfin s).trans (sum_le_tsum s)

section Main

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] in
/-- `Ric ≥ κ` implies `Ric ≥ κ'` for `κ' ≤ κ`. -/
theorem ricciGE_mono' {κ κ' : ℝ} (h : κ' ≤ κ) (hR : RicciGE n M κ) : RicciGE n M κ' :=
  fun x e v ↦ (mul_le_mul_of_nonneg_right h (by positivity)).trans (hR x e v)

/-- **Theorem 15.12** (p. 90, isoperimetric inequality for small volumes). Let `(Mⁿ, g)`, `n ≥ 2`, be complete
(and connected, by the author's convention) with `Ric ≥ (n-1)k` and `|B_1(x)| ≥ v > 0` for all `x`. If `E` has finite
perimeter and `|E| ≤ v/2`, then `P(E) ≥ C(n, k) v^{1/n} |E|^{(n-1)/n}`, `C = smallIsoConst n k`. -/
theorem isoperimetric_small_volume [CompleteSpace M] [ConnectedSpace M] (hn : 2 ≤ n) {k : ℝ}
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {v : ℝ} (hv : 0 < v) (hvol : ∀ x : M, ENNReal.ofReal v ≤ μ (eball x 1))
    {E : Set M} (hE : HasFinitePerimeter n μ E) (hEv : μ.real E ≤ v / 2) :
    smallIsoConst n k * v ^ ((1 : ℝ) / n) * μ.real E ^ (((n : ℝ) - 1) / n) ≤
      (perimeter n μ E).toReal := by
  obtain ⟨hEm, hEμ, hP⟩ := hasFinitePerimeter_iff.1 hE
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set k' : ℝ := min k 0 with hk'
  have hk'0 : k' ≤ 0 := min_le_right _ _
  have hRic' : RicciGE n M (((n : ℝ) - 1) * k') :=
    ricciGE_mono' (mul_le_mul_of_nonneg_left (min_le_left k 0) (by linarith)) hRic
  obtain ⟨S, hSc, hSsep, hScov⟩ := exists_countable_separated_cover (n := n) M
  have := hSc.to_subtype
  set r : ℝ := ((n : ℝ) - 1) / n with hr
  have hr0 : 0 < r := by rw [hr]; apply div_pos <;> linarith
  have hr1 : r ≤ 1 := by rw [hr, div_le_one hn0]; linarith
  set C : ℝ := relIsoConst n k' with hC
  have hC0 : 0 < C := relIsoConst_pos n k'
  set N0 : ℝ := overlapConst n k' with hN0
  have hN00 : 0 < N0 := overlapConst_pos n k'
  have hw : 0 < v ^ ((1 : ℝ) / n) := Real.rpow_pos_of_pos hv _
  set K : ℝ := C / v ^ ((1 : ℝ) / n) with hK
  have hK0 : 0 < K := by positivity
  have hEμr : μ E ≠ ⊤ := hEμ.ne
  -- the estimate on each unit ball
  have hball : ∀ s : S, μ (E ∩ eball (s : M) 1) ^ r ≤
      ENNReal.ofReal K * perimeterIn n μ E (eball (s : M) 1) := by
    intro s
    have hPs : perimeterIn n μ E (eball (s : M) (ENNReal.ofReal 1)) < ⊤ := by
      rw [ENNReal.ofReal_one]
      exact lt_of_le_of_lt (tvOpen_mono_set (subset_univ _)) hP
    have h := relative_isoperimetric hn hk'0 hRic' hμ (s : M) one_pos hEm hPs
    simp only [ENNReal.ofReal_one, one_pow, mul_one] at h hPs
    have hBfin : μ (eball (s : M) 1) ≠ ⊤ := by
      have := measure_eball_lt_top_of_connected hμ (s : M) 1
      rwa [ENNReal.ofReal_one] at this
    have hvV : v ≤ μ.real (eball (s : M) 1) :=
      (ENNReal.ofReal_le_iff_le_toReal hBfin).1 (hvol s)
    have hEB : μ.real (E ∩ eball (s : M) 1) ≤ v / 2 :=
      (measureReal_mono inter_subset_left hEμr).trans hEv
    have hsum := measureReal_sdiff_add_inter (μ := μ) (s := eball (s : M) 1) hEm hBfin
    rw [inter_comm] at hsum
    have hmin : min (μ.real (E ∩ eball (s : M) 1)) (μ.real (eball (s : M) 1 \ E)) =
        μ.real (E ∩ eball (s : M) 1) := min_eq_left (by linarith)
    rw [hmin] at h
    have hVw : v ^ ((1 : ℝ) / n) ≤ μ.real (eball (s : M) 1) ^ ((1 : ℝ) / n) :=
      Real.rpow_le_rpow hv.le hvV (by positivity)
    have hPr0 : 0 ≤ (perimeterIn n μ E (eball (s : M) 1)).toReal := ENNReal.toReal_nonneg
    have h2 : μ.real (E ∩ eball (s : M) 1) ^ r ≤
        K * (perimeterIn n μ E (eball (s : M) 1)).toReal := by
      refine h.trans ?_
      rw [hK, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (mul_nonneg hC0.le hPr0) hw hVw
    have hfin : μ (E ∩ eball (s : M) 1) ≠ ⊤ := ne_top_of_le_ne_top hEμr (measure_mono inter_subset_left)
    calc μ (E ∩ eball (s : M) 1) ^ r
        = ENNReal.ofReal (μ.real (E ∩ eball (s : M) 1) ^ r) := by
          rw [← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg hr0.le]
          simp [Measure.real, ENNReal.ofReal_toReal hfin]
      _ ≤ ENNReal.ofReal (K * (perimeterIn n μ E (eball (s : M) 1)).toReal) :=
          ENNReal.ofReal_le_ofReal h2
      _ = ENNReal.ofReal K * perimeterIn n μ E (eball (s : M) 1) := by
          rw [ENNReal.ofReal_mul hK0.le, ENNReal.ofReal_toReal hPs.ne]
  have hcover : μ E ≤ ∑' s : S, μ (E ∩ eball (s : M) 1) := by
    calc μ E ≤ μ (⋃ s : S, E ∩ eball (s : M) 1) := by
          refine measure_mono fun x hx ↦ ?_
          obtain ⟨s, hs, hxs⟩ := hScov x
          exact mem_iUnion.2 ⟨⟨s, hs⟩, hx, hxs⟩
      _ ≤ _ := measure_iUnion_le _
  have hO := tsum_perimeterIn_le (n := n) (μ := μ) (E := E)
    (A := fun s : S ↦ eball (s : M) 1) (fun s ↦ isOpen_eball.measurableSet)
    (N := ENNReal.ofReal N0) ENNReal.ofReal_ne_top
    (fun x ↦ tsum_indicator_eball_le_overlapConst (by omega) hk'0 hRic' hμ hSsep x) hP
  have hmain : μ E ^ r ≤ ENNReal.ofReal K * (ENNReal.ofReal N0 * perimeter n μ E) := by
    calc μ E ^ r ≤ (∑' s : S, μ (E ∩ eball (s : M) 1)) ^ r := ENNReal.rpow_le_rpow hcover hr0.le
      _ ≤ ∑' s : S, μ (E ∩ eball (s : M) 1) ^ r := rpow_tsum_le_tsum_rpow _ hr0 hr1
      _ ≤ ∑' s : S, ENNReal.ofReal K * perimeterIn n μ E (eball (s : M) 1) :=
          tsum_le_tsum hball
      _ = ENNReal.ofReal K * ∑' s : S, perimeterIn n μ E (eball (s : M) 1) :=
          ENNReal.tsum_mul_left
      _ ≤ _ := by gcongr
  have hPfin : perimeter n μ E ≠ ⊤ := hP.ne
  have hm0 : 0 ≤ μ.real E ^ r := Real.rpow_nonneg measureReal_nonneg _
  have hR : ENNReal.ofReal (μ.real E ^ r) ≤
      ENNReal.ofReal (K * (N0 * (perimeter n μ E).toReal)) := by
    rw [ENNReal.ofReal_mul hK0.le, ENNReal.ofReal_mul hN00.le, ENNReal.ofReal_toReal hPfin,
      ← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg hr0.le]
    simpa [Measure.real, ENNReal.ofReal_toReal hEμr] using hmain
  have hreal : μ.real E ^ r ≤ K * (N0 * (perimeter n μ E).toReal) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hR
  have e : smallIsoConst n k = (C * N0)⁻¹ := rfl
  rw [e]
  have hPr0 : 0 ≤ (perimeter n μ E).toReal := ENNReal.toReal_nonneg
  calc (C * N0)⁻¹ * v ^ ((1 : ℝ) / n) * μ.real E ^ r
      ≤ (C * N0)⁻¹ * v ^ ((1 : ℝ) / n) * (K * (N0 * (perimeter n μ E).toReal)) :=
        mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = (perimeter n μ E).toReal := by rw [hK]; field_simp

end Main

end RicciGeometry
