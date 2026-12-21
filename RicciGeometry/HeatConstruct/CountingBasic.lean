module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Data.Set.Finite.Basic

/-!
# Counting and summability from a sup-norm bound on eigenfunction sums (heat-kernel construction)

Abstract setting: a finite measure `μ` on `M`, measurable functions `φ i` orthonormal in `L²(μ)`,
and eigenvalues `lam i ≥ 0`.  The hypothesis `heatCountSup φ lam C j` (to be supplied by the Sobolev
estimates) says that finite combinations of eigenfunctions with eigenvalue `≤ Λ` satisfy
`|∑ a_i φ_i x| ≤ C (1+Λ)^j (∑ a_i²)^{1/2}`.  It yields:

* `heatCount_bessel`: `∑_{i∈S} φ_i(x)² ≤ C² (1+Λ)^{2j}`;
* `heatCount_card_le`, `heatCount_levelSet_finite`: the level sets `{lam ≤ Λ}` are finite with
  at most `C² μ(univ) (1+Λ)^{2j}` elements;
* `heatCount_summable`, `heatCount_summable_sq`, `heatCount_summable_sup`: summability of
  `exp(-lam i t) (1+lam i)^m`, of `exp(-lam i t) (1+lam i)^m φ_i(x)²`, and
  of `exp(-lam i t) (1+lam i)^m sup_x φ_i(x)²`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Finset

set_option linter.unusedSectionVars false

namespace RicciGeometry

variable {M : Type*} [MeasurableSpace M] {μ : Measure M} {ι : Type*}

/-- The sup-norm hypothesis (SUP): for every `Λ ≥ 0`, finite `S ⊆ {lam ≤ Λ}`, coefficients `a`
and point `x`, `|∑_{i∈S} a_i φ_i(x)| ≤ C (1+Λ)^j (∑_{i∈S} a_i²)^{1/2}`. -/
def heatCountSup (φ : ι → M → ℝ) (lam : ι → ℝ) (C : ℝ) (j : ℕ) : Prop :=
  ∀ Λ : ℝ, 0 ≤ Λ → ∀ S : Finset ι, (∀ i ∈ S, lam i ≤ Λ) → ∀ (a : ι → ℝ) (x : M),
    |∑ i ∈ S, a i * φ i x| ≤ C * (1 + Λ) ^ j * Real.sqrt (∑ i ∈ S, a i ^ 2)

variable {φ : ι → M → ℝ} {lam : ι → ℝ} {C : ℝ} {j : ℕ}

/-- Pointwise Bessel bound. -/
theorem heatCount_bessel (hC : 0 ≤ C) (h : heatCountSup φ lam C j) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (S : Finset ι) (hS : ∀ i ∈ S, lam i ≤ Λ) (x : M) :
    ∑ i ∈ S, φ i x ^ 2 ≤ C ^ 2 * (1 + Λ) ^ (2 * j) := by
  have h1 := h Λ hΛ S hS (fun i => φ i x) x
  have hQ : ∑ i ∈ S, φ i x * φ i x = ∑ i ∈ S, φ i x ^ 2 := by simp [sq]
  have hQ' : ∑ i ∈ S, φ i x ^ 2 = Real.sqrt (∑ i ∈ S, φ i x ^ 2) ^ 2 :=
    (Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)).symm
  have hK : 0 ≤ C * (1 + Λ) ^ j := by positivity
  rw [hQ, abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)] at h1
  have hK2 : (C * (1 + Λ) ^ j) ^ 2 = C ^ 2 * (1 + Λ) ^ (2 * j) := by
    rw [mul_pow, ← pow_mul, mul_comm j 2]
  rw [← hK2]
  set s := Real.sqrt (∑ i ∈ S, φ i x ^ 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  rw [hQ'] at h1 ⊢
  rcases hs0.eq_or_lt with h0 | hpos
  · rw [← h0]; simp; positivity
  · have : s ≤ C * (1 + Λ) ^ j := by
      have h2 : s * s ≤ C * (1 + Λ) ^ j * s := by nlinarith
      exact le_of_mul_le_mul_right h2 hpos
    exact pow_le_pow_left₀ hs0 this 2

section Orth

variable [IsFiniteMeasure μ]

/-- Cardinality bound for finite sets of eigenfunctions below `Λ`. -/
theorem heatCount_card_le (hC : 0 ≤ C) (h : heatCountSup φ lam C j)
    (hmeas : ∀ i, Measurable (φ i))
    (hnorm : ∀ i, ∫ x, φ i x * φ i x ∂μ = 1)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (S : Finset ι) (hS : ∀ i ∈ S, lam i ≤ Λ) :
    (S.card : ℝ) ≤ C ^ 2 * μ.real univ * (1 + Λ) ^ (2 * j) := by
  have hint : ∀ i ∈ S, Integrable (fun x => φ i x * φ i x) μ := by
    intro i hi
    refine Integrable.of_bound ((hmeas i).mul (hmeas i)).aestronglyMeasurable
      (C ^ 2 * (1 + Λ) ^ (2 * j)) (Filter.Eventually.of_forall fun x => ?_)
    have := heatCount_bessel hC h hΛ {i} (by simpa using hS i hi) x
    simp only [Finset.sum_singleton] at this
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_self_nonneg _)]
    linarith
  have hcard : (S.card : ℝ) = ∫ x, ∑ i ∈ S, φ i x * φ i x ∂μ := by
    rw [integral_finsetSum _ hint]
    simp [hnorm]
  rw [hcard]
  calc ∫ x, ∑ i ∈ S, φ i x * φ i x ∂μ
      ≤ ∫ _x, C ^ 2 * (1 + Λ) ^ (2 * j) ∂μ := by
        refine integral_mono (integrable_finsetSum _ hint) (integrable_const _) fun x => ?_
        have := heatCount_bessel hC h hΛ S hS x
        simpa [sq] using this
    _ = _ := by rw [integral_const]; simp [mul_assoc, mul_comm, mul_left_comm]

/-- Level sets of the eigenvalue function are finite. -/
theorem heatCount_levelSet_finite (hC : 0 ≤ C) (h : heatCountSup φ lam C j)
    (hmeas : ∀ i, Measurable (φ i))
    (hnorm : ∀ i, ∫ x, φ i x * φ i x ∂μ = 1)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) : {i | lam i ≤ Λ}.Finite := by
  by_contra hinf
  obtain ⟨t, hts, htc⟩ := (Set.not_finite.mp hinf |>.exists_subset_card_eq
    (⌈C ^ 2 * μ.real univ * (1 + Λ) ^ (2 * j)⌉₊ + 1))
  have := heatCount_card_le hC h hmeas hnorm hΛ t (fun i hi => hts hi)
  rw [htc] at this
  push_cast at this
  have h2 := Nat.le_ceil (C ^ 2 * μ.real univ * (1 + Λ) ^ (2 * j))
  linarith

/-- Cardinality of a level set. -/
theorem heatCount_natCard_le (hC : 0 ≤ C) (h : heatCountSup φ lam C j)
    (hmeas : ∀ i, Measurable (φ i))
    (hnorm : ∀ i, ∫ x, φ i x * φ i x ∂μ = 1)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    (Nat.card {i | lam i ≤ Λ} : ℝ) ≤ C ^ 2 * μ.real univ * (1 + Λ) ^ (2 * j) := by
  have hfin := heatCount_levelSet_finite hC h hmeas hnorm hΛ
  have := heatCount_card_le hC h hmeas hnorm hΛ hfin.toFinset (fun i hi => by simpa using hi)
  rw [Nat.card_eq_card_finite_toFinset hfin]
  exact this

/-- Auxiliary: `∑ (k+2)^p e^{-t k}` converges. -/
theorem heatCount_summable_shift (p : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℕ => ((k : ℝ) + 2) ^ p * Real.exp (-t * k)) := by
  have h1 := (summable_nat_add_iff 2).2 (Real.summable_pow_mul_exp_neg_nat_mul p ht)
  refine (h1.mul_left (Real.exp (2 * t))).congr fun k => ?_
  push_cast
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- Summability of the heat weights. -/
theorem heatCount_summable (hC : 0 ≤ C) (h : heatCountSup φ lam C j)
    (hmeas : ∀ i, Measurable (φ i)) (hnorm : ∀ i, ∫ x, φ i x * φ i x ∂μ = 1)
    (hlam : ∀ i, 0 ≤ lam i) {t : ℝ} (ht : 0 < t) (m : ℕ) :
    Summable (fun i => Real.exp (-lam i * t) * (1 + lam i) ^ m) := by
  set A := C ^ 2 * μ.real univ with hA
  have hA0 : 0 ≤ A := by positivity
  have hf0 : 0 ≤ (fun i => Real.exp (-lam i * t) * (1 + lam i) ^ m) := fun i => by
    have := hlam i
    simp only [Pi.zero_apply]; positivity
  let s : ℕ → Set ι := fun k => {i | ⌊lam i⌋₊ = k}
  rw [summable_partition hf0 (s := s) (fun i => ⟨⌊lam i⌋₊, rfl, fun k hk => hk.symm⟩)]
  have hshell : ∀ k : ℕ, ∀ u : Finset (s k),
      ∑ i ∈ u, Real.exp (-lam i * t) * (1 + lam i) ^ m ≤
        A * ((k : ℝ) + 2) ^ (2 * j + m) * Real.exp (-t * k) := by
    intro k u
    have hcard := heatCount_card_le hC h hmeas hnorm (Λ := (k : ℝ) + 1) (by positivity)
      (u.map (Function.Embedding.subtype _)) (fun i hi => by
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.1 hi
        have := Nat.lt_floor_add_one (lam a)
        have ha : ⌊lam a⌋₊ = k := a.2
        rw [ha] at this
        exact this.le)
    rw [Finset.card_map] at hcard
    have hpt : ∀ i : s k, Real.exp (-lam i * t) * (1 + lam i) ^ m ≤
        ((k : ℝ) + 2) ^ m * Real.exp (-t * k) := by
      intro i
      have ha : ⌊lam i⌋₊ = k := i.2
      have hk : (k : ℝ) ≤ lam i := by
        have := Nat.floor_le (hlam i); rwa [ha] at this
      have hk2 : lam i < (k : ℝ) + 1 := by
        have := Nat.lt_floor_add_one (lam i); rw [ha] at this; exact this
      have := hlam i
      have e1 : Real.exp (-lam i * t) ≤ Real.exp (-t * k) :=
        Real.exp_le_exp.2 (by nlinarith)
      have e2 : (1 + lam i) ^ m ≤ ((k : ℝ) + 2) ^ m :=
        pow_le_pow_left₀ (by positivity) (by linarith) m
      rw [mul_comm]
      exact mul_le_mul e2 e1 (Real.exp_pos _).le (by positivity)
    calc ∑ i ∈ u, Real.exp (-lam i * t) * (1 + lam i) ^ m
        ≤ ∑ _i ∈ u, ((k : ℝ) + 2) ^ m * Real.exp (-t * k) := Finset.sum_le_sum fun i _ => hpt i
      _ = (u.card : ℝ) * (((k : ℝ) + 2) ^ m * Real.exp (-t * k)) := by simp
      _ ≤ (A * (1 + ((k : ℝ) + 1)) ^ (2 * j)) * (((k : ℝ) + 2) ^ m * Real.exp (-t * k)) := by
        gcongr
      _ = A * ((k : ℝ) + 2) ^ (2 * j + m) * Real.exp (-t * k) := by
        rw [pow_add]; ring_nf
  have hs : ∀ k, Summable fun i : s k => Real.exp (-lam i * t) * (1 + lam i) ^ m := by
    intro k
    exact summable_of_sum_le (fun i => by simpa using hf0 i) (hshell k)
  refine ⟨hs, ?_⟩
  refine Summable.of_nonneg_of_le (fun k => tsum_nonneg fun i => hf0 i) (fun k => ?_)
    (((heatCount_summable_shift (2 * j + m) ht).mul_left A))
  have := (hs k).tsum_le_of_sum_le (hshell k)
  simpa [mul_assoc] using this

/-- Pointwise summability with the weight `φ_i(x)²`. -/
theorem heatCount_summable_sq (hC : 0 ≤ C) (h : heatCountSup φ lam C j)
    (hmeas : ∀ i, Measurable (φ i)) (hnorm : ∀ i, ∫ x, φ i x * φ i x ∂μ = 1)
    (hlam : ∀ i, 0 ≤ lam i) {t : ℝ} (ht : 0 < t) (m : ℕ) (x : M) :
    Summable (fun i => Real.exp (-lam i * t) * (1 + lam i) ^ m * φ i x ^ 2) := by
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_)
    ((heatCount_summable hC h hmeas hnorm hlam ht (m + 2 * j)).mul_left (C ^ 2))
  · have := hlam i; positivity
  · have hb := heatCount_bessel hC h (hlam i) {i} (by simp) x
    simp only [Finset.sum_singleton] at hb
    have := hlam i
    calc Real.exp (-lam i * t) * (1 + lam i) ^ m * φ i x ^ 2
        ≤ Real.exp (-lam i * t) * (1 + lam i) ^ m * (C ^ 2 * (1 + lam i) ^ (2 * j)) := by
          gcongr
      _ = C ^ 2 * (Real.exp (-lam i * t) * (1 + lam i) ^ (m + 2 * j)) := by
          rw [pow_add]; ring

/-- Uniform summability: `∑ exp(-λ_i t)(1+λ_i)^m sup_x φ_i(x)² < ∞`, with `sup` the real supremum (junk value `0` if unbounded, which does not occur here). -/
theorem heatCount_summable_sup (hC : 0 ≤ C) (h : heatCountSup φ lam C j)
    (hmeas : ∀ i, Measurable (φ i)) (hnorm : ∀ i, ∫ x, φ i x * φ i x ∂μ = 1)
    (hlam : ∀ i, 0 ≤ lam i) {t : ℝ} (ht : 0 < t) (m : ℕ) :
    Summable (fun i => Real.exp (-lam i * t) * (1 + lam i) ^ m * ⨆ x, φ i x ^ 2) := by
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_)
    ((heatCount_summable hC h hmeas hnorm hlam ht (m + 2 * j)).mul_left (C ^ 2))
  · have := hlam i
    exact mul_nonneg (by positivity) (Real.iSup_nonneg fun x => sq_nonneg _)
  · have := hlam i
    have hsup : (⨆ x, φ i x ^ 2) ≤ C ^ 2 * (1 + lam i) ^ (2 * j) := by
      refine Real.iSup_le (fun x => ?_) (by positivity)
      have hb := heatCount_bessel hC h (hlam i) {i} (by simp) x
      simpa using hb
    calc Real.exp (-lam i * t) * (1 + lam i) ^ m * ⨆ x, φ i x ^ 2
        ≤ Real.exp (-lam i * t) * (1 + lam i) ^ m * (C ^ 2 * (1 + lam i) ^ (2 * j)) := by
          gcongr
      _ = C ^ 2 * (Real.exp (-lam i * t) * (1 + lam i) ^ (m + 2 * j)) := by
          rw [pow_add]; ring

end Orth

end RicciGeometry
