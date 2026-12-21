module

public import RicciGeometry.HeatConstruct.KernelSeriesInit
public import Mathlib.Analysis.PSeries

/-!
# Initial condition for smooth functions, counting part

From the sup bound `heatCountSup`: the eigenvalues are bounded below by a positive constant and
`∑ (1+λ_i)^{-p}` converges for `p ≥ 2j+2`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Finset Filter
open scoped Topology

set_option linter.unusedSectionVars false

namespace RicciGeometry

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} {μ : Measure M} [IsFiniteMeasure μ] {φ : ι → M → ℝ} {lam : ι → ℝ}
  {C : ℝ} {j : ℕ}

/-- `∑ (1+λ_i)^{-p}` converges when `p ≥ 2j+2`. -/
theorem heatKInit_inv_pow_summable (hC : 0 ≤ C) (h : heatCountSup φ lam C j)
    (hmeas : ∀ i, Measurable (φ i)) (hnorm : ∀ i, ∫ x, φ i x * φ i x ∂μ = 1)
    (hlam : ∀ i, 0 ≤ lam i) (p : ℕ) (hp : 2 * j + 2 ≤ p) :
    Summable (fun i => ((1 + lam i) ^ p)⁻¹) := by
  set A := C ^ 2 * μ.real univ with hA
  have hA0 : 0 ≤ A := by positivity
  have hf0 : 0 ≤ (fun i => ((1 + lam i) ^ p)⁻¹) := fun i => by
    have := hlam i
    simp only [Pi.zero_apply]; positivity
  let s : ℕ → Set ι := fun k => {i | ⌊lam i⌋₊ = k}
  rw [summable_partition hf0 (s := s) (fun i => ⟨⌊lam i⌋₊, rfl, fun k hk => hk.symm⟩)]
  have hshell : ∀ k : ℕ, ∀ u : Finset (s k),
      ∑ i ∈ u, ((1 + lam i) ^ p)⁻¹ ≤
        A * (((k : ℝ) + 2) ^ (2 * j) * (((1 : ℝ) + k) ^ p)⁻¹) := by
    intro k u
    have hcard := heatCount_card_le hC h hmeas hnorm (Λ := (k : ℝ) + 1) (by positivity)
      (u.map (Function.Embedding.subtype _)) (fun i hi => by
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.1 hi
        have := Nat.lt_floor_add_one (lam a)
        have ha : ⌊lam a⌋₊ = k := a.2
        rw [ha] at this
        exact this.le)
    rw [Finset.card_map] at hcard
    have hpt : ∀ i : s k, ((1 + lam i) ^ p)⁻¹ ≤ (((1 : ℝ) + k) ^ p)⁻¹ := by
      intro i
      have ha : ⌊lam i⌋₊ = k := i.2
      have hk : (k : ℝ) ≤ lam i := by
        have := Nat.floor_le (hlam i); rwa [ha] at this
      have := hlam i
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) p)
    calc ∑ i ∈ u, ((1 + lam i) ^ p)⁻¹
        ≤ ∑ _i ∈ u, (((1 : ℝ) + k) ^ p)⁻¹ := Finset.sum_le_sum fun i _ => hpt i
      _ = (u.card : ℝ) * (((1 : ℝ) + k) ^ p)⁻¹ := by simp
      _ ≤ (A * (1 + ((k : ℝ) + 1)) ^ (2 * j)) * (((1 : ℝ) + k) ^ p)⁻¹ := by gcongr
      _ = A * (((k : ℝ) + 2) ^ (2 * j) * (((1 : ℝ) + k) ^ p)⁻¹) := by
        have : (1 + ((k : ℝ) + 1)) = (k : ℝ) + 2 := by ring
        rw [this]; ring
  have hs : ∀ k, Summable fun i : s k => ((1 + lam i) ^ p)⁻¹ := by
    intro k
    exact summable_of_sum_le (fun i => by simpa using hf0 i) (hshell k)
  refine ⟨hs, ?_⟩
  have hb : Summable (fun k : ℕ => A * (2 ^ p * ((((k : ℝ) + 2)) ^ 2)⁻¹)) := by
    have h1 : Summable (fun k : ℕ => (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹) :=
      (summable_nat_add_iff 2).2 (Real.summable_nat_pow_inv.2 (by norm_num))
    push_cast at h1
    exact (h1.mul_left (2 ^ p)).mul_left A
  refine Summable.of_nonneg_of_le (fun k => tsum_nonneg fun i => hf0 i) (fun k => ?_) hb
  have hk := (hs k).tsum_le_of_sum_le (hshell k)
  refine hk.trans (mul_le_mul_of_nonneg_left ?_ hA0)
  set x : ℝ := (k : ℝ) + 2 with hx
  have hx2 : (2 : ℝ) ≤ x := by rw [hx]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have h1 : x ^ (2 * j + 2) ≤ x ^ p := pow_le_pow_right₀ (by linarith) hp
  have h2 : x ^ p ≤ 2 ^ p * ((1 : ℝ) + k) ^ p := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by rw [hx]; ring_nf; linarith) p
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  calc x ^ (2 * j) * x ^ 2 = x ^ (2 * j + 2) := (pow_add _ _ _).symm
    _ ≤ _ := h1.trans h2

/-- The eigenvalues are bounded below by a positive constant. -/
theorem heatKInit_lam_lower (hC : 0 ≤ C) (h : heatCountSup φ lam C j)
    (hmeas : ∀ i, Measurable (φ i)) (hnorm : ∀ i, ∫ x, φ i x * φ i x ∂μ = 1)
    (hlam : ∀ i, 0 < lam i) : ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ lam i := by
  have hfin := heatCount_levelSet_finite hC h hmeas hnorm (Λ := 1) zero_le_one
  by_cases hne : hfin.toFinset.Nonempty
  · obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image hfin.toFinset lam hne
    have hi0' : lam i0 ≤ 1 := by simpa using hi0
    refine ⟨lam i0, hlam i0, fun i => ?_⟩
    by_cases hi : lam i ≤ 1
    · exact hmin i (by simpa using hi)
    · exact hi0'.trans (not_le.1 hi).le
  · refine ⟨1, one_pos, fun i => ?_⟩
    by_contra hi
    exact hne ⟨i, by simpa using (not_le.1 hi).le⟩

end RicciGeometry
