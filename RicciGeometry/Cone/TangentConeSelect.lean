module

public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Diagonal selection on monotone ratios (Theorem 18.6, p. 121)

In the proof of Theorem 18.6 the volume pinching at the scales `8 s_j`, `16 s_j` (`s_j → 0`) must
be made small along the approximating manifolds. The Bishop–Gromov ratios `θ_i(t)` are
nonincreasing in `t` with values in `[0, 1]`; a diagonal (Bolzano–Weierstrass) selection gives a
subsequence along which every `θ_i(8 s_j)` and `θ_i(16 s_j)` converges, and the limits are
monotone, so their differences tend to `0` (the Bishop–Gromov limit `→ 1` is not needed).

* `exists_subseq_pinching` — the selection, for any family `θ i : ℝ → ℝ` of nonincreasing
  functions with values in `[0, 1]` on `(0, ∞)`.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace RicciGeometry

/-- **Diagonal selection on monotone ratios.** Let `θ i : ℝ → ℝ` be nonincreasing on `(0, ∞)`
with values in `[0, 1]` there, and `s j > 0`, `s j → 0`. Then along a subsequence `ψ` every
`θ (ψ i) (8 s j)` and `θ (ψ i) (16 s j)` converges, to `A j` and `B j`, and `A j − B j → 0`. -/
theorem exists_subseq_pinching {θ : ℕ → ℝ → ℝ} (hθ0 : ∀ i t, 0 < t → 0 ≤ θ i t)
    (hθ1 : ∀ i t, 0 < t → θ i t ≤ 1)
    (hanti : ∀ i t t', 0 < t → t ≤ t' → θ i t' ≤ θ i t) {s : ℕ → ℝ} (hs : ∀ j, 0 < s j)
    (hs0 : Tendsto s atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ A B : ℕ → ℝ,
      (∀ j, Tendsto (fun i ↦ θ (ψ i) (8 * s j)) atTop (𝓝 (A j))) ∧
      (∀ j, Tendsto (fun i ↦ θ (ψ i) (16 * s j)) atTop (𝓝 (B j))) ∧
      Tendsto (fun j ↦ A j - B j) atTop (𝓝 0) := by
  set K : Set (ℕ → ℝ × ℝ) := Set.pi univ fun _ ↦ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 with hKdef
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc.prod isCompact_Icc
  set F : ℕ → ℕ → ℝ × ℝ := fun i j ↦ (θ i (8 * s j), θ i (16 * s j)) with hFdef
  have h8 : ∀ j, 0 < 8 * s j := fun j ↦ by linarith [hs j]
  have h16 : ∀ j, 0 < 16 * s j := fun j ↦ by linarith [hs j]
  have hF : ∀ i, F i ∈ K := fun i j _ ↦
    ⟨⟨hθ0 i _ (h8 j), hθ1 i _ (h8 j)⟩, ⟨hθ0 i _ (h16 j), hθ1 i _ (h16 j)⟩⟩
  obtain ⟨L, -, ψ, hψ, hlim⟩ := hK.tendsto_subseq hF
  have hpt : ∀ j, Tendsto (fun i ↦ F (ψ i) j) atTop (𝓝 (L j)) := fun j ↦
    tendsto_pi_nhds.1 hlim j
  have hA : ∀ j, Tendsto (fun i ↦ θ (ψ i) (8 * s j)) atTop (𝓝 (L j).1) := fun j ↦
    (hpt j).fst_nhds
  have hB : ∀ j, Tendsto (fun i ↦ θ (ψ i) (16 * s j)) atTop (𝓝 (L j).2) := fun j ↦
    (hpt j).snd_nhds
  refine ⟨ψ, hψ, fun j ↦ (L j).1, fun j ↦ (L j).2, hA, hB, ?_⟩
  have hA1 : ∀ j, (L j).1 ≤ 1 := fun j ↦
    le_of_tendsto' (hA j) fun i ↦ hθ1 _ _ (h8 j)
  have hBA : ∀ j, (L j).2 ≤ (L j).1 := fun j ↦
    le_of_tendsto_of_tendsto' (hB j) (hA j) fun i ↦ hanti _ _ _ (h8 j) (by linarith [hs j])
  have hcross : ∀ j k, 16 * s j ≤ 8 * s k → (L k).1 ≤ (L j).2 := fun j k h ↦
    le_of_tendsto_of_tendsto' (hA k) (hB j) fun i ↦ hanti _ _ _ (h16 j) h
  have hbdd : BddAbove (range fun j ↦ (L j).1) := ⟨1, by rintro _ ⟨j, rfl⟩; exact hA1 j⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_lt_of_lt_ciSup
    (show (⨆ j, (L j).1) - ε < ⨆ j, (L j).1 by linarith)
  have hev : ∀ᶠ j in atTop, 16 * s j ≤ 8 * s k := by
    have : Tendsto (fun j ↦ 16 * s j) atTop (𝓝 0) := by simpa using hs0.const_mul 16
    exact this.eventually (ge_mem_nhds (h8 k))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, fun j hj ↦ ?_⟩
  have h1 := hcross j k (hN j hj)
  have h2 := le_ciSup hbdd j
  have h3 := hBA j
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
  linarith

end RicciGeometry
