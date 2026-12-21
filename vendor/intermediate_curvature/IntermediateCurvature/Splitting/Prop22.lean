module

public import IntermediateCurvature.Splitting.Prop22Core
public import IntermediateCurvature.Splitting.Frame
public import IntermediateCurvature.Analysis.Cor32

/-!
# Proposition 2.2 (harmonic splitting maps), unconditional

**`harmonicSplittingInput : Conditional.HarmonicSplittingInput.{u} εP22 CP22`**, in every universe,
with the explicit universe-free constants
* `CP22 n = cyGradConst n (17/4) + 1` (`Splitting/Prop22Repl.lean`, depends on `n` only);
* `εP22 n k η = min 10⁻⁸ (min c (min (c / (3·10⁴))² (1 / coreL n k η²)))`, `c = coreEps n k η`
  (`Splitting/Prop22Core.lean`).

Proof: `exists_isSplitFrame` turns `IsSplitBall k ε r x` into an `IsSplitFrame` with
`Ψ = 3 splitErr ε = 3·10⁴ √ε ≤ coreEps` and `L = (√ε)⁻¹ ≥ coreL`; then
`exists_splitting_map_of_splitFrame` (P0a). The Laplacian comparison barrier used by Cheng–Yau and
the good cutoffs is the proved `laplacianComparisonBarrier` (complete manifolds), so no hypothesis
remains. As a consequence, `Cor32Input` (Corollary 3.2) holds unconditionally
(`cor32Input_unconditional`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal

universe u

namespace IntermediateCurvature

/-- The splitting threshold `ε(n,k,η)` of Proposition 2.2 (explicit up to the universe-free choice `cyB`
through `coreEps`/`coreL`; no universe parameter, depends only on `n, k, η`). -/
def εP22 (n k : ℕ) (η : ℝ) : ℝ :=
  min (1 / 10 ^ 8) (min (coreEps n k η)
    (min ((coreEps n k η / (3 * 10 ^ 4)) ^ 2) (1 / coreL n k η ^ 2)))

lemma εP22_pos {n k : ℕ} {η : ℝ} (hη : 0 < η) : 0 < εP22 n k η := by
  have hc := coreEps_pos (n := n) (k := k) hη
  have hL := coreL_pos n k η
  unfold εP22
  exact lt_min (by norm_num) (lt_min hc (lt_min (by positivity) (by positivity)))

lemma εP22_lt_one (n k : ℕ) (η : ℝ) : εP22 n k η < 1 :=
  (min_le_left _ _).trans_lt (by norm_num)

/-- **Proposition 2.2** (harmonic splitting maps), unconditional, in every universe. -/
theorem harmonicSplittingInput : Conditional.HarmonicSplittingInput.{u} εP22 CP22 := by
  intro n k hk hkn η hη
  refine ⟨εP22_pos hη, εP22_lt_one n k η, CP22_pos n, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ _ μ hμ x r hr hRic hsplit
  have hn : 1 ≤ n := hk.trans hkn
  set ε := εP22 n k η with hεdef
  have hε0 : 0 < ε := εP22_pos hη
  have hc := coreEps_pos (n := n) (k := k) hη
  have hcL := coreL_pos n k η
  have hε8 : ε ≤ 1 / 10 ^ 8 := min_le_left _ _
  have hεc : ε ≤ coreEps n k η := (min_le_right _ _).trans (min_le_left _ _)
  have hεs : ε ≤ (coreEps n k η / (3 * 10 ^ 4)) ^ 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεL : ε ≤ 1 / coreL n k η ^ 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨-, q₁, q₂, p₁, p₂, -, hF, -, -⟩ := exists_isSplitFrame hε0 hε8 hr hsplit
  have hsq : 0 < √ε := Real.sqrt_pos.2 hε0
  have hΨ : 3 * splitErr ε ≤ coreEps n k η := by
    have h1 : √ε ≤ coreEps n k η / (3 * 10 ^ 4) := by
      rw [show coreEps n k η / (3 * 10 ^ 4) = √((coreEps n k η / (3 * 10 ^ 4)) ^ 2) by
        rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt hεs
    unfold splitErr
    rw [le_div_iff₀ (by norm_num)] at h1
    linarith
  have hL : coreL n k η ≤ (√ε)⁻¹ := by
    have h1 : √ε ≤ 1 / coreL n k η := by
      rw [show 1 / coreL n k η = √((1 / coreL n k η) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (by rwa [div_pow, one_pow])
    rw [le_inv_comm₀ hcL hsq, ← one_div]
    exact h1
  have hΨ0 : 0 ≤ 3 * splitErr ε := by unfold splitErr; positivity
  obtain ⟨v, h1, h2, h3, h4, -⟩ := exists_splitting_map_of_splitFrame (μ := μ) hn hμ hk hkn hη hr
    hε0.le hεc hΨ0 hΨ hL hRic hF
  exact ⟨v, h1, h2, h3, h4⟩

/-- **Corollary 3.2 holds unconditionally** (Prop 2.2 + Bishop–Gromov at comparable radii), in
every universe, with constants `εH32 εP22 bgCompareConst`, `CH32 bgCompareConst`. -/
theorem cor32Input_unconditional :
    Conditional.Cor32Input.{u} (Conditional.εH32 εP22 Conditional.bgCompareConst)
      (Conditional.CH32 Conditional.bgCompareConst) :=
  Conditional.cor32Input_of_inputs harmonicSplittingInput Conditional.bgCompareInput

end IntermediateCurvature
