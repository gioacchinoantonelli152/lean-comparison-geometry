module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Second-order autonomous ODEs: local existence and uniqueness

For `F : E × E → E` that is `C¹` at `(y₀, v₀)`, the equation `c'' = F (c, c')` with
`c t₀ = y₀`, `c' t₀ = v₀` has a solution on an open interval around `t₀`
(`exists_secondOrder_solution`), and two solutions with the same initial data at `t₀` agree near
`t₀` (`secondOrder_eventuallyEq`). Both are reductions to Mathlib's Picard–Lindelöf theorem for the
first-order system `(c, c')' = (c', F (c, c'))` on `E × E`.

A solution is recorded as a pair `(c, c')` with `HasDerivAt c (c' t) t` and
`HasDerivAt c' (F (c t, c' t)) t`.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The first-order vector field on `E × E` attached to the second-order equation `c'' = F(c,c')`. -/
def secondOrderField (F : E × E → E) (p : E × E) : E × E := (p.2, F p)

omit [CompleteSpace E] in
lemma contDiffAt_secondOrderField {F : E × E → E} {p : E × E} (hF : ContDiffAt ℝ 1 F p) :
    ContDiffAt ℝ 1 (secondOrderField F) p :=
  contDiffAt_snd.prodMk hF

omit [CompleteSpace E] in
/-- Components of a solution of the first-order system. -/
lemma hasDerivAt_fst_snd_of_secondOrderField {F : E × E → E} {α : ℝ → E × E} {t : ℝ}
    (h : HasDerivAt α (secondOrderField F (α t)) t) :
    HasDerivAt (fun s ↦ (α s).1) (α t).2 t ∧ HasDerivAt (fun s ↦ (α s).2) (F (α t)) t := by
  refine ⟨?_, ?_⟩
  · simpa [secondOrderField, Function.comp_def] using
      ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t h)
  · simpa [secondOrderField, Function.comp_def] using
      ((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t h)

/-- **Local existence** for `c'' = F(c, c')`. -/
theorem exists_secondOrder_solution {F : E × E → E} {y₀ v₀ : E}
    (hF : ContDiffAt ℝ 1 F (y₀, v₀)) (t₀ : ℝ) :
    ∃ ε > (0 : ℝ), ∃ c c' : ℝ → E, c t₀ = y₀ ∧ c' t₀ = v₀ ∧
      ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), HasDerivAt c (c' t) t ∧ HasDerivAt c' (F (c t, c' t)) t := by
  obtain ⟨α, hα0, ε, hε, hα⟩ :=
    (contDiffAt_secondOrderField hF).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀
      t₀
  refine ⟨ε, hε, fun s ↦ (α s).1, fun s ↦ (α s).2, by simp [hα0], by simp [hα0], fun t ht ↦ ?_⟩
  exact hasDerivAt_fst_snd_of_secondOrderField (hα t ht)

omit [CompleteSpace E] in
/-- **Local uniqueness** for `c'' = F(c, c')`: two solutions near `t₀` with the same position and
velocity at `t₀` agree (with their velocities) on a neighbourhood of `t₀`. -/
theorem secondOrder_eventuallyEq {F : E × E → E} {t₀ : ℝ} {c₁ c₁' c₂ c₂' : ℝ → E}
    (hF : ContDiffAt ℝ 1 F (c₁ t₀, c₁' t₀))
    (h₁ : ∀ᶠ t in 𝓝 t₀, HasDerivAt c₁ (c₁' t) t ∧ HasDerivAt c₁' (F (c₁ t, c₁' t)) t)
    (h₂ : ∀ᶠ t in 𝓝 t₀, HasDerivAt c₂ (c₂' t) t ∧ HasDerivAt c₂' (F (c₂ t, c₂' t)) t)
    (h0 : c₁ t₀ = c₂ t₀) (h0' : c₁' t₀ = c₂' t₀) :
    c₁ =ᶠ[𝓝 t₀] c₂ ∧ c₁' =ᶠ[𝓝 t₀] c₂' := by
  obtain ⟨K, s, hs, hlip⟩ := (contDiffAt_secondOrderField hF).exists_lipschitzOnWith
  set α₁ : ℝ → E × E := fun t ↦ (c₁ t, c₁' t)
  set α₂ : ℝ → E × E := fun t ↦ (c₂ t, c₂' t)
  have hder : ∀ {c c' : ℝ → E} {t : ℝ}, HasDerivAt c (c' t) t →
      HasDerivAt c' (F (c t, c' t)) t →
      HasDerivAt (fun s ↦ (c s, c' s)) (secondOrderField F (c t, c' t)) t :=
    fun h h' ↦ h.prodMk h'
  have hcont : ∀ {c c' : ℝ → E},
      (∀ᶠ t in 𝓝 t₀, HasDerivAt c (c' t) t ∧ HasDerivAt c' (F (c t, c' t)) t) →
      ContinuousAt (fun s ↦ (c s, c' s)) t₀ := fun h ↦
    (hder h.self_of_nhds.1 h.self_of_nhds.2).continuousAt
  have hmem₁ : ∀ᶠ t in 𝓝 t₀, α₁ t ∈ s := (hcont h₁).preimage_mem_nhds hs
  have hmem₂ : ∀ᶠ t in 𝓝 t₀, α₂ t ∈ s := (hcont h₂).preimage_mem_nhds (by
    simpa [α₂, ← h0, ← h0'] using hs)
  have heq : α₁ =ᶠ[𝓝 t₀] α₂ := by
    refine ODE_solution_unique_of_eventually (v := fun _ ↦ secondOrderField F)
      (s := fun _ ↦ s) (K := K) (.of_forall fun _ ↦ hlip) ?_ ?_ (by simp [α₁, α₂, h0, h0'])
    · filter_upwards [h₁, hmem₁] with t ht hm
      exact ⟨hder ht.1 ht.2, hm⟩
    · filter_upwards [h₂, hmem₂] with t ht hm
      exact ⟨hder ht.1 ht.2, hm⟩
  exact ⟨heq.mono fun t ht ↦ congrArg Prod.fst ht, heq.mono fun t ht ↦ congrArg Prod.snd ht⟩

end IntermediateCurvature
