module

public import RicciGeometry.Comparison.Corollary1621CollapsedAux
public import RicciGeometry.Comparison.CollapsedRicciLimit
public import RicciGeometry.Comparison.CollapsedFlat
public import RicciGeometry.Comparison.CollapsedNotEuclidean
public import RicciGeometry.Comparison.ExtensionNull
public import RicciGeometry.Comparison.RicciLimitPacking
public import RicciGeometry.Measure.HausdorffContentDensity
public import RicciGeometry.Splitting.FlatSplit
public import RicciGeometry.GromovHausdorff.LimitProduct
public import RicciGeometry.GromovHausdorff.ProductLine

/-!
# Corollary 16.21(b): the induction on the dimension of the flat factor

Fix `n ≥ 2` and `s > n - 1`.

* `FlatFactorInv n k s`: `(C, o)` is a collapsed Ricci limit with `C ≃ᵢ 𝔼 k × W` (`ℓ²`, `W` proper
  geodesic) and `H^s_∞(C) ≠ 0`;
* `FlatFactorInv.zero`, `FlatFactorInv.succ` (`k + 1 ≤ n`), `FlatFactorInv.false` (`k = n`);
* `hausdorffMeasure_eq_zero_of_isCollapsedRicciLimit`: a collapsed Ricci limit of `n`-manifolds
  (`n ≥ 2`) has `μH[s] X = 0` for `s > n - 1`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology

universe u w

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **The invariant of the induction**: a collapsed Ricci limit `(C, o)` of
`n`-manifolds with `C ≃ᵢ 𝔼 k × W` (`ℓ²`, `W` proper geodesic) and `H^s_∞(C) ≠ 0`. -/
def FlatFactorInv (n k : ℕ) (s : ℝ) : Prop :=
  ∃ (C : Type w) (_ : MetricSpace C) (_ : ProperSpace C) (o : C),
    IsCollapsedRicciLimit.{u, w} n C o ∧
    ∃ (W : Type w) (_ : MetricSpace W) (_ : ProperSpace W), IsGeodesicSpace W ∧
      Nonempty (C ≃ᵢ WithLp 2 ((𝔼 k) × W)) ∧ hausdorffContent C s (univ : Set C) ≠ 0

/-- Base of the induction: `k = 0`. -/
theorem FlatFactorInv.zero {n : ℕ} {s : ℝ} {X : Type w} [MetricSpace X] [ProperSpace X] {x : X}
    [MeasurableSpace X] [BorelSpace X] (hs : 0 ≤ s) (h : IsCollapsedRicciLimit.{u, w} n X x)
    (hne : μH[s] (univ : Set X) ≠ 0) : FlatFactorInv.{u, w} n 0 s :=
  ⟨X, inferInstance, inferInstance, x, h, X, inferInstance, inferInstance, h.isGeodesicSpace,
    ⟨isometryEquivWithLpZero X⟩, fun h0 ↦ hne ((hausdorffContent_eq_zero_iff hs _).1 h0)⟩

/-- **Induction step.** -/
theorem FlatFactorInv.succ {n k : ℕ} (hn : 2 ≤ n) (hk : k + 1 ≤ n) {s : ℝ}
    (hs : (n : ℝ) - 1 < s) (h : FlatFactorInv.{u, w} n k s) : FlatFactorInv.{u, w} n (k + 1) s := by
  classical
  obtain ⟨C, _, _, o, hcol, W, _, _, hW, ⟨e⟩, hne⟩ := h
  let _ : MeasurableSpace C := borel C
  have : BorelSpace C := ⟨rfl⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : 0 ≤ s := by linarith
  have hks : (k : ℝ) < s := by
    have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    linarith
  have hCg : IsGeodesicSpace C := hcol.isGeodesicSpace
  set w₀ : W := (e o).snd with hw₀
  set p₀ : C := e.symm (WithLp.toLp 2 (0, w₀)) with hp₀
  have hep : (e p₀).snd = w₀ := by simp [hp₀]
  -- step 1: the set of approximately extendable points off the fibre
  set G : Set C := {z | IsApproxExtendable p₀ z ∧ (e z).snd ≠ w₀} with hG
  have hGne : μH[s] G ≠ 0 := by
    intro hG0
    have hnull := hausdorffMeasure_nonApproxExtendable_eq_zero n hn hs p₀
      (hcol.toIsRicciLimit.recenter p₀)
    have hfib := hausdorffMeasure_fibre_eq_zero e w₀ hks
    have hsub : (univ : Set C) ⊆ (G ∪ {z : C | z ≠ p₀ ∧ ¬ IsApproxExtendable p₀ z}) ∪
        {z : C | (e z).snd = w₀} := by
      intro z _
      by_cases h1 : (e z).snd = w₀
      · exact Or.inr h1
      · refine Or.inl ?_
        by_cases h2 : IsApproxExtendable p₀ z
        · exact Or.inl ⟨h2, h1⟩
        · exact Or.inr ⟨fun hz ↦ h1 (by rw [hz, hep]), h2⟩
    have h0 : μH[s] (univ : Set C) = 0 := by
      refine measure_mono_null hsub ?_
      exact (measure_union_null (measure_union_null hG0 hnull) hfib)
    exact hne (le_antisymm ((hausdorffContent_le_hausdorffMeasure s _).trans h0.le) bot_le)
  -- step 2: a density point
  obtain ⟨y, hyG, ρ, hρ0, hρlim, hρ⟩ := exists_content_density hs0
    (TopologicalSpace.IsSeparable.of_separableSpace G) hGne
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hρlim.eventually (ge_mem_nhds (zero_lt_one : (0 : ℝ) < 1)))
  set ρ' : ℕ → ℝ := fun j ↦ ρ (j + N) with hρ'
  have hρ'0 : ∀ j, 0 < ρ' j := fun j ↦ hρ0 _
  have hρ'1 : ∀ j, ρ' j ≤ 1 := fun j ↦ hN _ (by omega)
  have hρ'lim : Tendsto ρ' atTop (𝓝 0) := hρlim.comp (tendsto_add_atTop_nat N)
  -- step 3: a tangent cone
  obtain ⟨φ, hφ, C', _, _, o', hC'g, hconv⟩ :=
    hcol.toIsRicciLimit.exists_tangentCone_along (by omega) y hρ'0 hρ'1
  have hs'0 : ∀ j, 0 < ρ' (φ j) := fun j ↦ hρ'0 _
  have hs'lim : Tendsto (fun j ↦ ρ' (φ j)) atTop (𝓝 0) := hρ'lim.comp hφ.tendsto_atTop
  have hT : IsTangentCone C y C' o' := isTangentCone_of_along hρ'0 hρ'lim hφ hconv
  have hcol' : IsCollapsedRicciLimit.{u, w} n C' o' := hcol.tangentCone (by omega) hT
  have hcont : hausdorffContent C' s (univ : Set C') ≠ 0 := by
    refine hausdorffContent_univ_ne_zero_of_blowup (A := G) (x := y) hs0
      (s := fun j ↦ ρ' (φ j)) hs'0 (fun j ↦ ?_) hconv
    have := hρ (φ j + N)
    rwa [Metric.closedEBall_ofReal (hρ0 _).le] at this
  -- step 4: flat in the tangent cone
  obtain ⟨ι, hι, hι0⟩ := exists_flat_of_isApproxExtendable hCg e w₀ hyG.1 hyG.2 hs'0 hs'lim hconv
  -- step 5: splitting
  obtain ⟨M, _, _, _, _, _, _, _, _, _, hRic, p, -, hconvC⟩ := id hcol
  obtain ⟨W', _, hP, hg, e', -, -⟩ :=
    exists_isometryEquiv_withLp_of_isometry hn hk hRic hconvC hT hι hι0
  exact ⟨C', inferInstance, inferInstance, o', hcol', W', inferInstance, hP, hg, ⟨e'⟩, hcont⟩

/-- `P(n)` is impossible. -/
theorem FlatFactorInv.false {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (h : FlatFactorInv.{u, w} n n s) :
    False := by
  classical
  obtain ⟨C, _, _, o, hcol, W, _, _, hW, ⟨e⟩, -⟩ := h
  by_cases hW2 : ∃ w w' : W, w ≠ w'
  · obtain ⟨w, w', hww⟩ := hW2
    have := hcol.toIsRicciLimit.succ_le_of_isometryEquiv_withLp (by omega) hW e hww
    omega
  · push Not at hW2
    have : Subsingleton W := ⟨fun a b ↦ hW2 a b⟩
    have : Nonempty W := ⟨(e o).snd⟩
    exact hcol.not_isometryEquiv_euclidean (by omega) (e.trans (isometryEquiv_withLp_subsingleton n))

/-- **Main internal theorem.** A collapsed Ricci limit of `n`-manifolds (`n ≥ 2`) has vanishing
`s`-dimensional Hausdorff measure for `s > n - 1`. -/
theorem hausdorffMeasure_eq_zero_of_isCollapsedRicciLimit {n : ℕ} (hn : 2 ≤ n)
    {X : Type w} [MetricSpace X] [ProperSpace X] {x : X} (h : IsCollapsedRicciLimit.{u, w} n X x)
    [MeasurableSpace X] [BorelSpace X] {s : ℝ} (hs : (n : ℝ) - 1 < s) :
    μH[s] (univ : Set X) = 0 := by
  by_contra hne
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have key : ∀ k, k ≤ n → FlatFactorInv.{u, w} n k s := by
    intro k
    induction k with
    | zero => exact fun _ ↦ FlatFactorInv.zero (by linarith) h hne
    | succ k ih => exact fun hk ↦ (ih (by omega)).succ hn hk hs
  exact (key n le_rfl).false hn

end RicciGeometry
