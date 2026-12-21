module

public import RicciGeometry.Comparison.QuantStratumDimBlowup
public import RicciGeometry.Comparison.QuantStratumDimFlat
public import RicciGeometry.Splitting.FlatSplit
public import RicciGeometry.Measure.HausdorffContentDensity

/-!
# Dimension of the quantitative strata, `2 ≤ n` (Remark 16.10)

Federer dimension reduction.

* `DimInv n k σ η j` — the induction invariant `P(j)`;
* `dimInv_zero` — `P(0)` (density point of `Q_η(X)`, tangent cone along the density radii);
* `dimInv_succ` — `P(j) → P(j + 1)` for `j + 1 ≤ n`, `j < σ` (spine of measure zero, density point off
  the spine, flat blow-up, splitting);
* `dimH_quantStratumInter_le` — `dim_H ⋂_{r>0} S^k_{η,r}(X) ≤ k` for `k + 1 ≤ n`, `2 ≤ n`;
* `dimH_quantStratum_le_of_two_le` — `dim_H S^k ≤ k` for `2 ≤ n` and all `k`;
* `quantStratumDimStatement_of_le_one` — glue to `QuantStratumDimStatement`, given the `n ≤ 1`
  branch.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter Manifold
open scoped ENNReal NNReal Topology Manifold ContDiff

universe u w

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **The invariant `P(j)`** of the Federer induction: a noncollapsed Ricci limit `(C, o)` which is a
metric cone with tip `o`, splits `ℝʲ × W` with `o ↦ (0, w₀)`, and carries a compact `K ⊆ Q^∞_η(C)` of
nonzero `σ`-dimensional Hausdorff content. -/
def DimInv (n k : ℕ) (σ η : ℝ) (j : ℕ) : Prop :=
  ∃ (C : Type w) (_ : MetricSpace C) (_ : ProperSpace C) (o : C), IsNCRicciLimit.{u, w} n C o ∧
    (∃ (W : Type w) (_ : MetricSpace W) (e : C ≃ᵢ WithLp 2 ((𝔼 j) × W)) (w₀ : W),
      e o = WithLp.toLp 2 (0, w₀)) ∧
    (∃ (Z : Type w) (_ : MetricSpace Z) (ψ : C ≃ᵢ MetricCone Z), ψ o = MetricCone.tip) ∧
    ∃ K : Set C, IsCompact K ∧ K ⊆ quantStratumInf C k η ∧ hausdorffContent C σ K ≠ 0

section Helpers

theorem closedEBall_ofReal_eq {X : Type*} [PseudoMetricSpace X] (x : X) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    closedEBall x (ENNReal.ofReal ρ) = closedBall x ρ := by
  ext y
  simp [Metric.mem_closedEBall, edist_le_ofReal hρ]

theorem exists_density_radii {X : Type*} [MetricSpace X] [ProperSpace X] {σ : ℝ} (hσ : 0 ≤ σ)
    {A : Set X} (hA : TopologicalSpace.IsSeparable A) (h : hausdorffContent X σ A ≠ 0) :
    ∃ x ∈ A, ∃ s : ℕ → ℝ, (∀ j, 0 < s j) ∧ (∀ j, s j ≤ 1) ∧ Tendsto s atTop (𝓝 0) ∧ ∀ j,
      ENNReal.ofReal ((2 : ℝ) ^ (-σ - 1)) * ENNReal.ofReal (s j) ^ σ ≤
        hausdorffContent X σ (A ∩ closedBall x (s j)) := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  obtain ⟨x, hx, ρ, hρ, hρ0, hd⟩ := exists_content_density hσ hA
    (fun h0 ↦ h ((hausdorffContent_eq_zero_iff hσ A).2 h0))
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hρ0.eventually (ge_mem_nhds (zero_lt_one : (0 : ℝ) < 1)))
  refine ⟨x, hx, fun j ↦ ρ (j + J), fun j ↦ hρ _, fun j ↦ hJ _ (by omega),
    hρ0.comp (tendsto_add_atTop_nat J), fun j ↦ ?_⟩
  have := hd (j + J)
  rwa [closedEBall_ofReal_eq _ (hρ _).le] at this

theorem content_eq_zero_of_dimH_lt {X : Type*} [MetricSpace X] {σ : ℝ} (hσ : 0 ≤ σ) {S : Set X}
    (h : dimH S < ENNReal.ofReal σ) : hausdorffContent X σ S = 0 := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  rw [hausdorffContent_eq_zero_iff hσ]
  have h0 := hausdorffMeasure_of_dimH_lt (d := σ.toNNReal) h
  rwa [Real.coe_toNNReal σ hσ] at h0

end Helpers

/-! ### `P(0)` -/

theorem dimInv_zero {n : ℕ} (hn : 1 ≤ n) {X : Type w} [MetricSpace X] [ProperSpace X] {x : X}
    (h : IsNCRicciLimit.{u, w} n X x) {k : ℕ} {σ η : ℝ} (hσ : 0 ≤ σ)
    (hne : hausdorffContent X σ (⋂ ρ > (0 : ℝ), quantStratumAt X k η ρ) ≠ 0) :
    DimInv.{u, w} n k σ η 0 := by
  have hA : ∀ y ∈ (⋂ ρ > (0 : ℝ), quantStratumAt X k η ρ), ∀ ρ > (0 : ℝ),
      y ∈ quantStratumAt X k η ρ := fun y hy ρ hρ ↦ mem_iInter₂.1 hy ρ hρ
  obtain ⟨x', -, s, hs, hs1, hs0, hd⟩ := exists_density_radii hσ
    (TopologicalSpace.IsSeparable.of_separableSpace _) hne
  obtain ⟨C, _, _, o, hCg, φ, hφ, hconv⟩ := h.exists_blowup_subseq hn x' hs hs1
  have hT : IsTangentCone X x' C o := ⟨s, hs, hs0, φ, hφ, hconv⟩
  obtain ⟨K, hKc, hK, hKne⟩ := exists_compact_blowup h.isGeodesicSpace hCg hA hσ
    (s := fun j ↦ s (φ j)) (fun j ↦ hs _) (hs0.comp hφ.tendsto_atTop) (fun j ↦ hd _) hconv
  obtain ⟨Z, _, -, ψ, hψ⟩ := h.isMetricCone hT
  exact ⟨C, inferInstance, inferInstance, o, h.tangentCone hn hT,
    ⟨C, inferInstance, isometryEquivWithLpZero C, o, rfl⟩, ⟨Z, inferInstance, ψ, hψ⟩,
    K, hKc, hK, hKne⟩

/-! ### `P(j) → P(j + 1)` -/

theorem dimInv_succ {n : ℕ} (hn : 2 ≤ n) {k j : ℕ} {σ η : ℝ} (hσ : 0 ≤ σ) (hjσ : (j : ℝ) < σ)
    (hj : j + 1 ≤ n) (hP : DimInv.{u, w} n k σ η j) : DimInv.{u, w} n k σ η (j + 1) := by
  obtain ⟨C, _, _, o, hNC, ⟨W, _, e, w₀, he⟩, ⟨Z, _, ψ, hψ⟩, K, hKc, hK, hKne⟩ := hP
  have hn1 : 1 ≤ n := by omega
  set spine : Set C := {y | (e y).snd = w₀} with hspine
  -- the spine has dimension `j`
  have hspine0 : hausdorffContent C σ spine = 0 := by
    refine content_eq_zero_of_dimH_lt hσ ?_
    let ι0 : (𝔼 j) → C := fun u ↦ e.symm (WithLp.toLp 2 (u, w₀))
    have hι : Isometry ι0 := Isometry.of_dist_eq fun u v ↦ by
      simp only [ι0, e.symm.dist_eq]
      exact dist_toLp_same_snd _ _ _
    have hsp : spine = ι0 '' univ := by
      ext y
      simp only [hspine, mem_ofPred_eq, mem_image, mem_univ, true_and, ι0]
      constructor
      · intro hy
        refine ⟨(e y).fst, e.injective ?_⟩
        simp only [IsometryEquiv.apply_symm_apply]
        exact WithLp.ofLp_injective 2 (Prod.ext rfl hy.symm)
      · rintro ⟨u, rfl⟩
        simp
    rw [hsp, hι.dimH_image, Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]
    exact ENNReal.natCast_lt_ofReal.2 hjσ
  have hne : hausdorffContent C σ (K \ spine) ≠ 0 := by
    intro h0
    refine hKne (le_antisymm ?_ bot_le)
    calc hausdorffContent C σ K ≤ hausdorffContent C σ ((K \ spine) ∪ spine) :=
          measure_mono (fun y hy ↦ by by_cases hs : y ∈ spine <;> simp [hs, hy])
      _ ≤ hausdorffContent C σ (K \ spine) + hausdorffContent C σ spine := measure_union_le _ _
      _ = 0 := by rw [h0, hspine0, add_zero]
  obtain ⟨y, hy, s, hs, hs1, hs0, hd⟩ := exists_density_radii hσ (hKc.isSeparable.mono sdiff_subset) hne
  obtain ⟨C', _, _, o', hC'g, φ, hφ, hconv⟩ := hNC.exists_blowup_subseq hn1 y hs hs1
  have hT : IsTangentCone C y C' o' := ⟨s, hs, hs0, φ, hφ, hconv⟩
  have hyW : (e y).snd ≠ w₀ := hy.2
  obtain ⟨g, hg, hg0⟩ := exists_isometry_of_flat_blowup e he ψ hψ hyW
    (fun j ↦ hs (φ j)) (hs0.comp hφ.tendsto_atTop) hconv
  obtain ⟨W', _, -, -, e', w₀', he'⟩ :=
    hNC.exists_isometryEquiv_withLp_of_isometry hn hj hT hg hg0
  obtain ⟨Z', _, -, ψ', hψ'⟩ := hNC.isMetricCone hT
  obtain ⟨K', hK'c, hK', hK'ne⟩ := exists_compact_blowup hNC.isGeodesicSpace hC'g
    (A := K \ spine) (fun y hy ρ hρ ↦ quantStratumInf_subset_quantStratumAt ρ (hK hy.1)) hσ
    (s := fun j ↦ s (φ j)) (fun j ↦ hs _) (hs0.comp hφ.tendsto_atTop) (fun j ↦ hd _) hconv
  exact ⟨C', inferInstance, inferInstance, o', hNC.tangentCone hn1 hT,
    ⟨W', inferInstance, e', w₀', he'⟩, ⟨Z', inferInstance, ψ', hψ'⟩, K', hK'c, hK', hK'ne⟩

/-! ### The dimension bound -/

/-- **Federer dimension reduction**: `dim_H ⋂_{r>0} S^k_{η,r}(X) ≤ k` for `k + 1 ≤ n`, `2 ≤ n`. -/
theorem dimH_quantStratumInter_le {n : ℕ} (hn : 2 ≤ n) {X : Type w} [MetricSpace X]
    [ProperSpace X] {x : X} (h : IsNCRicciLimit.{u, w} n X x) {k : ℕ} (hk : k + 1 ≤ n) {η : ℝ}
    (hη : 0 < η) : dimH (⋂ ρ > (0 : ℝ), quantStratumAt X k η ρ) ≤ k := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨σ, hkσ, hσd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
  have hkσ' : (k : ℝ) < σ := by exact_mod_cast hkσ
  have hσ0 : (0 : ℝ) ≤ σ := σ.coe_nonneg
  have hne : hausdorffContent X σ (⋂ ρ > (0 : ℝ), quantStratumAt X k η ρ) ≠ 0 := by
    let _ : MeasurableSpace X := borel X
    have : BorelSpace X := ⟨rfl⟩
    rw [Ne, hausdorffContent_eq_zero_iff hσ0]
    rw [hausdorffMeasure_of_lt_dimH hσd]
    exact ENNReal.top_ne_zero
  have hind : ∀ j, j ≤ k + 1 → DimInv.{u, w} n k σ η j := by
    intro j
    induction j with
    | zero => exact fun _ ↦ dimInv_zero (by omega) h hσ0 hne
    | succ j ih =>
      intro hj
      refine dimInv_succ hn hσ0 ?_ (by omega) (ih (by omega))
      have : (j : ℝ) ≤ k := by exact_mod_cast (by omega : j ≤ k)
      linarith
  obtain ⟨C, _, _, o, -, ⟨W, _, e, w₀, -⟩, -, K, -, hK, hKne⟩ := hind (k + 1) le_rfl
  rw [quantStratumInf_eq_empty_of_isometryEquiv hη e, subset_empty_iff] at hK
  exact hKne (by rw [hK]; exact measure_empty)

/-- **Remark 16.10, `2 ≤ n`**: `dim_H S^k ≤ k` for a noncollapsed Ricci limit with `n ≥ 2`. -/
theorem dimH_quantStratum_le_of_two_le {n : ℕ} (hn : 2 ≤ n) {X : Type w} [MetricSpace X]
    [ProperSpace X] {x : X} (h : IsNCRicciLimit.{u, w} n X x) (k : ℕ) :
    dimH (quantStratum X k) ≤ k := by
  by_cases hk : k + 1 ≤ n
  · rw [quantStratum_eq_iUnion_nat, dimH_iUnion]
    refine iSup_le fun m ↦ ?_
    exact dimH_quantStratumInter_le hn h hk (by positivity)
  · refine (dimH_mono (subset_univ _)).trans ((h.dimH_le (by omega)).trans ?_)
    exact_mod_cast (by omega : n ≤ k)

/-- Glue to `QuantStratumDimStatement`: it follows from `dimH_quantStratum_le_of_two_le` and the
`n ≤ 1` branch. -/
theorem quantStratumDimStatement_of_le_one
    (hlow : ∀ {n : ℕ} {X : Type w} [MetricSpace X] [ProperSpace X] {x : X}, n ≤ 1 →
      IsNCRicciLimit.{u, w} n X x → ∀ k : ℕ, dimH (quantStratum X k) ≤ k) :
    QuantStratumDimStatement.{u, w} := by
  intro n M _ _ _ _ _ _ _ _ _ hRic p hv X _ _ x hconv k
  have h : IsNCRicciLimit.{u, w} n X x :=
    ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, hRic, p, hv, hconv⟩
  by_cases hn : 2 ≤ n
  · exact dimH_quantStratum_le_of_two_le hn h k
  · exact hlow (by omega) h k

end RicciGeometry
