module

public import RicciGeometry.Comparison.QuantStratumBlowup
public import RicciGeometry.Comparison.QuantStratumDimAux
public import RicciGeometry.Measure.HausdorffContentLimit

/-!
# Blow-up of a set of positive content density

`exists_compact_blowup`: let `A ⊆ ⋂_{ρ>0} S^k_{η,ρ}(X)` and suppose
`2^{-σ-1} s_j^σ ≤ H^σ_∞(A ∩ B̄_{s_j}(x))` along radii `s_j → 0`. If `(X, s_j⁻¹ d, x) → (C, o)`
(Definition 9.6, along exactly these radii), then there is a compact `K ⊆ Q^∞_η(C)` with
`H^σ_∞(K) ≠ 0`.

Route: the rescaled pieces `K_j` have content `≥ 2^{-σ-1}`
(`hausdorffContent_image_of_edist_eq_mul`); in the realization `Z` of Definition 9.6 their images lie
in one compact set (`exists_isCompact_forall_subset`); `limsetOf` has positive measure
(`hausdorffMeasure_limsetOf_image_ne_zero`) and lies in `Ψ '' closedBall o 1`; `K` is its preimage;
each `y' ∈ K` is a limit of points `y_k ∈ A` (rebase lemma `of_near_base`), so `y' ∈ Q^∞_η(C)` by
`mem_quantStratumInf_of_blowup`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology

universe w

namespace RicciGeometry

open IntermediateCurvature

/-- Content scaling for `Rescaled`. -/
theorem le_hausdorffContent_rescaled {X : Type w} [MetricSpace X] {σ : ℝ} (hσ : 0 ≤ σ) {s : ℝ}
    (hs : 0 < s) {c : ℝ≥0∞} {A : Set X}
    (hd : c * ENNReal.ofReal s ^ σ ≤ hausdorffContent X σ A) :
    c ≤ hausdorffContent (Rescaled s X) σ (toRescaled s '' A) := by
  have hc0 : ENNReal.ofReal s⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 hs)).ne'
  rw [hausdorffContent_image_of_edist_eq_mul hσ hc0 ENNReal.ofReal_ne_top (fun a b ↦ by
    rw [edist_dist, edist_dist, dist_toRescaled hs, ENNReal.ofReal_mul (inv_pos.2 hs).le])]
  calc c = ENNReal.ofReal s⁻¹ ^ σ * (c * ENNReal.ofReal s ^ σ) := by
        rw [mul_left_comm, ← ENNReal.mul_rpow_of_nonneg _ _ hσ,
          ← ENNReal.ofReal_mul (inv_pos.2 hs).le, inv_mul_cancel₀ hs.ne', ENNReal.ofReal_one,
          ENNReal.one_rpow, mul_one]
    _ ≤ _ := mul_le_mul_right hd _

theorem toRescaled_image_subset_closedBall {X : Type w} [MetricSpace X] {s : ℝ} (hs : 0 < s)
    (x : X) (A : Set X) : toRescaled s '' (A ∩ closedBall x s) ⊆ closedBall (toRescaled s x) 1 := by
  rintro _ ⟨y, ⟨-, hy⟩, rfl⟩
  rw [mem_closedBall, dist_toRescaled hs, inv_mul_le_iff₀ hs, mul_one]
  exact mem_closedBall.1 hy

/-- **Blow-up of a set of positive content density.** -/
theorem exists_compact_blowup {X C : Type w} [MetricSpace X] [MetricSpace C] [ProperSpace X]
    [ProperSpace C] (hX : IsGeodesicSpace X) (hC : IsGeodesicSpace C) {k : ℕ} {η : ℝ} {A : Set X}
    (hA : ∀ y ∈ A, ∀ ρ > (0 : ℝ), y ∈ quantStratumAt X k η ρ) {σ : ℝ} (hσ : 0 ≤ σ) {x : X}
    {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (hs0 : Tendsto s atTop (𝓝 0))
    (hd : ∀ j, ENNReal.ofReal ((2 : ℝ) ^ (-σ - 1)) * ENNReal.ofReal (s j) ^ σ ≤
      hausdorffContent X σ (A ∩ closedBall x (s j))) {o : C}
    (hconv : PointedGHConverges (fun j ↦ toRescaled (s j) x) o) :
    ∃ K : Set C, IsCompact K ∧ K ⊆ quantStratumInf C k η ∧ hausdorffContent C σ K ≠ 0 := by
  classical
  obtain ⟨Z, _, hcZ, hsepZ, Ψi, Ψ, hΨi, hΨ, hclause⟩ := hconv
  let _ : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  let _ : MeasurableSpace C := borel C
  have : BorelSpace C := ⟨rfl⟩
  set c0 : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-σ - 1)) with hc0def
  have hc0 : c0 ≠ 0 := (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (by norm_num) _)).ne'
  let Kj : ∀ j, Set (Rescaled (s j) X) := fun j ↦ toRescaled (s j) '' (A ∩ closedBall x (s j))
  let S : ℕ → Set Z := fun j ↦ Ψi j '' Kj j
  have hc : ∀ j, c0 ≤ hausdorffContent (Rescaled (s j) X) σ (Kj j) := fun j ↦
    le_hausdorffContent_rescaled hσ (hs j) (hd j)
  have hKball : ∀ j, Kj j ⊆ closedBall (toRescaled (s j) x) 1 := fun j ↦
    toRescaled_image_subset_closedBall (hs j) x A
  obtain ⟨L, hLc, hL⟩ := exists_isCompact_forall_subset (T := Ψ '' closedBall o 2)
    ((isCompact_closedBall o 2).image hΨ.continuous)
    (B := fun j ↦ Ψi j '' closedBall (toRescaled (s j) x) 1)
    (fun j ↦ (isCompact_closedBall _ _).image (hΨi j).continuous) (fun ε hε ↦ by
      obtain ⟨i₀, hi₀⟩ := hclause (min ε 1) (lt_min hε one_pos) 1 one_pos
      filter_upwards [eventually_ge_atTop i₀] with i hi
      exact (hi₀ i hi).2.1.trans ((cthickening_subset_of_subset _ (image_mono
        (closedBall_subset_closedBall (by linarith [min_le_right ε 1])))).trans
        (cthickening_mono (min_le_left ε 1) _)))
  have hSL : ∀ j, S j ⊆ L := fun j ↦ (image_mono (hKball j)).trans (hL j)
  have hne : μH[σ] (limsetOf S) ≠ 0 :=
    hausdorffMeasure_limsetOf_image_ne_zero hσ hΨi (K := Kj) hLc hSL hc0
      (Frequently.of_forall hc)
  have hsub : limsetOf S ⊆ Ψ '' closedBall o 1 := by
    refine limsetOf_subset_image_closedBall hΨ o 1 fun ε hε ↦ ?_
    obtain ⟨i₀, hi₀⟩ := hclause ε hε 1 one_pos
    filter_upwards [eventually_ge_atTop i₀] with i hi
    exact (image_mono (hKball i)).trans (hi₀ i hi).2.1
  have hsubr : limsetOf S ⊆ range Ψ := hsub.trans (image_subset_range _ _)
  refine ⟨Ψ ⁻¹' limsetOf S, isCompact_preimage_of_isometry hΨ (isCompact_limsetOf hLc hSL) hsubr,
    ?_, fun h0 ↦ hausdorffMeasure_preimage_ne_zero_of_isometry hσ hΨ hsubr hne
      ((hausdorffContent_eq_zero_iff hσ _).1 h0)⟩
  intro y' hy'
  obtain ⟨ψ, hψ, w, hw, ht⟩ := hy'
  have hy : ∀ m, ∃ y ∈ A ∩ closedBall x (s (ψ m)),
      Ψi (ψ m) (toRescaled (s (ψ m)) y) = w m := fun m ↦ by
    obtain ⟨_, ⟨y, hy, rfl⟩, hyw⟩ := hw m
    exact ⟨y, hy, hyw⟩
  choose yk hyk hykw using hy
  have hb : Tendsto (fun m ↦ dist (Ψi (ψ m) (toRescaled (s (ψ m)) (yk m))) (Ψ y')) atTop
      (𝓝 0) := by
    simp only [hykw]
    exact tendsto_iff_dist_tendsto_zero.1 ht
  have hclause' : ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
      dist (Ψi (ψ i) (toRescaled (s (ψ i)) x)) (Ψ o) ≤ ε ∧
      Ψi (ψ i) '' closedBall (toRescaled (s (ψ i)) x) R ⊆
        cthickening ε (Ψ '' closedBall o (R + ε)) ∧
      Ψ '' closedBall o R ⊆
        cthickening ε (Ψi (ψ i) '' closedBall (toRescaled (s (ψ i)) x) (R + ε)) := by
    intro ε hε R hR
    obtain ⟨i₀, hi₀⟩ := hclause ε hε R hR
    exact ⟨i₀, fun i hi ↦ hi₀ _ (hi.trans (hψ.id_le i))⟩
  have hconvb := PointedGHCloseConverges.of_near_base
    (A := fun m ↦ Rescaled (s (ψ m)) X) (Ψi := fun m ↦ Ψi (ψ m))
    (a := fun m ↦ toRescaled (s (ψ m)) x) (fun m ↦ hΨi _) hΨ hclause' hb
  exact mem_quantStratumInf_of_blowup' hX.hasApproxSegments hC.hasApproxSegments
    (r := fun m ↦ s (ψ m)) (fun m ↦ hs _) (hs0.comp hψ.tendsto_atTop) (y := yk)
    (fun m ↦ mem_iInter₂.2 fun ρ hρ ↦ hA _ (hyk m).1 ρ hρ) hconvb

end RicciGeometry
