module

public import RicciGeometry.Topology.SardLinear
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Sard: the flat stratum

For `f` of class `C^∞` on an open set `S` (only `C³` is used), on the *flat set*
`{x ∈ S | Df(x) = 0 ∧ D²f(x) = 0}` the map `f` is locally Hölder of exponent `3`
(Taylor estimate by three mean-value inequalities), so its image has Hausdorff dimension at most
`dim E / 3`. If `dim E = n + 1` and `dim F = n ≥ 1`, then `(n+1)/3 < n` and the image is null for
every additive Haar measure on `F` (`measure_image_flat_eq_zero`).
-/

@[expose] public section

namespace RicciGeometry

open Set MeasureTheory Filter Metric Module
open scoped Topology ENNReal NNReal ContDiff

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- One step of the Taylor estimate: a derivative bound `‖Dg(z)‖ ≤ M‖z - x‖ᵏ` on a convex set
gives `‖g z - g x‖ ≤ M‖z - x‖ᵏ⁺¹`. -/
theorem norm_sub_le_pow_succ_of_norm_fderiv_le {s : Set E} (hs : Convex ℝ s) {x : E}
    (hx : x ∈ s) {g : E → G} (hg : ∀ z ∈ s, DifferentiableAt ℝ g z) {M : ℝ} (hM : 0 ≤ M)
    {k : ℕ} (hb : ∀ z ∈ s, ‖fderiv ℝ g z‖ ≤ M * ‖z - x‖ ^ k) :
    ∀ z ∈ s, ‖g z - g x‖ ≤ M * ‖z - x‖ ^ (k + 1) := by
  intro z hz
  have hseg : segment ℝ x z ⊆ s := hs.segment_subset hx hz
  have key := (convex_segment x z).norm_image_sub_le_of_norm_fderiv_le (f := g)
    (C := M * ‖z - x‖ ^ k) (fun w hw => hg w (hseg hw))
    (fun w hw => (hb w (hseg hw)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_of_mem_segment hw) k) hM))
    (left_mem_segment ℝ x z) (right_mem_segment ℝ x z)
  calc ‖g z - g x‖ ≤ M * ‖z - x‖ ^ k * ‖z - x‖ := key
    _ = M * ‖z - x‖ ^ (k + 1) := by ring

/-- A `C^∞` map (only three derivatives are used) is locally `3`-Hölder on its flat set `{Df = 0, D²f = 0}`. -/
theorem exists_holderOnWith_three_flat {f : E → G} {S : Set E} (hS : IsOpen S)
    (hf : ContDiffOn ℝ ∞ f S) {x₀ : E} (hx₀ : x₀ ∈ S) :
    ∃ C : ℝ≥0, ∃ t ∈ 𝓝[{x ∈ S | fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x = 0}] x₀,
      HolderOnWith C 3 f t := by
  set A := {x ∈ S | fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x = 0}
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] G) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] G) := inferInstance
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ f) S :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hS).1 hf).2
  have h2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ f)) S :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hS).1 h1).2
  have h3 : ContinuousOn (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) S :=
    h2.continuousOn_fderiv_of_isOpen hS (by exact_mod_cast le_top)
  set M : ℝ := ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x₀‖ + 1
  have hM : 0 ≤ M := by positivity
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousAt_iff.1 (h3.continuousAt (hS.mem_nhds hx₀)) 1
    one_pos
  obtain ⟨ε, hε, hεS⟩ := Metric.isOpen_iff.1 hS x₀ hx₀
  set r := min δ ε
  have hrS : ball x₀ r ⊆ S := (ball_subset_ball (min_le_right _ _)).trans hεS
  have hbound : ∀ z ∈ ball x₀ r, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ ≤ M := by
    intro z hz
    have hz' : dist z x₀ < δ := lt_of_lt_of_le hz (min_le_left _ _)
    have := hδb hz'
    rw [dist_eq_norm] at this
    have h := norm_le_insert' (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x₀)
    simp only [M]
    linarith
  have hd0 : ∀ z ∈ ball x₀ r, DifferentiableAt ℝ f z := fun z hz =>
    (hf.contDiffAt (hS.mem_nhds (hrS hz))).differentiableAt (by simp)
  have hd1 : ∀ z ∈ ball x₀ r, DifferentiableAt ℝ (fderiv ℝ f) z := fun z hz =>
    (h1.contDiffAt (hS.mem_nhds (hrS hz))).differentiableAt (by simp)
  have hd2 : ∀ z ∈ ball x₀ r, DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) z := fun z hz =>
    (h2.contDiffAt (hS.mem_nhds (hrS hz))).differentiableAt (by simp)
  have taylor : ∀ x ∈ A ∩ ball x₀ r, ∀ y ∈ ball x₀ r, ‖f y - f x‖ ≤ M * ‖y - x‖ ^ 3 := by
    rintro x ⟨⟨-, hx1, hx2⟩, hxB⟩
    have s2 := norm_sub_le_pow_succ_of_norm_fderiv_le (convex_ball x₀ r) hxB hd2 hM (k := 0)
      (fun z hz => by simpa using hbound z hz)
    have s1 := norm_sub_le_pow_succ_of_norm_fderiv_le (convex_ball x₀ r) hxB hd1 hM (k := 1)
      (fun z hz => by simpa [hx2] using s2 z hz)
    exact norm_sub_le_pow_succ_of_norm_fderiv_le (convex_ball x₀ r) hxB hd0 hM (k := 2)
      (fun z hz => by simpa [hx1] using s1 z hz)
  refine ⟨M.toNNReal, A ∩ ball x₀ r, inter_mem_nhdsWithin A (ball_mem_nhds x₀
    (lt_min hδ hε)), ?_⟩
  intro x hx y hy
  have hT := taylor x hx y hy.2
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, norm_sub_rev (f x)]
  have h3r : ((3 : ℝ≥0) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  rw [h3r, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_natCast,
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hM, ← ENNReal.ofReal_mul hM]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [norm_sub_rev x y]
  exact hT

/-- **Flat stratum of Sard.** If `dim E = n + 1`, `dim F = n ≥ 1` and `f` is `C^∞` on an open
set `S` (only three derivatives are used), the image of the flat set `{x ∈ S | Df(x) = 0 ∧ D²f(x) = 0}` is null. -/
theorem measure_image_flat_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [μ.IsAddHaarMeasure] {n : ℕ} (hn : 1 ≤ n) (hE : finrank ℝ E = n + 1)
    (hF : finrank ℝ F = n) {f : E → F} {S : Set E} (hS : IsOpen S)
    (hf : ContDiffOn ℝ ∞ f S) :
    μ (f '' {x ∈ S | fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x = 0}) = 0 := by
  apply measure_eq_zero_of_dimH_lt_finrank
  set A := {x ∈ S | fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x = 0}
  have hA : dimH A ≤ (n + 1 : ℕ) := by
    calc dimH A ≤ dimH (univ : Set E) := dimH_mono (subset_univ _)
      _ = (n + 1 : ℕ) := by rw [Real.dimH_univ_eq_finrank, hE]
  calc dimH (f '' A) ≤ dimH A / ((3 : ℝ≥0) : ℝ≥0∞) :=
        dimH_image_le_of_locally_holder_on (by norm_num)
          (fun x hx => exists_holderOnWith_three_flat hS hf hx.1)
    _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) / ((3 : ℝ≥0) : ℝ≥0∞) := by gcongr
    _ < (finrank ℝ F : ℝ≥0∞) := by
        apply ENNReal.div_lt_of_lt_mul
        rw [hF]
        have : n + 1 < n * 3 := by omega
        exact_mod_cast this

end RicciGeometry
