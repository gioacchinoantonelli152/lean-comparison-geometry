module

public import RicciGeometry.Topology.SardFlat

/-!
# Sard for real-valued functions: the deep stratum `C_k`

For `f` of class `C^∞` on an open set `S` of a normed space, the Milnor stratum
`C_k(f) = {x ∈ S | D^i f(x) = 0 for 1 ≤ i ≤ k}` is the set where `f` is flat to order `k`
(`realFlatSet`).  On it `f` is locally Hölder of exponent `k + 1`
(`exists_holderOnWith_realFlatSet`, Taylor estimate by `k + 1` mean-value inequalities, using
`norm_sub_le_pow_succ_of_norm_fderiv_le`), and if `dim E ≤ k` the image `f '' C_k(f)` has Hausdorff
dimension at most `dim E / (k + 1) < 1`, hence is Lebesgue-null (`volume_image_realFlatSet_eq_zero`).
-/

@[expose] public section

namespace RicciGeometry

open Set MeasureTheory Filter Metric Module
open scoped Topology ENNReal NNReal ContDiff

section

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The Milnor stratum `C_k(f)`: points of `S` where all derivatives of order `1, …, k` vanish.
(`C_0 = S`.) -/
def realFlatSet (f : E → G) (S : Set E) (k : ℕ) : Set E :=
  {x ∈ S | ∀ i : ℕ, 1 ≤ i → i ≤ k → iteratedFDeriv ℝ i f x = 0}

/-- Taylor estimate: a bound on `D^{k+1} f` on a ball and flatness at `x` of order `k` give
`‖f z - f x‖ ≤ M ‖z - x‖^{k+1}` on the ball. -/
theorem norm_sub_le_pow_of_realFlat {f : E → G} {S : Set E} (hS : IsOpen S)
    (hf : ContDiffOn ℝ ∞ f S) {x₀ : E} {r : ℝ} (hrS : ball x₀ r ⊆ S) {M : ℝ} (hM : 0 ≤ M)
    (k : ℕ) (hb : ∀ z ∈ ball x₀ r, ‖iteratedFDeriv ℝ (k + 1) f z‖ ≤ M) {x : E}
    (hx : x ∈ ball x₀ r) (hflat : ∀ i : ℕ, 1 ≤ i → i ≤ k → iteratedFDeriv ℝ i f x = 0) :
    ∀ z ∈ ball x₀ r, ‖f z - f x‖ ≤ M * ‖z - x‖ ^ (k + 1) := by
  have hd : ∀ i : ℕ, ∀ z ∈ ball x₀ r, DifferentiableAt ℝ (iteratedFDeriv ℝ i f) z := fun i z hz =>
    (hf.contDiffAt (hS.mem_nhds (hrS hz))).differentiableAt_iteratedFDeriv
      (by exact_mod_cast (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top i)))
  -- descending induction
  have key : ∀ j : ℕ, j ≤ k → ∀ i : ℕ, i + j = k → ∀ z ∈ ball x₀ r,
      ‖iteratedFDeriv ℝ i f z - iteratedFDeriv ℝ i f x‖ ≤ M * ‖z - x‖ ^ (j + 1) := by
    intro j
    induction j with
    | zero =>
      intro _ i hi z hz
      have hik : i = k := by omega
      subst hik
      have := norm_sub_le_pow_succ_of_norm_fderiv_le (convex_ball x₀ r) hx (hd i) hM
        (k := 0) (fun w hw => by
          rw [norm_fderiv_iteratedFDeriv]; simpa using hb w hw) z hz
      simpa using this
    | succ j ih =>
      intro hj i hi z hz
      have hb' : ∀ w ∈ ball x₀ r, ‖fderiv ℝ (iteratedFDeriv ℝ i f) w‖ ≤ M * ‖w - x‖ ^ (j + 1) := by
        intro w hw
        rw [norm_fderiv_iteratedFDeriv]
        have h0 := hflat (i + 1) (by omega) (by omega)
        have := ih (by omega) (i + 1) (by omega) w hw
        rwa [h0, sub_zero] at this
      exact norm_sub_le_pow_succ_of_norm_fderiv_le (convex_ball x₀ r) hx (hd i) hM hb' z hz
  intro z hz
  have := key k le_rfl 0 (by omega) z hz
  rw [iteratedFDeriv_zero_eq_comp] at this
  simp only [Function.comp_apply] at this
  rwa [← map_sub, LinearIsometryEquiv.norm_map] at this

/-- A `C^∞` map is locally `(k+1)`-Hölder on its `k`-flat set `C_k(f)`. -/
theorem exists_holderOnWith_realFlatSet {f : E → G} {S : Set E} (hS : IsOpen S)
    (hf : ContDiffOn ℝ ∞ f S) (k : ℕ) {x₀ : E} (hx₀ : x₀ ∈ S) :
    ∃ C : ℝ≥0, ∃ t ∈ 𝓝[realFlatSet f S k] x₀, HolderOnWith C ((k + 1 : ℕ) : ℝ≥0) f t := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ (k + 1) f) x₀ :=
    (hf.contDiffAt (hS.mem_nhds hx₀)).differentiableAt_iteratedFDeriv
      (by exact_mod_cast (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top (k + 1))))
  set M : ℝ := ‖iteratedFDeriv ℝ (k + 1) f x₀‖ + 1
  have hM : 0 ≤ M := by positivity
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousAt_iff.1 hd.continuousAt 1 one_pos
  obtain ⟨ε, hε, hεS⟩ := Metric.isOpen_iff.1 hS x₀ hx₀
  set r := min δ ε
  have hrS : ball x₀ r ⊆ S := (ball_subset_ball (min_le_right _ _)).trans hεS
  have hbound : ∀ z ∈ ball x₀ r, ‖iteratedFDeriv ℝ (k + 1) f z‖ ≤ M := by
    intro z hz
    have := hδb (lt_of_lt_of_le hz (min_le_left _ _))
    rw [dist_eq_norm] at this
    have h := norm_le_insert' (iteratedFDeriv ℝ (k + 1) f z) (iteratedFDeriv ℝ (k + 1) f x₀)
    simp only [M]
    linarith
  refine ⟨M.toNNReal, realFlatSet f S k ∩ ball x₀ r,
    inter_mem_nhdsWithin _ (ball_mem_nhds x₀ (lt_min hδ hε)), ?_⟩
  intro x hx y hy
  have hT := norm_sub_le_pow_of_realFlat hS hf hrS hM k hbound hx.2 hx.1.2 y hy.2
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, norm_sub_rev (f x)]
  have h3r : (((k + 1 : ℕ) : ℝ≥0) : ℝ) = ((k + 1 : ℕ) : ℝ) := by norm_num
  rw [h3r, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity), Real.rpow_natCast,
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hM, ← ENNReal.ofReal_mul hM]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [norm_sub_rev x y]
  exact hT

/-- **Deep stratum of Sard for real-valued functions.** If `dim E ≤ k` and `f : E → ℝ` is `C^∞` on
an open set `S`, the image of `C_k(f) = {x ∈ S | D^i f x = 0, 1 ≤ i ≤ k}` is Lebesgue-null
(`dimH f(C_k) ≤ dim E / (k + 1) < 1`). -/
theorem volume_image_realFlatSet_eq_zero [FiniteDimensional ℝ E] {f : E → ℝ} {S : Set E}
    (hS : IsOpen S) (hf : ContDiffOn ℝ ∞ f S) {k : ℕ} (hk : finrank ℝ E ≤ k) :
    volume (f '' realFlatSet f S k) = 0 := by
  apply measure_eq_zero_of_dimH_lt_finrank
  set A := realFlatSet f S k
  have hA : dimH A ≤ (finrank ℝ E : ℕ) := by
    calc dimH A ≤ dimH (univ : Set E) := dimH_mono (subset_univ _)
      _ = (finrank ℝ E : ℕ) := Real.dimH_univ_eq_finrank E
  have hpos : (0 : ℝ≥0) < ((k + 1 : ℕ) : ℝ≥0) := by positivity
  calc dimH (f '' A) ≤ dimH A / (((k + 1 : ℕ) : ℝ≥0) : ℝ≥0∞) :=
        dimH_image_le_of_locally_holder_on hpos
          (fun x hx => exists_holderOnWith_realFlatSet hS hf k hx.1)
    _ ≤ ((finrank ℝ E : ℕ) : ℝ≥0∞) / (((k + 1 : ℕ) : ℝ≥0) : ℝ≥0∞) := by gcongr
    _ < (finrank ℝ ℝ : ℝ≥0∞) := by
        apply ENNReal.div_lt_of_lt_mul
        rw [Module.finrank_self]
        have : finrank ℝ E < 1 * (k + 1) := by omega
        exact_mod_cast this

end

end RicciGeometry
