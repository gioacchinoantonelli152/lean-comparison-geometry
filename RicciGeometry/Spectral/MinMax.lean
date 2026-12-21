module

public import RicciGeometry.Analysis.Poincare
public import IntermediateCurvature.Analysis.Cutoff
public import IntermediateCurvature.Analysis.Prop31Aux
public import IntermediateCurvature.Splitting.FlowGram

/-!
# The min–max values `λ_j` of `−Δ` (Gromov–Buser, lecture notes Theorem 5.16)

Min–max (Courant–Fischer) reading of "the eigenvalues of the nonnegative Laplace operator,
counted with multiplicity":
`λ_j := sInf {Λ | ∃ V ≤ (M → ℝ), finrank V = j + 1, V ⊆ C^∞, ∀ f ∈ V, ∫ ⟨∇f, ∇f⟩ dμ ≤ Λ ∫ f² dμ}`,
`μ` the Riemannian volume. The index `j` counts from `0`.

* `minMaxEigenvalue n M μ j`, `minMaxSet n M μ j` (the defining set), `diamR M` (the diameter);
* `exists_pair_ne_of_chart`: a nonempty `n`-manifold, `n ≥ 1`, has two distinct points;
* `exists_separated_points`: on a connected extended-metric space with two distinct points there
  are `j + 1` points that are pairwise `4ρ`-separated;
* `exists_minMax_mem` (**nonemptiness of the defining set**): for `n ≥ 1`, `M` nonempty closed
  connected, every `j` has some `Λ` and a `(j+1)`-dimensional space of smooth functions with all
  Rayleigh quotients `≤ Λ` (spanned by `j + 1` cutoffs with disjoint supports).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Defs

variable (n : ℕ) (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M]

/-- Min–max (Rayleigh) value `λ_j` of `−Δ`: the infimum of the `Λ` such that some
`(j+1)`-dimensional space of smooth functions has Rayleigh quotients `≤ Λ`. -/
def minMaxEigenvalue (μ : Measure M) (j : ℕ) : ℝ :=
  sInf {Λ : ℝ | ∃ V : Submodule ℝ (M → ℝ), Module.finrank ℝ V = j + 1 ∧
    (∀ f ∈ V, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ f) ∧
    ∀ f ∈ V, ∫ z, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _ (rgrad (E := 𝔼 n) f z)
      (rgrad (E := 𝔼 n) f z) ∂μ ≤ Λ * ∫ z, f z ^ 2 ∂μ}

/-- The set of admissible Rayleigh bounds `Λ` defining `minMaxEigenvalue n M μ j`. -/
def minMaxSet (μ : Measure M) (j : ℕ) : Set ℝ :=
  {Λ : ℝ | ∃ V : Submodule ℝ (M → ℝ), Module.finrank ℝ V = j + 1 ∧
    (∀ f ∈ V, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ f) ∧
    ∀ f ∈ V, ∫ z, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _ (rgrad (E := 𝔼 n) f z)
      (rgrad (E := 𝔼 n) f z) ∂μ ≤ Λ * ∫ z, f z ^ 2 ∂μ}

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n)
  (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem minMaxEigenvalue_eq_sInf (μ : Measure M) (j : ℕ) :
    minMaxEigenvalue n M μ j = sInf (minMaxSet n M μ j) := rfl

end Defs

/-- The diameter `d = diam M` as a real number (`0` if `M` has infinite extended diameter). -/
def diamR (M : Type u) [EMetricSpace M] : ℝ := (Metric.ediam (univ : Set M)).toReal

section Points

/-- A nonempty `n`-manifold with `n ≥ 1` has two distinct points (a chart target is a nonempty
open subset of `𝔼 n`). -/
theorem exists_pair_ne_of_chart {n : ℕ} (hn : 1 ≤ n) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (𝔼 n) M] [Nonempty M] : ∃ a b : M, a ≠ b := by
  obtain ⟨x⟩ := ‹Nonempty M›
  set c := chartAt (𝔼 n) x with hc
  have hy : c x ∈ c.target := c.map_source (mem_chart_source _ x)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 c.open_target (c x) hy
  set e : 𝔼 n := EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) with he
  have hen : ‖e‖ = 1 := by simp [he]
  have hy' : c x + (ε / 2) • e ∈ c.target := by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hen, mul_one,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  refine ⟨c.symm (c x), c.symm (c x + (ε / 2) • e), fun h ↦ ?_⟩
  have h2 := congrArg c h
  rw [c.right_inv hy, c.right_inv hy'] at h2
  have : (ε / 2) • e = 0 := by simpa using h2.symm
  rw [smul_eq_zero] at this
  rcases this with h0 | h0
  · linarith
  · rw [← norm_eq_zero, hen] at h0; exact one_ne_zero h0

/-- On a connected extended-metric space with two distinct points there are `j + 1` points
that are pairwise at distance `≥ 4ρ`, for some `ρ > 0`. -/
theorem exists_separated_points {M : Type*} [EMetricSpace M] [ConnectedSpace M] {a b : M}
    (hab : a ≠ b) (j : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ x : Fin (j + 1) → M, ∀ i k, i ≠ k →
      ENNReal.ofReal (4 * ρ) ≤ edist (x i) (x k) := by
  have hfin : ∀ y z : M, edist y z ≠ ⊤ := edist_ne_top_of_connectedSpace
  set d : M → ℝ := fun y ↦ (edist a y).toReal with hd
  have hdc : Continuous d := ENNReal.continuousOn_toReal.comp_continuous
    (continuous_const.edist continuous_id) fun y ↦ hfin a y
  have htri : ∀ u v : M, |d u - d v| ≤ (edist u v).toReal := fun u v ↦ by
    have h1 : edist a u ≤ edist a v + edist v u := edist_triangle _ _ _
    have h2 : edist a v ≤ edist a u + edist u v := edist_triangle _ _ _
    have h1' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin _ _, hfin _ _⟩) h1
    have h2' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin _ _, hfin _ _⟩) h2
    rw [ENNReal.toReal_add (hfin _ _) (hfin _ _), edist_comm v u] at h1'
    rw [ENNReal.toReal_add (hfin _ _) (hfin _ _)] at h2'
    rw [abs_le]; constructor <;> simp only [hd] at * <;> linarith
  set δ := (edist a b).toReal with hδ
  have hδpos : 0 < δ := ENNReal.toReal_pos (edist_pos.2 hab).ne' (hfin a b)
  have hrange : Icc 0 δ ⊆ range d := by
    have hpc : IsPreconnected (range d) := isPreconnected_range hdc
    refine hpc.Icc_subset ⟨a, by simp [hd]⟩ ⟨b, rfl⟩
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hpt : ∀ i : Fin (j + 1), ∃ y : M, d y = (i : ℝ) * (δ / ((j : ℝ) + 1)) := fun i ↦ by
    apply hrange
    have hi : (i : ℝ) ≤ (j : ℝ) + 1 := by
      have := i.2
      have : (i : ℕ) ≤ j + 1 := by omega
      exact_mod_cast this
    refine ⟨by positivity, ?_⟩
    calc (i : ℝ) * (δ / ((j : ℝ) + 1)) ≤ ((j : ℝ) + 1) * (δ / ((j : ℝ) + 1)) := by gcongr
      _ = δ := by field_simp
  choose x hx using hpt
  refine ⟨δ / (4 * ((j : ℝ) + 1)), by positivity, x, fun i k hik ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ |(i : ℝ) - (k : ℝ)| := by
    have hik' : (i : ℕ) ≠ k := fun h ↦ hik (Fin.ext h)
    rcases lt_or_gt_of_ne hik' with h | h
    · have : (i : ℝ) + 1 ≤ k := by exact_mod_cast h
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · have : (k : ℝ) + 1 ≤ i := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
  have h2 : 4 * (δ / (4 * ((j : ℝ) + 1))) ≤ (edist (x i) (x k)).toReal := by
    refine le_trans ?_ (htri (x i) (x k))
    rw [hx i, hx k, ← sub_mul, abs_mul, abs_of_pos (by positivity : 0 < δ / ((j : ℝ) + 1))]
    calc 4 * (δ / (4 * ((j : ℝ) + 1))) = 1 * (δ / ((j : ℝ) + 1)) := by field_simp
      _ ≤ _ := by gcongr
  calc ENNReal.ofReal (4 * (δ / (4 * ((j : ℝ) + 1)))) ≤ ENNReal.ofReal (edist (x i) (x k)).toReal :=
        ENNReal.ofReal_le_ofReal h2
    _ = edist (x i) (x k) := ENNReal.ofReal_toReal (hfin _ _)

end Points

section Nonempty

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M]

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] in
/-- A finite linear combination of smooth functions is smooth. -/
theorem contMDiff_sum_mul {ι : Type*} (s : Finset ι) (c : ι → ℝ) {f : ι → M → ℝ}
    (hf : ∀ i, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ (f i)) :
    ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ (fun z ↦ ∑ i ∈ s, c i * f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contMDiff_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (contMDiff_const.mul (hf i)).add ih

/-- **Core of the nonemptiness of the min–max set.** If `x₀, …, x_j` carry smooth cutoffs
`f_i` (equal to `1` on `B_ρ(x_i)`, supported in the pairwise disjoint balls `B_{2ρ}(x_i)`, with
`|∇f_i| ≤ 4/ρ`) then the span of the `f_i` is a `(j+1)`-dimensional space of smooth functions
with Rayleigh quotients bounded by some `Λ`. -/
theorem exists_minMax_mem_of_cutoffs [CompactSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {j : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (x : Fin (j + 1) → M)
    (f : Fin (j + 1) → M → ℝ) (hsm : ∀ i, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ (f i))
    (hone : ∀ i, ∀ y ∈ eball (x i) (ENNReal.ofReal ρ), f i y = 1)
    (hsupp : ∀ i, tsupport (f i) ⊆ eball (x i) (ENNReal.ofReal (2 * ρ)))
    (hgrad : ∀ i y, ‖rgrad (E := 𝔼 n) (f i) y‖ ≤ 4 / ρ)
    (hdisj : ∀ i k, i ≠ k →
      Disjoint (eball (x i) (ENNReal.ofReal (2 * ρ))) (eball (x k) (ENNReal.ofReal (2 * ρ)))) :
    ∃ Λ : ℝ, ∃ V : Submodule ℝ (M → ℝ), Module.finrank ℝ V = j + 1 ∧
      (∀ g ∈ V, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ g) ∧
      ∀ g ∈ V, ∫ z, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _ (rgrad (E := 𝔼 n) g z)
        (rgrad (E := 𝔼 n) g z) ∂μ ≤ Λ * ∫ z, g z ^ 2 ∂μ := by
  classical
  set B2 : Fin (j + 1) → Set M := fun i ↦ eball (x i) (ENNReal.ofReal (2 * ρ)) with hB2
  set B1 : Fin (j + 1) → Set M := fun i ↦ eball (x i) (ENNReal.ofReal ρ) with hB1
  have hB : ∀ i, B1 i ⊆ B2 i := fun i ↦
    eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith))
  have hz0 : ∀ i k z, i ≠ k → z ∈ B2 k → f i z = 0 ∧ rgrad (E := 𝔼 n) (f i) z = 0 := by
    intro i k z hik hz
    have hnot : z ∉ tsupport (f i) := fun h ↦ Set.disjoint_left.1 (hdisj i k hik) (hsupp i h) hz
    exact ⟨image_eq_zero_of_notMem_tsupport hnot, rgrad_eq_zero_of_notMem_tsupport hnot⟩
  have hρ1 : (0 : ℝ≥0∞) < ENNReal.ofReal ρ := ENNReal.ofReal_pos.2 hρ
  have hρ2 : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * ρ) := ENNReal.ofReal_pos.2 (by linarith)
  have hli : LinearIndependent ℝ f := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have h := congr_fun hg (x i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    rw [Finset.sum_eq_single i] at h
    · rw [hone i (x i) (mem_eball_self hρ1), mul_one] at h
      exact h
    · intro k _ hk
      rw [(hz0 k i (x i) hk (mem_eball_self hρ2)).1, mul_zero]
    · intro h; exact absurd hi h
  have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range f)) = j + 1 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have : IsFiniteMeasure μ := inferInstance
  have hmeas : ∀ k, MeasurableSet (B2 k) := fun k ↦ isOpen_eball.measurableSet
  have hmeas1 : ∀ k, MeasurableSet (B1 k) := fun k ↦ isOpen_eball.measurableSet
  have hpos : ∀ k, 0 < μ.real (B1 k) := fun k ↦
    ENNReal.toReal_pos (measure_eball_pos hμ (x k) hρ).ne' (measure_ne_top μ _)
  obtain ⟨k0, hk0⟩ := Finite.exists_min (fun k : Fin (j + 1) ↦ μ.real (B1 k))
  set m := μ.real (B1 k0) with hm
  have hm0 : 0 < m := hpos k0
  set Λ : ℝ := (4 / ρ) ^ 2 * μ.real univ / m with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hΛm : Λ * m = (4 / ρ) ^ 2 * μ.real univ := by rw [hΛ]; field_simp
  refine ⟨Λ, Submodule.span ℝ (Set.range f), hfin, ?_, ?_⟩
  · intro g hg
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hg
    have : (∑ i, c i • f i) = fun z ↦ ∑ i, c i * f i z := by
      ext z; simp [Finset.sum_apply]
    rw [this]
    exact contMDiff_sum_mul _ c hsm
  · intro g hg
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hg
    have hGfun : (∑ i, c i • f i) = fun z ↦ ∑ i, c i * f i z := by
      ext z; simp [Finset.sum_apply]
    rw [hGfun]
    set G : M → ℝ := fun z ↦ ∑ i, c i * f i z with hG
    have hgrad_eq : ∀ z, rgrad (E := 𝔼 n) G z = ∑ i, c i • rgrad (E := 𝔼 n) (f i) z :=
      fun z ↦ (rgrad_sum_const_mul Finset.univ c
        (fun i _ ↦ (hsm i).mdifferentiableAt (by simp))).1
    have P1 : ∀ z, ‖rgrad (E := 𝔼 n) G z‖ ^ 2 ≤
        (4 / ρ) ^ 2 * ∑ k, (B2 k).indicator (fun _ ↦ c k ^ 2) z := by
      intro z
      have hnn : 0 ≤ (4 / ρ) ^ 2 * ∑ k, (B2 k).indicator (fun _ ↦ c k ^ 2) z :=
        mul_nonneg (sq_nonneg _)
          (Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
      rw [hgrad_eq z]
      by_cases hz : ∃ k, z ∈ B2 k
      · obtain ⟨k, hk⟩ := hz
        have hs : ∑ i, c i • rgrad (E := 𝔼 n) (f i) z = c k • rgrad (E := 𝔼 n) (f k) z := by
          refine Finset.sum_eq_single k (fun i _ hik ↦ ?_) (fun h ↦ absurd (Finset.mem_univ k) h)
          rw [(hz0 i k z hik hk).2, smul_zero]
        rw [hs, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have h1 : c k ^ 2 ≤ ∑ k', (B2 k').indicator (fun _ ↦ c k' ^ 2) z := by
          calc c k ^ 2 = (B2 k).indicator (fun _ ↦ c k ^ 2) z := by
                rw [Set.indicator_of_mem hk]
            _ ≤ _ := Finset.single_le_sum
                (f := fun k' ↦ (B2 k').indicator (fun _ ↦ c k' ^ 2) z)
                (fun k' _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _) (Finset.mem_univ k)
        have h2 : ‖rgrad (E := 𝔼 n) (f k) z‖ ^ 2 ≤ (4 / ρ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hgrad k z) 2
        calc c k ^ 2 * ‖rgrad (E := 𝔼 n) (f k) z‖ ^ 2 ≤ c k ^ 2 * (4 / ρ) ^ 2 :=
              mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
          _ ≤ (4 / ρ) ^ 2 * ∑ k', (B2 k').indicator (fun _ ↦ c k' ^ 2) z := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      · push Not at hz
        rw [Finset.sum_eq_zero (fun i _ ↦ by
          rw [rgrad_eq_zero_of_notMem_tsupport (fun h ↦ hz i (hsupp i h)), smul_zero]), norm_zero]
        simpa using hnn
    have P2 : ∀ z, ∑ k, (B1 k).indicator (fun _ ↦ c k ^ 2) z ≤ G z ^ 2 := by
      intro z
      by_cases hz : ∃ k, z ∈ B1 k
      · obtain ⟨k, hk⟩ := hz
        have hk2 : z ∈ B2 k := hB k hk
        have hsum : ∑ i, (B1 i).indicator (fun _ ↦ c i ^ 2) z = c k ^ 2 := by
          rw [Finset.sum_eq_single k]
          · rw [Set.indicator_of_mem hk]
          · intro i _ hik
            apply Set.indicator_of_notMem
            intro hi
            exact Set.disjoint_left.1 (hdisj i k hik) (hB i hi) hk2
          · simp
        have hGk : G z = c k := by
          simp only [hG]
          rw [Finset.sum_eq_single k]
          · rw [hone k z hk, mul_one]
          · intro i _ hik; rw [(hz0 i k z hik hk2).1, mul_zero]
          · simp
        rw [hsum, hGk]
      · push Not at hz
        rw [Finset.sum_eq_zero (fun i _ ↦ Set.indicator_of_notMem (hz i) _)]
        exact sq_nonneg _
    have hGc : Continuous G := (contMDiff_sum_mul Finset.univ c hsm).continuous
    have hGint : Integrable (fun z ↦ G z ^ 2) μ :=
      (hGc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hind : ∀ (B : Fin (j + 1) → Set M), (∀ k, MeasurableSet (B k)) →
        Integrable (fun z ↦ ∑ k, (B k).indicator (fun _ ↦ c k ^ 2) z) μ := fun B hB' ↦
      integrable_finsetSum _ fun k _ ↦ (integrable_const (c k ^ 2)).indicator (hB' k)
    have hindint : ∀ (B : Fin (j + 1) → Set M), (∀ k, MeasurableSet (B k)) →
        ∫ z, ∑ k, (B k).indicator (fun _ ↦ c k ^ 2) z ∂μ = ∑ k, c k ^ 2 * μ.real (B k) := by
      intro B hB'
      rw [integral_finsetSum _ fun k _ ↦ (integrable_const (c k ^ 2)).indicator (hB' k)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_indicator_const _ (hB' k), smul_eq_mul, mul_comm]
    have hup : ∫ z, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _ (rgrad (E := 𝔼 n) G z)
        (rgrad (E := 𝔼 n) G z) ∂μ ≤ (4 / ρ) ^ 2 * ∑ k, c k ^ 2 * μ.real (B2 k) := by
      have e1 : ∀ z, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _ (rgrad (E := 𝔼 n) G z)
          (rgrad (E := 𝔼 n) G z) = ‖rgrad (E := 𝔼 n) G z‖ ^ 2 :=
        fun z ↦ real_inner_self_eq_norm_sq _
      simp only [e1]
      calc ∫ z, ‖rgrad (E := 𝔼 n) G z‖ ^ 2 ∂μ
          ≤ ∫ z, (4 / ρ) ^ 2 * ∑ k, (B2 k).indicator (fun _ ↦ c k ^ 2) z ∂μ :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun z ↦ sq_nonneg _)
              ((hind B2 hmeas).const_mul _) (Filter.Eventually.of_forall P1)
        _ = _ := by rw [integral_const_mul, hindint B2 hmeas]
    have hlow : ∑ k, c k ^ 2 * μ.real (B1 k) ≤ ∫ z, G z ^ 2 ∂μ := by
      rw [← hindint B1 hmeas1]
      exact integral_mono (hind B1 hmeas1) hGint P2
    have hu1 : ∑ k, c k ^ 2 * μ.real (B2 k) ≤ μ.real univ * ∑ k, c k ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [mul_comm (μ.real univ)]
      exact mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _) (measure_ne_top μ _)) (sq_nonneg _)
    have hl1 : m * ∑ k, c k ^ 2 ≤ ∑ k, c k ^ 2 * μ.real (B1 k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [mul_comm m]
      exact mul_le_mul_of_nonneg_left (hk0 k) (sq_nonneg _)
    calc _ ≤ (4 / ρ) ^ 2 * ∑ k, c k ^ 2 * μ.real (B2 k) := hup
      _ ≤ (4 / ρ) ^ 2 * (μ.real univ * ∑ k, c k ^ 2) :=
          mul_le_mul_of_nonneg_left hu1 (sq_nonneg _)
      _ = Λ * (m * ∑ k, c k ^ 2) := by rw [← mul_assoc, ← hΛm]; ring
      _ ≤ Λ * ∑ k, c k ^ 2 * μ.real (B1 k) := mul_le_mul_of_nonneg_left hl1 hΛ0
      _ ≤ Λ * ∫ z, G z ^ 2 ∂μ := mul_le_mul_of_nonneg_left hlow hΛ0

/-- **Nonemptiness of the min–max set.** For `n ≥ 1` and `M` a nonempty closed connected Riemannian
`n`-manifold with Riemannian volume `μ`, every `j` has a bound `Λ` and a `(j+1)`-dimensional
space of smooth functions all of whose Rayleigh quotients are `≤ Λ` (`MinMaxSetNonempty`).
The space is spanned by `j + 1` smooth cutoffs with pairwise disjoint supports. -/
theorem exists_minMax_mem [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompactSpace M] [ConnectedSpace M]
    [Nonempty M] (hn : 1 ≤ n) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (j : ℕ) :
    ∃ Λ : ℝ, ∃ V : Submodule ℝ (M → ℝ), Module.finrank ℝ V = j + 1 ∧
      (∀ f ∈ V, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ f) ∧
      ∀ f ∈ V, ∫ z, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _ (rgrad (E := 𝔼 n) f z)
        (rgrad (E := 𝔼 n) f z) ∂μ ≤ Λ * ∫ z, f z ^ 2 ∂μ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne_of_chart hn (M := M)
  obtain ⟨ρ, hρ, x, hx⟩ := exists_separated_points hab j
  have hcut : ∀ i, ∃ g : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ g ∧
      (∀ y ∈ closedEBall (x i) (ENNReal.ofReal ρ), g y = 1) ∧
      tsupport g ⊆ eball (x i) (ENNReal.ofReal (2 * ρ)) ∧
      ∀ y, ‖rgrad (E := 𝔼 n) g y‖ ≤ 4 / ρ := fun i ↦ by
    obtain ⟨g, h1, -, h3, h4, -, h6⟩ := exists_smooth_cutoff (E := 𝔼 n) (x i) hρ
    exact ⟨g, h1, h3, h4, h6⟩
  choose f hsm hone hsupp hgrad using hcut
  refine exists_minMax_mem_of_cutoffs hμ hρ x f hsm
    (fun i y hy ↦ hone i y (eball_subset_closedEBall hy)) hsupp hgrad ?_
  intro i k hik
  refine Set.disjoint_left.2 fun z h1 h2 ↦ ?_
  have h3 : edist (x i) (x k) ≤ edist z (x i) + edist z (x k) := by
    rw [edist_comm z (x i)]; exact edist_triangle _ _ _
  have h4 : edist z (x i) + edist z (x k) <
      ENNReal.ofReal (2 * ρ) + ENNReal.ofReal (2 * ρ) :=
    ENNReal.add_lt_add (mem_eball.1 h1) (mem_eball.1 h2)
  rw [← ENNReal.ofReal_add (by linarith) (by linarith), ← two_mul] at h4
  have h5 := hx i k hik
  have : (2 : ℝ) * (2 * ρ) = 4 * ρ := by ring
  rw [this] at h4
  exact lt_irrefl _ ((h5.trans h3).trans_lt h4)

/-- The defining set of `minMaxEigenvalue` is nonempty under the hypotheses of
`exists_minMax_mem`, so `λ_j` is the infimum of a nonempty set. -/
theorem minMaxSet_nonempty [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompactSpace M] [ConnectedSpace M]
    [Nonempty M] (hn : 1 ≤ n) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (j : ℕ) :
    (minMaxSet n M μ j).Nonempty := by
  obtain ⟨Λ, V, hV⟩ := exists_minMax_mem hn hμ j
  exact ⟨Λ, V, hV⟩

end Nonempty

end RicciGeometry
