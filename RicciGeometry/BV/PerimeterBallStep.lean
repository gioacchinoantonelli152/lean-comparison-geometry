module

public import RicciGeometry.BV.PerimeterBallCutoff
public import RicciGeometry.BV.CoareaPointwise

/-!
# One approximant in the proof of Corollary 15.10

`E ⊆ B_R(p)` measurable, `d(p,y) = 3R/2`, `u` locally Lipschitz with `∫|∇u| < T`. Put
`v = ramp ∘ u ∈ [0,1]`, `w = cutoff · v` (zero on `B_{R/4}(y)`, locally Lipschitz) and
`δ = ∫_{B̄_{9R/8}(p)} |v - χ_E|`. Then `(*)` at radius `2R` for `w` (`dirichlet_star_of_locallyLipschitzOn`)
together with `∫_{B_{2R}} |∇w| ≤ T + (8/R) δ` and `|E| ≤ ∫_{B_{2R}} |w|^q + q δ` gives

`|E| ≤ |B_{2R}| (C R |B_{2R}|⁻¹ (T + (8/R) δ))^q + q δ`  (`perimeter_ball_step`).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace RicciGeometry

section Pointwise

variable {M : Type u} [EMetricSpace M] [ConnectedSpace M] {p : M} {R : ℝ} {E : Set M}

/-- `‖cutoff · v - χ_E‖ ≤ 1_{B̄_{9R/8}} ‖v - χ_E‖` for `v ≥ 0` and `E ⊆ B_R(p)`. -/
theorem norm_ballCutoff_mul_sub_indicator_le (hR : 0 < R) (hEB : E ⊆ eball p (ENNReal.ofReal R))
    {v : M → ℝ} (hv0 : ∀ x, 0 ≤ v x) (x : M) :
    ‖ballCutoff p R x * v x - E.indicator (1 : M → ℝ) x‖ ≤
      (closedEBall p (ENNReal.ofReal (9 * R / 8))).indicator
        (fun z ↦ ‖v z - E.indicator (1 : M → ℝ) z‖) x := by
  have hφ0 := ballCutoff_nonneg p R x
  have hφ1 := ballCutoff_le_one p R x
  by_cases hK : x ∈ closedEBall p (ENNReal.ofReal (9 * R / 8))
  · rw [Set.indicator_of_mem hK]
    by_cases hxE : x ∈ E
    · have hd := (distFn_lt_iff hR).2 (hEB hxE)
      rw [ballCutoff_eq_one hR hd.le]
      simp
    · simp only [Set.indicator_of_notMem hxE, sub_zero, Real.norm_eq_abs]
      rw [abs_of_nonneg (mul_nonneg hφ0 (hv0 x)), abs_of_nonneg (hv0 x)]
      nlinarith [hv0 x]
  · rw [Set.indicator_of_notMem hK]
    have hd := lt_distFn_of_notMem_closedEBall (by positivity) hK
    rw [ballCutoff_eq_zero hR hd.le]
    have hxE : x ∉ E := fun h ↦ by
      have := (distFn_lt_iff hR).2 (hEB h)
      linarith
    simp [Set.indicator_of_notMem hxE]

end Pointwise

section Grad

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] {p : M} {R : ℝ}
  {E : Set M}

theorem ramp_mul_norm_rgrad_ballCutoff_le (hR : 0 < R) (hEB : E ⊆ eball p (ENNReal.ofReal R))
    {v : M → ℝ} (hv0 : ∀ x, 0 ≤ v x) (x : M) :
    v x * ‖rgrad (E := 𝔼 n) (ballCutoff p R) x‖ ≤
      8 / R * (closedEBall p (ENNReal.ofReal (9 * R / 8))).indicator
        (fun z ↦ ‖v z - E.indicator (1 : M → ℝ) z‖) x := by
  have hnn : 0 ≤ 8 / R * (closedEBall p (ENNReal.ofReal (9 * R / 8))).indicator
        (fun z ↦ ‖v z - E.indicator (1 : M → ℝ) z‖) x :=
    mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
  by_cases hB : distFn p x < R
  · rw [rgrad_ballCutoff_eq_zero_of_lt hR hB, norm_zero, mul_zero]; exact hnn
  by_cases hK : x ∈ closedEBall p (ENNReal.ofReal (9 * R / 8))
  · have hxE : x ∉ E := fun h ↦ hB ((distFn_lt_iff hR).2 (hEB h))
    rw [Set.indicator_of_mem hK]
    simp only [Set.indicator_of_notMem hxE, sub_zero, Real.norm_eq_abs, abs_of_nonneg (hv0 x)]
    rw [mul_comm (v x)]
    exact mul_le_mul_of_nonneg_right (norm_rgrad_ballCutoff_le hR x) (hv0 x)
  · have hd := lt_distFn_of_notMem_closedEBall (by positivity) hK
    rw [rgrad_ballCutoff_eq_zero_of_gt hR hd, norm_zero, mul_zero]; exact hnn

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- A.e. gradient bound for `w = cutoff · (ramp ∘ u)`. -/
theorem ae_norm_rgrad_ballCutoff_mul_ramp_le (hμ : IsRiemannianVolume n M μ) (hR : 0 < R)
    (hEB : E ⊆ eball p (ENNReal.ofReal R)) {u : M → ℝ} (hu : LocallyLipschitzOn univ u) :
    ∀ᵐ x ∂μ, ‖rgrad (E := 𝔼 n) (fun z ↦ ballCutoff p R z * ramp 1 0 (u z)) x‖ ≤
      ‖rgrad (E := 𝔼 n) u x‖ + 8 / R * (closedEBall p (ENNReal.ofReal (9 * R / 8))).indicator
        (fun z ↦ ‖ramp 1 0 (u z) - E.indicator (1 : M → ℝ) z‖) x := by
  have hv : LocallyLipschitzOn univ (fun x ↦ ramp 1 0 (u x)) :=
    locallyLipschitzOn_ramp_comp one_pos 0 hu
  have h1 := ae_norm_rgrad_mul_le hμ isOpen_univ (lipschitzWith_ballCutoff (p := p) hR) hv
  have h2 := ae_mdifferentiableAt_of_locallyLipschitzOn hμ isOpen_univ hu
  rw [Measure.restrict_univ] at h1 h2
  filter_upwards [h1, h2] with x hx1 hx2
  have hc : ContinuousAt u x := hu.continuousOn.continuousAt Filter.univ_mem
  have hr := norm_rgrad_ramp_le (n := n) one_pos 0 hc hx2
  have hvr : ‖rgrad (E := 𝔼 n) (fun z ↦ ramp 1 0 (u z)) x‖ ≤ ‖rgrad (E := 𝔼 n) u x‖ := by
    refine hr.trans ?_
    split_ifs
    · simp
    · exact norm_nonneg _
  have hφ : |ballCutoff p R x| ≤ 1 := by
    rw [abs_of_nonneg (ballCutoff_nonneg p R x)]; exact ballCutoff_le_one p R x
  have hP2 := ramp_mul_norm_rgrad_ballCutoff_le (n := n) hR hEB (v := fun z ↦ ramp 1 0 (u z))
    (fun z ↦ ramp_nonneg _ _ _) x
  have hvabs : |ramp 1 0 (u x)| = ramp 1 0 (u x) := abs_of_nonneg (ramp_nonneg _ _ _)
  refine hx1.trans ?_
  rw [hvabs]
  have : |ballCutoff p R x| * ‖rgrad (E := 𝔼 n) (fun z ↦ ramp 1 0 (u z)) x‖ ≤
      ‖rgrad (E := 𝔼 n) u x‖ := by
    calc _ ≤ 1 * ‖rgrad (E := 𝔼 n) (fun z ↦ ramp 1 0 (u z)) x‖ :=
          mul_le_mul_of_nonneg_right hφ (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hvr
  linarith

end Grad

end RicciGeometry
