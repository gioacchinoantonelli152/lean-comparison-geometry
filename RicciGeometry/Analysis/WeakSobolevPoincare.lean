module

public import RicciGeometry.Analysis.HedbergWeakClosed
public import RicciGeometry.Comparison.BallMassBound
public import RicciGeometry.Comparison.BallMassBoundPoincare
public import RicciGeometry.Comparison.ComponentReduction
public import RicciGeometry.Analysis.Poincare
public import IntermediateCurvature.Geometry.SegmentDomain
public import IntermediateCurvature.Geometry.SegmentInequality3
public import IntermediateCurvature.Analysis.Prop31Aux

/-!
# Lemma 14.9 (weak Sobolev–Poincaré inequality)

Lecture notes, p. 85. For `M` complete, connected, `Ric ≥ (n − 1)k`, `k ≤ 0`, `n ≥ 2`, `u` smooth,
`R > 0`, `t > 0`:
`t^{n/(n-1)} |{x ∈ B_R(p) : |u(x) − u_{B_{R/8}(p)}| > t}| ≤ C R^{n/(n-1)} |B_R(p)| (⨍_{B_R(p)} |∇u|)^{n/(n-1)}`
with `C = weakSobConst n (k R²)`. The proof discharges every abstract hypothesis of
`hedberg_weak_type_closed` from the Bishop–Gromov estimates, the Poincaré inequality of
Corollary 14.3 with its antitone constant, and the existence of unit segments.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature
open scoped ENNReal NNReal Manifold ContDiff

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace RicciGeometry

/-- The constant of Lemma 14.9 as a function of `n` and `a = k R²`: the constant produced by
`hedberg_weak_type_closed` with `D = 2ⁿ cosh(√(−64a))ⁿ⁻¹`, `K = massConst' n a · 16ⁿ`,
`C = poincareConst n a`, `Cm = massConst n a`. -/
def weakSobConst (n : ℕ) (a : ℝ) : ℝ :=
  (2 ^ n * Real.cosh √(-64 * a) ^ (n - 1)) ^ 2 *
    ((9 * (massConst' n a * 16 ^ n) * poincareConst n a *
        (massConst' n a * 16 ^ n) ^ (1 - 1 / (n : ℝ))) ^ hedbergExp n *
      massConst n a ^ (hedbergExp n - 1))

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

theorem massConst'_nonneg (n : ℕ) (a : ℝ) : 0 ≤ massConst' n a :=
  mul_nonneg (by positivity) (pow_nonneg (Real.cosh_pos _).le _)

theorem massConst_nonneg' (n : ℕ) (a : ℝ) : 0 ≤ massConst n a :=
  mul_nonneg (by positivity) (pow_nonneg (Real.cosh_pos _).le _)

include n in
/-- Unit segments to `p` exist on a connected complete manifold. -/
theorem hedbergSegments_of_connected [CompleteSpace M] [ConnectedSpace M] (p : M) (R : ℝ) :
    HedbergSegments p R := by
  intro x _
  obtain ⟨v, hv, hx⟩ := exists_mem_segDom_expMap_eq (E := 𝔼 n) x p
  have hγ := isUnitSegment_expMap (E := 𝔼 n) hv
  rw [hx] at hγ
  obtain ⟨γ, h0, hD, hiso⟩ : ∃ γ : ℝ → M, IsUnitSegment x p γ := ⟨_, hγ⟩
  exact ⟨γ, h0, hD, hiso⟩

/-- **Lemma 14.9 (weak Sobolev–Poincaré inequality)** (lecture notes, p. 85). Let `(Mⁿ, g)`,
`n ≥ 2`, be complete and connected with `Ric ≥ (n − 1)k`, `k ≤ 0`, `μ` its Riemannian volume,
`u` smooth, `R > 0`. Then for all `t > 0`,
`t^{n/(n-1)} |{x ∈ B_R(p) : |u(x) − u_{B_{R/8}(p)}| > t}| ≤
  C R^{n/(n-1)} |B_R(p)| (⨍_{B_R(p)} |∇u|)^{n/(n-1)}`,
`C = weakSobConst n (k R²)`. -/
theorem weak_sobolev_poincare [CompleteSpace M] [ConnectedSpace M] (hn : 2 ≤ n) {k : ℝ}
    (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ)
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ u) (p : M) {R : ℝ} (hR : 0 < R)
    {t : ℝ} (ht : 0 < t) :
    t ^ ((n : ℝ) / ((n : ℝ) - 1)) *
        μ.real {x | x ∈ eball p (ENNReal.ofReal R) ∧
          t < |u x - ⨍ y in eball p (ENNReal.ofReal (R / 8)), u y ∂μ|} ≤
      weakSobConst n (k * R ^ 2) * R ^ ((n : ℝ) / ((n : ℝ) - 1)) *
        μ.real (eball p (ENNReal.ofReal R)) *
        (⨍ x in eball p (ENNReal.ofReal R), ‖rgrad (E := 𝔼 n) u x‖ ∂μ) ^
          ((n : ℝ) / ((n : ℝ) - 1)) := by
  have hn1 : 1 ≤ n := by omega
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set a := k * R ^ 2 with ha
  set g : M → ℝ := fun x ↦ ‖rgrad (E := 𝔼 n) u x‖ with hg
  have ha0 : a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk (sq_nonneg _)
  have hcpt : ∀ (z : M) (r : ℝ), IsCompact (closedEBall z (ENNReal.ofReal r)) := fun z r ↦
    isCompact_closedEBall_of_complete n z ENNReal.ofReal_ne_top
  have hfinb : ∀ (z : M) (r : ℝ), μ (eball z (ENNReal.ofReal r)) ≠ ⊤ := fun z r ↦
    ((measure_mono eball_subset_closedEBall).trans_lt (hcpt z r).measure_lt_top).ne
  have hgc : Continuous g := continuous_norm_rgrad hu
  have hC0 : 0 ≤ poincareConst n a := (poincareConst_pos n a).le
  have hCm0 := massConst_nonneg' n a
  have hK0 := massConst'_nonneg n a
  have hKn : 0 ≤ massConst' n a * 16 ^ n := by positivity
  have hD0 : 0 ≤ 2 ^ n * Real.cosh √(-64 * a) ^ (n - 1) :=
    mul_nonneg (by positivity) (pow_nonneg (Real.cosh_pos _).le _)
  have hseg := hedbergSegments_of_connected (n := n) p R
  have hfin : HedbergFinite μ p R := fun z _ r hr _ ↦
    ⟨(measure_eball_pos hμ z hr).ne', hfinb z r⟩
  have hmass : HedbergMass μ p R (massConst' n a * 16 ^ n).toNNReal := by
    intro z _ w _ σ r hr hrσ hσ16 hσR hzw
    have h := measure_eball_two_mul_le_of_edist_le hn1 hk hRic hμ hzw
      (by linarith : σ ≤ 2 * R) hr hrσ
    refine h.trans (mul_le_mul' ?_ le_rfl)
    show ENNReal.ofReal _ ≤ ENNReal.ofReal _
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hK0)
    have hσ0 : 0 < σ := hr.trans_le hrσ
    exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hr).2 (by linarith)) n
  have hL : HedbergLower μ p R n (massConst n a) := fun y hy r hr hrR ↦
    measure_eball_le_massConst_mul hn1 hk hRic hμ hR hy hr (by linarith)
  have hP : HedbergPoincare μ p R u g (poincareConst n a) := by
    intro z r hr hrR _
    refine ⟨((hu.continuous.continuousOn.integrableOn_compact (hcpt z r)).mono_set
      eball_subset_closedEBall), ?_⟩
    refine (poincare_one_one hn1 hk hRic hμ hu z hr).trans ?_
    have hA : 0 ≤ ⨍ x in eball z (ENNReal.ofReal (2 * r)), g x ∂μ :=
      average_nonneg (fun _ ↦ norm_nonneg _)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hr.le) hA
    refine poincareConst_antitoneOn n ?_ (mul_nonpos_of_nonpos_of_nonneg hk (sq_nonneg _))
    rw [ha]
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hr.le hrR 2) hk
  have hgi : IntegrableOn g (eball p (ENNReal.ofReal R)) μ :=
    (hgc.continuousOn.integrableOn_compact (hcpt p R)).mono_set eball_subset_closedEBall
  have hD : ∀ x : M, ∀ s : ℝ, 0 < s → s ≤ 4 * R →
      μ (eball x (ENNReal.ofReal (2 * s))) ≤
        ((2 ^ n * Real.cosh √(-64 * a) ^ (n - 1)).toNNReal : ℝ≥0∞) *
          μ (eball x (ENNReal.ofReal s)) := by
    intro x s hs hsR
    have h := measure_eball_two_mul_le hn1 hk hRic hμ x hs hsR
    have e : doublingConst n k (4 * R) = 2 ^ n * Real.cosh √(-64 * a) ^ (n - 1) := by
      rw [doublingConst, ha, show -k * (2 * (4 * R)) ^ 2 = -64 * (k * R ^ 2) by ring]
    rw [e] at h
    exact h
  have h := hedberg_weak_type_closed (n := n) hn hC0 hR hseg hfin hmass hL hP
    (fun y ↦ norm_nonneg _) hgi (fun x _ ↦ hu.continuous.continuousAt) hD ht
  have hA : 0 ≤ ⨍ y in eball p (ENNReal.ofReal R), g y ∂μ :=
    average_nonneg (fun _ ↦ norm_nonneg _)
  simp only [Real.coe_toNNReal _ hKn, Real.coe_toNNReal _ hD0] at h
  have hRHS : 0 ≤ (2 ^ n * Real.cosh √(-64 * a) ^ (n - 1)) ^ 2 *
      ((9 * (massConst' n a * 16 ^ n) * poincareConst n a *
        (massConst' n a * 16 ^ n) ^ (1 - 1 / (n : ℝ))) ^ hedbergExp n *
        massConst n a ^ (hedbergExp n - 1)) * R ^ hedbergExp n *
        μ.real (eball p (ENNReal.ofReal R)) *
        (⨍ y in eball p (ENNReal.ofReal R), g y ∂μ) ^ hedbergExp n := by
    have := measureReal_nonneg (μ := μ) (s := eball p (ENNReal.ofReal R))
    positivity
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _),
    ENNReal.toReal_ofReal hRHS] at h'
  rw [measureReal_def]
  refine h'.trans (le_of_eq ?_)
  unfold weakSobConst hedbergExp
  ring

end RicciGeometry
