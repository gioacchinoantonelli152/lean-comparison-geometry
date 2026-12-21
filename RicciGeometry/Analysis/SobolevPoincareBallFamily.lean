module

public import RicciGeometry.Analysis.SobolevPoincareLocal
public import RicciGeometry.Analysis.SobolevPoincareLocalConst
public import RicciGeometry.Analysis.SobolevPoincareBallExhaust

/-!
# Forms of Theorem 14.5 on a ball: exhaustion by smaller balls

* `sobolev_poincare_of_ball_family`: if the `L^q` oscillation inequality holds on every ball
  `B_ρ(p)`, `ρ < R`, with the constant `sobPoincConst n (kρ²)`, it holds on `B_R(p)` with the
  constant `sobPoincConst n (kR²)` (antitonicity of the constant, `exhaust_oscillation`), together
  with integrability of the left side. Used for smooth functions on the ball and for locally
  Lipschitz functions.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace RicciGeometry

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- The radii `R − R/(i+2) ↑ R` of the exhaustion. -/
theorem exhaustRadius_aux {R : ℝ} (hR : 0 < R) :
    Monotone (fun i : ℕ ↦ R - R / ((i : ℝ) + 2)) ∧ (∀ i : ℕ, 0 < R - R / ((i : ℝ) + 2)) ∧
      (∀ i : ℕ, R - R / ((i : ℝ) + 2) < R) ∧
      Tendsto (fun i : ℕ ↦ R - R / ((i : ℝ) + 2)) atTop (𝓝 R) := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · have h : (i : ℝ) + 2 ≤ j + 2 := by exact_mod_cast Nat.add_le_add_right hij 2
    exact sub_le_sub_left (div_le_div_of_nonneg_left hR.le (by positivity) h) _
  · have : R / ((i : ℝ) + 2) ≤ R / 2 :=
      div_le_div_of_nonneg_left hR.le (by norm_num) (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    linarith
  · have : 0 < R / ((i : ℝ) + 2) := by positivity
    linarith
  · have h0 : Tendsto (fun i : ℕ ↦ R / ((i : ℝ) + 2)) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds
        (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    simpa using (tendsto_const_nhds (x := R)).sub h0

/-- **Exhaustion of a ball**: the oscillation inequality on every `B_ρ(p)`,
`ρ < R`, with the constant `sobPoincConst n (kρ²)`, gives it on `B_R(p)` with `sobPoincConst n (kR²)`
together with integrability of the left side, for `u` and `|∇u|` integrable on `B_R(p)`. -/
theorem sobolev_poincare_of_ball_family [CompleteSpace M] [ConnectedSpace M] (hn : 2 ≤ n)
    {k : ℝ} (hk : k ≤ 0) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) {u : M → ℝ} (p : M)
    {R : ℝ} (hR : 0 < R) (hui : IntegrableOn u (eball p (ENNReal.ofReal R)) μ)
    (hgi : IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) u x‖) (eball p (ENNReal.ofReal R)) μ)
    (hball : ∀ ρ : ℝ, 0 < ρ → ρ < R →
      IntegrableOn (fun x ↦ |u x - ⨍ y in eball p (ENNReal.ofReal ρ), u y ∂μ| ^
        ((n : ℝ) / ((n : ℝ) - 1))) (eball p (ENNReal.ofReal ρ)) μ ∧
      (⨍ x in eball p (ENNReal.ofReal ρ),
          |u x - ⨍ y in eball p (ENNReal.ofReal ρ), u y ∂μ| ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ)
          ^ (((n : ℝ) - 1) / n) ≤
        sobPoincConst n (k * ρ ^ 2) * ρ *
          ⨍ x in eball p (ENNReal.ofReal ρ), ‖rgrad (E := 𝔼 n) u x‖ ∂μ) :
    IntegrableOn (fun x ↦ |u x - ⨍ y in eball p (ENNReal.ofReal R), u y ∂μ| ^
        ((n : ℝ) / ((n : ℝ) - 1))) (eball p (ENNReal.ofReal R)) μ ∧
      (⨍ x in eball p (ENNReal.ofReal R),
          |u x - ⨍ y in eball p (ENNReal.ofReal R), u y ∂μ| ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ)
          ^ (((n : ℝ) - 1) / n) ≤
        sobPoincConst n (k * R ^ 2) * R *
          ⨍ x in eball p (ENNReal.ofReal R), ‖rgrad (E := 𝔼 n) u x‖ ∂μ := by
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  obtain ⟨hmono, hρ0, hρR, hρt⟩ := exhaustRadius_aux hR
  set ρ : ℕ → ℝ := fun i ↦ R - R / ((i : ℝ) + 2) with hρd
  have hq : 1 ≤ (n : ℝ) / ((n : ℝ) - 1) := one_le_hedbergExp hn
  have e1 : (1 : ℝ) / ((n : ℝ) / ((n : ℝ) - 1)) = ((n : ℝ) - 1) / n := one_div_div _ _
  have hfin : μ (eball p (ENNReal.ofReal R)) ≠ ⊤ :=
    ((measure_mono eball_subset_closedEBall).trans_lt
      (isCompact_closedEBall_of_complete n p ENNReal.ofReal_ne_top).measure_lt_top).ne
  have hpos : μ (eball p (ENNReal.ofReal R)) ≠ 0 := (measure_eball_pos hμ p hR).ne'
  have hU : ⋃ i, eball p (ENNReal.ofReal (ρ i)) = eball p (ENNReal.ofReal R) := by
    refine subset_antisymm (iUnion_subset fun i ↦ eball_subset_eball
      (ENNReal.ofReal_le_ofReal (hρR i).le)) fun x hx ↦ ?_
    have hxl : edist x p < ENNReal.ofReal R := hx
    have hxt : edist x p ≠ ⊤ := ne_top_of_lt hxl
    have hd : (edist x p).toReal < R := by
      have := (ENNReal.toReal_lt_toReal hxt ENNReal.ofReal_ne_top).2 hxl
      rwa [ENNReal.toReal_ofReal hR.le] at this
    obtain ⟨i, hi⟩ := (hρt.eventually (lt_mem_nhds hd)).exists
    refine mem_iUnion.2 ⟨i, ?_⟩
    show edist x p < ENNReal.ofReal (ρ i)
    rw [← ENNReal.ofReal_toReal hxt]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hρ0 i])).2 hi
  have hmonoB : Monotone fun i ↦ eball p (ENNReal.ofReal (ρ i)) := fun i j hij ↦
    eball_subset_eball (ENNReal.ofReal_le_ofReal (hmono hij))
  have hmeas : ∀ i, MeasurableSet (eball p (ENNReal.ofReal (ρ i))) := fun i ↦
    isOpen_eball.measurableSet
  have hgt := tendsto_setAverage_exhaust hmonoB hmeas hU hfin hpos hgi
  set C := sobPoincConst n (k * R ^ 2) with hC
  have hs : Tendsto (fun i ↦ C * ρ i * ⨍ x in eball p (ENNReal.ofReal (ρ i)),
      ‖rgrad (E := 𝔼 n) u x‖ ∂μ) atTop
      (𝓝 (C * R * ⨍ x in eball p (ENNReal.ofReal R), ‖rgrad (E := 𝔼 n) u x‖ ∂μ)) :=
    (tendsto_const_nhds.mul hρt).mul hgt
  have key := exhaust_oscillation hmonoB hmeas hU hfin hpos hui hq hs
    (fun i ↦ (hball (ρ i) (hρ0 i) (hρR i)).1) (fun i ↦ by
      rw [e1]
      refine (hball (ρ i) (hρ0 i) (hρR i)).2.trans ?_
      have hav : 0 ≤ ⨍ x in eball p (ENNReal.ofReal (ρ i)), ‖rgrad (E := 𝔼 n) u x‖ ∂μ :=
        average_nonneg fun x ↦ norm_nonneg _
      have hCρ : sobPoincConst n (k * ρ i ^ 2) ≤ C := by
        refine sobPoincConst_antitoneOn hn ?_ ?_ ?_
        · exact mul_nonpos_of_nonpos_of_nonneg hk (sq_nonneg _)
        · exact mul_nonpos_of_nonpos_of_nonneg hk (sq_nonneg _)
        · have : ρ i ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (hρ0 i).le (hρR i).le 2
          nlinarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCρ (hρ0 i).le) hav)
  rw [e1] at key
  exact key

end RicciGeometry
