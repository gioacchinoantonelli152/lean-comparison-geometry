module

public import RicciGeometry.BV.PerimeterBallEstimate


/-!
# Corollary 15.10 (isoperimetric inequality for sets in a ball)

Lecture notes, p. 89. Under the assumptions of Theorem 15.8 (`M` complete and connected, `n ≥ 2`,
`Ric ≥ (n−1)k`, `k ≤ 0`, `d(p,y) = 3/2` for some `y`), every set `E ⊆ B_1(p)` of finite perimeter has
`P(E) ≥ C(n,k) |B_1(p)|^{1/n} |E|^{(n−1)/n}`, with `C = (dirichletSobConst n k)⁻¹`.

Proof (the "adapted carefully" of the notes): Definition 6.8
approximants `u_j` of `χ_E` with `∫|∇u_j| < T`; `w_j = cutoff · ramp(u_j)` vanishes on `B_{R/4}(y)`
and `(*)` at radius `2R` (`perimeter_ball_step`) gives `|E| ≤ |B_{2R}| (C R |B_{2R}|⁻¹ (T + (8/R)δ_j))^q + qδ_j`
with `δ_j → 0`; then `j → ∞` and `T ↓ P(E)`. `perimeter_ge_of_subset_ball_scaled` is the version on
`B_R(p)` with `d(p,y) = 3R/2`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace RicciGeometry

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- **Corollary 15.10, scaling version** (supporting): `E ⊆ B_R(p)` of finite perimeter, `d(p,y) = 3R/2`:
`C(n,kR²)⁻¹ R⁻¹ |B_R(p)|^{1/n} |E|^{(n-1)/n} ≤ P(E)`. -/
theorem perimeter_ge_of_subset_ball_scaled [CompleteSpace M] [ConnectedSpace M] (hn : 2 ≤ n)
    {k : ℝ} (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) {R : ℝ} (hR : 0 < R)
    (hy : ∃ y : M, edist p y = ENNReal.ofReal (3 * R / 2)) {E : Set M}
    (hEB : E ⊆ eball p (ENNReal.ofReal R)) (hE : HasFinitePerimeter n μ E) :
    (dirichletSobConst n (k * R ^ 2))⁻¹ * R⁻¹ * μ.real (eball p (ENNReal.ofReal R)) ^ ((1 : ℝ) / n) *
        μ.real E ^ (((n : ℝ) - 1) / n) ≤ (perimeter n μ E).toReal := by
  classical
  obtain ⟨y, hy⟩ := hy
  obtain ⟨hEm, -, hPfin⟩ := hasFinitePerimeter_iff.1 hE
  have hq : (1 : ℝ) ≤ (n : ℝ) / ((n : ℝ) - 1) := one_le_hedbergExp hn
  have hq0 : 0 < (n : ℝ) / ((n : ℝ) - 1) := by linarith
  set q := (n : ℝ) / ((n : ℝ) - 1) with hqd
  set B2 := eball p (ENNReal.ofReal (2 * R)) with hB2
  set B1 := eball p (ENNReal.ofReal R) with hB1
  set Kc := closedEBall p (ENNReal.ofReal (9 * R / 8)) with hKc
  set C := dirichletSobConst n (k * R ^ 2) with hC
  have hC0 : 0 < C := dirichletSobConst_pos _ _
  have hB2fin : μ B2 ≠ ⊤ := measure_eball_lt_top_of_connected hμ p (2 * R)
  have hV0 : 0 < μ.real B2 :=
    ENNReal.toReal_pos (measure_eball_pos hμ p (by positivity)).ne' hB2fin
  set V := μ.real B2 with hV
  set m := μ.real E with hm
  set P := (perimeter n μ E).toReal with hPd
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  have hKcpt : IsCompact Kc := isCompact_closedEBall_of_complete n p ENNReal.ofReal_ne_top
  have hKcm : MeasurableSet Kc := isClosed_closedEBall.measurableSet
  set χ : M → ℝ := E.indicator (1 : M → ℝ) with hχ
  have hχm : Measurable χ := measurable_one.indicator hEm
  have hχ0 : ∀ x, 0 ≤ χ x := fun x ↦ by by_cases h : x ∈ E <;> simp [hχ, h]
  have hχ1 : ∀ x, χ x ≤ 1 := fun x ↦ by by_cases h : x ∈ E <;> simp [hχ, h]
  -- the bound for each `T > P`
  have key : ∀ T : ℝ, P < T → m ≤ V * (C * R * (V⁻¹ * T)) ^ q := by
    intro T hT
    have hPT : perimeter n μ E < ENNReal.ofReal T := by
      rw [← ENNReal.ofReal_toReal hPfin.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hT
    obtain ⟨u, hu, hlt⟩ := exists_isLipApprox_lt (A := Set.univ) hPT
    simp only [Measure.restrict_univ] at hlt
    set v : ℕ → M → ℝ := fun j x ↦ ramp 1 0 (u j x) with hvd
    have hvc : ∀ j, Continuous (v j) := fun j ↦
      continuousOn_univ.1 (locallyLipschitzOn_ramp_comp one_pos 0 (hu.1 j)).continuousOn
    set δ : ℕ → ℝ := fun j ↦ ∫ x in Kc, ‖v j x - χ x‖ ∂μ with hδd
    have hδ : Tendsto δ atTop (𝓝 0) := by
      have h1 : Tendsto (fun j ↦ ∫⁻ x in Kc, ‖v j x - χ x‖ₑ ∂μ) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (hu.2 Kc (Set.subset_univ _) hKcpt) (fun _ ↦ zero_le) fun j ↦ lintegral_mono fun x ↦ ?_
        have h := (lipschitzWith_ramp one_pos 0).dist_le_mul (u j x) (χ x)
        have hrampχ : ramp 1 0 (χ x) = χ x := by
          by_cases h : x ∈ E <;> simp [hχ, h, ramp]
        rw [hrampχ] at h
        simp only [inv_one, Real.toNNReal_one, NNReal.coe_one, one_mul, Real.dist_eq] at h
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs, hvd] using h)
      have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
      rw [ENNReal.toReal_zero] at h2
      refine h2.congr fun j ↦ ?_
      exact (integral_norm_eq_lintegral_enorm
        ((hvc j).aestronglyMeasurable.sub hχm.aestronglyMeasurable)).symm
    have hstep : ∀ j, m ≤ V * (C * R * (V⁻¹ * (T + 8 / R * δ j))) ^ q + q * δ j := fun j ↦
      perimeter_ball_step hn hk hRic hμ hR hy hEm hEB (hu.1 j) (hlt j)
    have hlim : Tendsto (fun j ↦ V * (C * R * (V⁻¹ * (T + 8 / R * δ j))) ^ q + q * δ j) atTop
        (𝓝 (V * (C * R * (V⁻¹ * (T + 8 / R * 0))) ^ q + q * 0)) := by
      refine Tendsto.add (Tendsto.const_mul _ ?_) (hδ.const_mul _)
      exact Tendsto.rpow_const (tendsto_const_nhds.mul (tendsto_const_nhds.mul
        (tendsto_const_nhds.add (hδ.const_mul _)))) (Or.inr hq0.le)
    have := ge_of_tendsto hlim (Eventually.of_forall hstep)
    simpa using this
  -- let `T ↓ P`
  have hαeq : ∀ ε : ℝ, 0 < ε → V * (C * R * (V⁻¹ * (P + ε))) ^ q =
      V * (C * R * V⁻¹) ^ q * (P + ε) ^ q + 0 := fun ε hε ↦ by
    rw [← mul_assoc, Real.mul_rpow (by positivity) (by positivity), mul_assoc, add_zero]
    ring_nf
  have hmP : m ≤ V * (C * R * V⁻¹) ^ q * P ^ q + 0 := by
    refine le_of_forall_pos_le_rpow hq0 fun ε hε ↦ ?_
    rw [← hαeq ε hε]
    exact key (P + ε) (by linarith)
  rw [add_zero] at hmP
  -- algebra
  have hs : ((n : ℝ) - 1) / n * q = 1 := by
    have : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [hqd]; field_simp
  have hs0 : 0 ≤ ((n : ℝ) - 1) / n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_nonneg (by linarith) (by linarith)
  have hm0 : 0 ≤ m := measureReal_nonneg
  have hA0 : 0 ≤ C * R * V⁻¹ := by positivity
  set X := C * R * V⁻¹ * P with hX
  have hX0 : 0 ≤ X := by positivity
  have hmP' : m ≤ V * X ^ q := by
    rw [hX, Real.mul_rpow hA0 hP0, ← mul_assoc]; exact hmP
  have h1 : m ^ (((n : ℝ) - 1) / n) ≤ V ^ (((n : ℝ) - 1) / n) * X := by
    have := Real.rpow_le_rpow hm0 hmP' hs0
    rwa [Real.mul_rpow hV0.le (Real.rpow_nonneg hX0 _), ← Real.rpow_mul hX0, mul_comm q, hs,
      Real.rpow_one] at this
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hVV : V ^ ((1 : ℝ) / n) * V ^ (((n : ℝ) - 1) / n) = V := by
    rw [← Real.rpow_add hV0]
    have : (1 : ℝ) / n + ((n : ℝ) - 1) / n = 1 := by field_simp; ring
    rw [this, Real.rpow_one]
  have hV1V : μ.real B1 ≤ V :=
    measureReal_mono (eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith))) hB2fin
  have hV1 : μ.real B1 ^ ((1 : ℝ) / n) ≤ V ^ ((1 : ℝ) / n) :=
    Real.rpow_le_rpow measureReal_nonneg hV1V (by positivity)
  have h2 : V ^ ((1 : ℝ) / n) * m ^ (((n : ℝ) - 1) / n) ≤ C * R * P := by
    calc V ^ ((1 : ℝ) / n) * m ^ (((n : ℝ) - 1) / n)
        ≤ V ^ ((1 : ℝ) / n) * (V ^ (((n : ℝ) - 1) / n) * X) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hV0.le _)
      _ = (V ^ ((1 : ℝ) / n) * V ^ (((n : ℝ) - 1) / n)) * X := by ring
      _ = V * X := by rw [hVV]
      _ = C * R * P := by rw [hX]; field_simp
  have hCR : 0 ≤ C⁻¹ * R⁻¹ := by positivity
  calc C⁻¹ * R⁻¹ * μ.real B1 ^ ((1 : ℝ) / n) * m ^ (((n : ℝ) - 1) / n)
      ≤ C⁻¹ * R⁻¹ * V ^ ((1 : ℝ) / n) * m ^ (((n : ℝ) - 1) / n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV1 hCR)
          (Real.rpow_nonneg hm0 _)
    _ = C⁻¹ * R⁻¹ * (V ^ ((1 : ℝ) / n) * m ^ (((n : ℝ) - 1) / n)) := by ring
    _ ≤ C⁻¹ * R⁻¹ * (C * R * P) := mul_le_mul_of_nonneg_left h2 hCR
    _ = P := by field_simp

/-- **Corollary 15.10** (lecture notes, p. 89): under the assumptions of Theorem 15.8, for a set
`E ⊆ B_1(p)` of finite perimeter, `P(E) ≥ C(n,k) |B_1(p)|^{1/n} |E|^{(n-1)/n}` with
`C(n,k) = (dirichletSobConst n k)⁻¹`. -/
theorem perimeter_ge_of_subset_ball [CompleteSpace M] [ConnectedSpace M] (hn : 2 ≤ n) {k : ℝ}
    (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) (hy : ∃ y : M, edist p y = ENNReal.ofReal (3 / 2))
    {E : Set M} (hEB : E ⊆ eball p 1) (hE : HasFinitePerimeter n μ E) :
    (dirichletSobConst n k)⁻¹ * μ.real (eball p 1) ^ ((1 : ℝ) / n) *
        μ.real E ^ (((n : ℝ) - 1) / n) ≤ (perimeter n μ E).toReal := by
  have hy' : ∃ y : M, edist p y = ENNReal.ofReal (3 * 1 / 2) := by
    obtain ⟨y, hy⟩ := hy
    exact ⟨y, by rw [hy]; norm_num⟩
  have h := perimeter_ge_of_subset_ball_scaled hn hk hRic hμ p one_pos hy' (by simpa using hEB) hE
  simpa using h

end RicciGeometry
