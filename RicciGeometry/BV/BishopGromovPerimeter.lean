module

public import RicciGeometry.BV.BishopGromovPerimeterAux

/-!
# Theorem 8.5 (i) for perimeters of balls

Lecture notes, Theorem 8.5 (pp. 45--49).  For `M` complete and connected, `Ric ≥ (n - 1) k`,
`μ` the Riemannian volume, `p ∈ M`, `S = modelArea n k`, `P(B_r(p)) = perimeter n μ (eball p r)`:

* `antitoneOn_perimeter_eball_div_modelArea`: `r ↦ P(B_r(p)) / S(r)` is nonincreasing on `(0, T_k)`;
* `tendsto_perimeter_eball_div_modelArea`: `P(B_r(p)) / S(r) → 1` as `r → 0⁺`;
* `perimeter_eball_le_modelArea`: `P(B_r(p)) ≤ S(r)` for `0 < r ≤ T_k` (endpoint included).

Proof.  The upper bound at every radius `R` is `perimeter_eball_le_of_polar_le`: good radii
`t_j ↑ R` (Lipschitz coarea, `exists_perimeter_eball_le_polar`) with `P(B_{t_j}) ≲ c S(R)`, and
lower semicontinuity of the perimeter.  The input `P_pol ≤ c S` on `(r, R)` is the calibration
lower bound `P_pol(τ)/S(τ) ≤ P(B_r)/S(r)` or the Bishop bound `P_pol ≤ S`.

These are stated for `1 ≤ n`; dimension one uses the calibration input for `m = 0`
(`laplacianComparison_distrib_of_notMem_tsupport`).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology Real

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace RicciGeometry

section Succ

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M] {μ : Measure M}
  {p : M} {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))}

/-- **Upper bound from the polar perimeter.**  If `P_pol τ ≤ c g(τ)` for `τ ∈ (r, R)`, with `g`
continuous and `c < ∞`, then `P(B_R(p)) ≤ c g(R)`. -/
theorem perimeter_eball_le_of_polar_le (hμ : IsRiemannianVolume (m + 1) M μ)
    (hL : IsOrthonormalCoord p L) {g : ℝ → ℝ} (hg : Continuous g) {r R : ℝ} (hr : 0 ≤ r)
    (hrR : r < R) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hP : ∀ τ ∈ Ioo r R, polarPerimeter p L τ ≤ c * ENNReal.ofReal (g τ)) :
    perimeter (m + 1) μ (eball p (ENNReal.ofReal R)) ≤ c * ENNReal.ofReal (g R) := by
  have hR : 0 < R := hr.trans_lt hrR
  have key : ∀ j : ℕ, ∃ s : ℝ, R - 1 / ((j : ℝ) + 1) < s ∧ s < R ∧
      perimeter (m + 1) μ (eball p (ENNReal.ofReal s)) ≤
        c * ENNReal.ofReal (g R + 1 / ((j : ℝ) + 1)) + ENNReal.ofReal (1 / ((j : ℝ) + 1)) := by
    intro j
    set η : ℝ := 1 / ((j : ℝ) + 1) with hη
    have hη0 : 0 < η := by positivity
    obtain ⟨δ, hδ, hgδ⟩ := Metric.continuousAt_iff.1 hg.continuousAt η hη0
    have hmin : 0 < min δ η := lt_min hδ hη0
    set a : ℝ := max (max r (R - min δ η)) (R / 2) with ha
    have ha0 : 0 < a := lt_max_of_lt_right (by positivity)
    have haR : a < R := max_lt (max_lt hrR (by linarith)) (by linarith)
    have hrA : r ≤ a := (le_max_left _ _).trans (le_max_left _ _)
    have hRA : R - min δ η ≤ a := (le_max_right _ _).trans (le_max_left _ _)
    have hbd : ∀ τ ∈ Ioo a R, polarPerimeter p L τ ≤ c * ENNReal.ofReal (g R + η) := by
      intro τ hτ
      refine (hP τ ⟨lt_of_le_of_lt hrA hτ.1, hτ.2⟩).trans
        (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_))
      have h1 := hgδ (show dist τ R < δ by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hτ.1, hτ.2, min_le_left δ η])
      rw [Real.dist_eq, abs_lt] at h1
      linarith [h1.2]
    obtain ⟨s, hs, hsb⟩ := exists_perimeter_eball_le_polar hμ hL ha0 haR
      (K := c * ENNReal.ofReal (g R + η)) (ε := ENNReal.ofReal η)
      (ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top) (ENNReal.ofReal_pos.2 hη0).ne' hbd
    exact ⟨s, by linarith [hs.1, min_le_right δ η], hs.2, hsb⟩
  choose s hs1 hs2 hs3 using key
  have hεt : Tendsto (fun j : ℕ ↦ 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto s atTop (𝓝 R) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using (tendsto_const_nhds (x := R)).sub hεt) tendsto_const_nhds
      (fun j ↦ (hs1 j).le) (fun j ↦ (hs2 j).le)
  have hb : Tendsto (fun j : ℕ ↦ c * ENNReal.ofReal (g R + 1 / ((j : ℝ) + 1)) +
      ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 (c * ENNReal.ofReal (g R) + 0)) := by
    have h1 : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (g R + 1 / ((j : ℝ) + 1))) atTop
        (𝓝 (ENNReal.ofReal (g R))) := by
      simpa [Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto _).comp ((tendsto_const_nhds (x := g R)).add hεt)
    have h2 : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hεt
    exact (ENNReal.Tendsto.const_mul h1 (Or.inr hc)).add h2
  calc perimeter (m + 1) μ (eball p (ENNReal.ofReal R))
      ≤ liminf (fun j ↦ perimeter (m + 1) μ (eball p (ENNReal.ofReal (s j)))) atTop :=
        perimeter_eball_le_liminf_of_tendsto hμ p (fun j ↦ (hs2 j).le) hlim
    _ ≤ liminf (fun j : ℕ ↦ c * ENNReal.ofReal (g R + 1 / ((j : ℝ) + 1)) +
        ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop := liminf_le_liminf (Eventually.of_forall hs3)
    _ = c * ENNReal.ofReal (g R) + 0 := hb.liminf_eq
    _ = c * ENNReal.ofReal (g R) := add_zero _

/-- `P(B_R(p)) ≤ S(R)` for `0 < R ≤ T_κ` (`n = m + 1`, `Ric ≥ m κ`). -/
theorem perimeter_eball_le_modelArea_succ {κ : ℝ} (hRic : RicciGE (m + 1) M (m * κ))
    (hμ : IsRiemannianVolume (m + 1) M μ) (p : M) {R : ℝ} (hR : 0 < R)
    (hκ : κ ≤ 0 ∨ R ≤ π / √κ) :
    perimeter (m + 1) μ (eball p (ENNReal.ofReal R)) ≤ ENNReal.ofReal (modelArea (m + 1) κ R) := by
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := m + 1) p
  have := perimeter_eball_le_of_polar_le hμ hL (continuous_modelArea (m + 1) κ) le_rfl hR
    (c := 1) ENNReal.one_ne_top fun τ hτ ↦ ?_
  · simpa using this
  · have hS := modelArea_pos_anyK (Nat.add_one_pos m) hτ.1 (hκ.imp_right fun h ↦ hτ.2.trans_le h)
    exact (ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hS).ne' ENNReal.ofReal_ne_top).1
      (polarPerimeter_div_modelArea_le_one hRic hL τ)

/-- Theorem 8.5 (i) for `n = m + 1`. -/
theorem antitoneOn_perimeter_eball_div_modelArea_succ {κ : ℝ}
    (hRic : RicciGE (m + 1) M (m * κ)) (hμ : IsRiemannianVolume (m + 1) M μ) (p : M) :
    AntitoneOn (fun r ↦ perimeter (m + 1) μ (eball p (ENNReal.ofReal r)) /
      ENNReal.ofReal (modelArea (m + 1) κ r)) {r | 0 < r ∧ (κ ≤ 0 ∨ r < π / √κ)} := by
  intro r hr R hR hrR
  rcases hrR.eq_or_lt with rfl | hlt
  · exact le_rfl
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := m + 1) p
  have hSr : 0 < modelArea (m + 1) κ r := modelArea_pos_anyK (Nat.add_one_pos m) hr.1 hr.2
  have hSR : 0 < modelArea (m + 1) κ R := modelArea_pos_anyK (Nat.add_one_pos m) hR.1 hR.2
  have hSr0 : ENNReal.ofReal (modelArea (m + 1) κ r) ≠ 0 := (ENNReal.ofReal_pos.2 hSr).ne'
  have hSR0 : ENNReal.ofReal (modelArea (m + 1) κ R) ≠ 0 := (ENNReal.ofReal_pos.2 hSR).ne'
  show perimeter (m + 1) μ (eball p (ENNReal.ofReal R)) / ENNReal.ofReal (modelArea (m + 1) κ R) ≤
    perimeter (m + 1) μ (eball p (ENNReal.ofReal r)) / ENNReal.ofReal (modelArea (m + 1) κ r)
  by_cases hQ : perimeter (m + 1) μ (eball p (ENNReal.ofReal r)) = ⊤
  · rw [hQ, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]; exact le_top
  have hc : perimeter (m + 1) μ (eball p (ENNReal.ofReal r)) /
      ENNReal.ofReal (modelArea (m + 1) κ r) ≠ ⊤ := ENNReal.div_ne_top hQ hSr0
  have hcore := perimeter_eball_le_of_polar_le hμ hL (continuous_modelArea (m + 1) κ) hr.1.le hlt hc
    fun τ hτ ↦ by
      have hSτ := modelArea_pos_anyK (Nat.add_one_pos m) (hr.1.trans hτ.1)
        (hR.2.imp_right fun h ↦ hτ.2.trans h)
      exact (ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hSτ).ne' ENNReal.ofReal_ne_top).1
        (polarPerimeter_div_le_perimeter_div hRic hμ hL hr.1 hτ.1
          (hR.2.imp_right fun h ↦ hτ.2.trans h))
  exact (ENNReal.div_le_iff hSR0 ENNReal.ofReal_ne_top).2 hcore

/-- Theorem 8.5 (i) limit, for `n = m + 1`. -/
theorem tendsto_perimeter_eball_div_modelArea_succ {κ : ℝ}
    (hRic : RicciGE (m + 1) M (m * κ)) (hμ : IsRiemannianVolume (m + 1) M μ) (p : M) :
    Tendsto (fun r ↦ perimeter (m + 1) μ (eball p (ENNReal.ofReal r)) /
      ENNReal.ofReal (modelArea (m + 1) κ r)) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := m + 1) p
  have hwin : ∀ᶠ r in 𝓝[>] (0 : ℝ), κ ≤ 0 ∨ r < π / √κ := by
    rcases le_or_gt κ 0 with hκ | hκ
    · exact Eventually.of_forall fun _ ↦ Or.inl hκ
    · have : (0 : ℝ) < π / √κ := by positivity
      filter_upwards [Ioo_mem_nhdsGT this] with r hr using Or.inr hr.2
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨τ, ⟨hcτ, hτw⟩, hτ0⟩ := (((tendsto_polarPerimeter_div_modelArea hRic hμ hL).eventually
      (lt_mem_nhds hc)).and hwin |>.and self_mem_nhdsWithin).exists
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < τ from hτ0)] with r hr
    exact hcτ.trans_le (polarPerimeter_div_le_perimeter_div hRic hμ hL hr.1 hr.2 hτw)
  · filter_upwards [hwin, self_mem_nhdsWithin] with r hrw hr0
    have hr0' : 0 < r := hr0
    refine lt_of_le_of_lt ?_ hc
    refine ENNReal.div_le_of_le_mul ?_
    simpa using perimeter_eball_le_modelArea_succ hRic hμ p hr0' (hrw.imp_right le_of_lt)

end Succ

section General

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M]

/-- **Theorem 8.5 (i)** (p. 45), perimeter form: `r ↦ P(B_r(p)) / S(n, k, r)` is nonincreasing on
`(0, T_k)`.  Stated for `1 ≤ n`. -/
theorem antitoneOn_perimeter_eball_div_modelArea (hn : 1 ≤ n) {k : ℝ}
    (hRic : RicciGE n M ((n - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M) :
    AntitoneOn (fun r ↦ perimeter n μ (eball p (ENNReal.ofReal r)) / ENNReal.ofReal (modelArea n k r))
      {r | 0 < r ∧ (k ≤ 0 ∨ r < Real.pi / √k)} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact antitoneOn_perimeter_eball_div_modelArea_succ (ricciGE_succ_iff.2 hRic) hμ p

/-- **Theorem 8.5 (i), limit** (p. 45), perimeter form: `P(B_r(p)) / S(n, k, r) → 1` as `r → 0⁺`.
Stated for `1 ≤ n`. -/
theorem tendsto_perimeter_eball_div_modelArea (hn : 1 ≤ n) {k : ℝ}
    (hRic : RicciGE n M ((n - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M) :
    Tendsto (fun r ↦ perimeter n μ (eball p (ENNReal.ofReal r)) / ENNReal.ofReal (modelArea n k r))
      (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact tendsto_perimeter_eball_div_modelArea_succ (ricciGE_succ_iff.2 hRic) hμ p

/-- **Theorem 8.5 (i), "in particular"** (p. 45), perimeter form: `P(B_r(p)) ≤ S(n, k, r)` for `0 < r ≤ T_k`
(endpoint included).  Stated for `1 ≤ n`. -/
theorem perimeter_eball_le_modelArea (hn : 1 ≤ n) {k : ℝ}
    (hRic : RicciGE n M ((n - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M)
    {r : ℝ} (hr : 0 < r) (hrk : k ≤ 0 ∨ r ≤ Real.pi / √k) :
    perimeter n μ (eball p (ENNReal.ofReal r)) ≤ ENNReal.ofReal (modelArea n k r) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact perimeter_eball_le_modelArea_succ (ricciGE_succ_iff.2 hRic) hμ p hr hrk

end General

end RicciGeometry
