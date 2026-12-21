module

public import RicciGeometry.BV.BishopGromovRigidity
public import RicciGeometry.Comparison.RigidityDimOneCut

/-!
# Bishop–Gromov rigidity in dimension one: equality in Theorem 8.5 (i), (iv), (v)

Lecture notes, Theorem 8.5, equality clauses (pp. 47--49), case `n = 1`.
The statements are those of `BV/BishopGromovRigidity.lean` with `n = 1` (`RicciGE 1 M (0 * k)` is
vacuous; it is kept, as in `Comparison/BishopGromovDimOne.lean`).  The proofs are those of the
`_succ` theorems with the dimension-one core
`isModelBall_of_polarPerimeter_div_const_dimOne` (the two cut times agree, so a positive constant
polar ratio forces both to be `≥ b`).

The `_of_one_le` theorems combine these with the `n ≥ 2` theorems.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology Real

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace RicciGeometry

section One

variable {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 1) M]
  [IsManifold 𝓘(ℝ, 𝔼 1) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 1) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 1) ∞ (𝔼 1)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 1) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 1) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M] {μ : Measure M} {κ : ℝ}

/-- Equality in 8.5 (i), `n = 1`. -/
theorem isModelBall_of_perimeter_ratio_eq_dimOne (hRic : RicciGE 1 M (0 * κ))
    (hμ : IsRiemannianVolume 1 M μ) (p : M) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hR : κ ≤ 0 ∨ R < π / √κ)
    (heq : perimeter 1 μ (eball p (ENNReal.ofReal r)) /
        ENNReal.ofReal (modelArea 1 κ r) =
      perimeter 1 μ (eball p (ENNReal.ofReal R)) /
        ENNReal.ofReal (modelArea 1 κ R))
    (hpos : perimeter 1 μ (eball p (ENNReal.ofReal R)) /
        ENNReal.ofReal (modelArea 1 κ R) ≠ 0) :
    ∀ L' : (𝔼 1) ≃L[ℝ] (𝔼 1), IsOrthonormalCoord p L' → IsModelBall κ R p L' := by
  have hRic' : RicciGE (0 + 1) M (((0 : ℕ) : ℝ) * κ) := by simpa using hRic
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := 1) p
  refine isModelBall_of_polarPerimeter_div_const_dimOne (m := 0) rfl hL hr.le hrR hpos fun t ht ↦ ?_
  have hwt : κ ≤ 0 ∨ t < π / √κ := hR.imp_right fun h ↦ ht.2.trans h
  exact le_antisymm
    ((polarPerimeter_div_le_perimeter_div hRic' hμ hL hr ht.1 hwt).trans_eq heq)
    (perimeter_eball_div_le_polar_div hRic' hμ hL (hr.trans ht.1) ht.2 hR)

/-- Equality in the first inequality of 8.5 (iv), `n = 1`. -/
theorem isModelBall_of_perimeter_eq_annulus_ratio_dimOne
    (hRic : RicciGE 1 M (0 * κ)) (hμ : IsRiemannianVolume 1 M μ) (p : M)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h₁₂ : r₁ < r₂) (hr₂ : κ ≤ 0 ∨ r₂ < π / √κ)
    (heq : perimeter 1 μ (eball p (ENNReal.ofReal r₂)) /
        ENNReal.ofReal (modelArea 1 κ r₂) =
      (μ (eball p (ENNReal.ofReal r₂)) - μ (eball p (ENNReal.ofReal r₁))) /
        ENNReal.ofReal (volModel 1 κ r₂ - volModel 1 κ r₁))
    (hpos : perimeter 1 μ (eball p (ENNReal.ofReal r₂)) /
        ENNReal.ofReal (modelArea 1 κ r₂) ≠ 0) :
    ∀ L' : (𝔼 1) ≃L[ℝ] (𝔼 1), IsOrthonormalCoord p L' → IsModelBall κ r₂ p L' := by
  have hRic' : RicciGE (0 + 1) M (((0 : ℕ) : ℝ) * κ) := by simpa using hRic
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := 1) p
  have hΔ := volModel_sub_pos_anyK (κ := κ) (Nat.add_one_pos 0) hr₁.le h₁₂ hr₂
  have hΔ0 : ENNReal.ofReal (volModel 1 κ r₂ - volModel 1 κ r₁) ≠ 0 :=
    (ENNReal.ofReal_pos.2 hΔ).ne'
  have hQtop : perimeter 1 μ (eball p (ENNReal.ofReal r₂)) /
      ENNReal.ofReal (modelArea 1 κ r₂) ≠ ⊤ := by
    rw [heq]
    exact ENNReal.div_ne_top
      (ne_top_of_le_ne_top (measure_eball_ne_top_aux hμ p r₂) tsub_le_self) hΔ0
  have hint : μ (eball p (ENNReal.ofReal r₂)) - μ (eball p (ENNReal.ofReal r₁)) ≤
      perimeter 1 μ (eball p (ENNReal.ofReal r₂)) /
        ENNReal.ofReal (modelArea 1 κ r₂) *
      ENNReal.ofReal (volModel 1 κ r₂ - volModel 1 κ r₁) := by
    rw [heq, ENNReal.div_mul_cancel hΔ0 ENNReal.ofReal_ne_top]
  exact isModelBall_of_polarPerimeter_div_const_dimOne (m := 0) rfl hL hr₁.le h₁₂ hpos
    (polarRatio_const_of_ge hRic' hμ hL hr₁.le h₁₂ hr₂ hQtop
      (fun t ht ↦ perimeter_eball_div_le_polar_div hRic' hμ hL (hr₁.trans ht.1) ht.2 hr₂) hint)

/-- Equality in the second inequality of 8.5 (iv), `n = 1`. -/
theorem isModelBall_of_annulus_ratio_eq_perimeter_dimOne
    (hRic : RicciGE 1 M (0 * κ)) (hμ : IsRiemannianVolume 1 M μ) (p : M)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h₁₂ : r₁ < r₂) (hr₂ : κ ≤ 0 ∨ r₂ < π / √κ)
    (heq : (μ (eball p (ENNReal.ofReal r₂)) - μ (eball p (ENNReal.ofReal r₁))) /
        ENNReal.ofReal (volModel 1 κ r₂ - volModel 1 κ r₁) =
      perimeter 1 μ (eball p (ENNReal.ofReal r₁)) /
        ENNReal.ofReal (modelArea 1 κ r₁))
    (hpos : perimeter 1 μ (eball p (ENNReal.ofReal r₁)) /
        ENNReal.ofReal (modelArea 1 κ r₁) ≠ 0) :
    ∀ L' : (𝔼 1) ≃L[ℝ] (𝔼 1), IsOrthonormalCoord p L' → IsModelBall κ r₂ p L' := by
  have hRic' : RicciGE (0 + 1) M (((0 : ℕ) : ℝ) * κ) := by simpa using hRic
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := 1) p
  have hΔ := volModel_sub_pos_anyK (κ := κ) (Nat.add_one_pos 0) hr₁.le h₁₂ hr₂
  have hΔ0 : ENNReal.ofReal (volModel 1 κ r₂ - volModel 1 κ r₁) ≠ 0 :=
    (ENNReal.ofReal_pos.2 hΔ).ne'
  have hint : perimeter 1 μ (eball p (ENNReal.ofReal r₁)) /
        ENNReal.ofReal (modelArea 1 κ r₁) *
      ENNReal.ofReal (volModel 1 κ r₂ - volModel 1 κ r₁) ≤
      μ (eball p (ENNReal.ofReal r₂)) - μ (eball p (ENNReal.ofReal r₁)) := by
    rw [← heq, ENNReal.div_mul_cancel hΔ0 ENNReal.ofReal_ne_top]
  exact isModelBall_of_polarPerimeter_div_const_dimOne (m := 0) rfl hL hr₁.le h₁₂ hpos
    (polarRatio_const_of_le hRic' hμ hL hr₁.le h₁₂ hr₂
      (fun t ht ↦ polarPerimeter_div_le_perimeter_div hRic' hμ hL hr₁ ht.1
        (hr₂.imp_right fun h ↦ ht.2.trans h)) hint)

/-- Equality in 8.5 (v), `n = 1`. -/
theorem isModelBall_of_perimeter_eq_volume_ratio_dimOne
    (hRic : RicciGE 1 M (0 * κ)) (hμ : IsRiemannianVolume 1 M μ) (p : M) {r : ℝ}
    (hr : 0 < r) (hrk : κ ≤ 0 ∨ r < π / √κ)
    (heq : perimeter 1 μ (eball p (ENNReal.ofReal r)) /
        ENNReal.ofReal (modelArea 1 κ r) =
      μ (eball p (ENNReal.ofReal r)) / ENNReal.ofReal (volModel 1 κ r)) :
    ∀ L' : (𝔼 1) ≃L[ℝ] (𝔼 1), IsOrthonormalCoord p L' → IsModelBall κ r p L' := by
  have hRic' : RicciGE (0 + 1) M (((0 : ℕ) : ℝ) * κ) := by simpa using hRic
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := 1) p
  have h0 : volModel 1 κ 0 = 0 := by simp [volModel]
  have hΔ := volModel_sub_pos_anyK (κ := κ) (Nat.add_one_pos 0) le_rfl hr hrk
  rw [h0, sub_zero] at hΔ
  have hΔ0 : ENNReal.ofReal (volModel 1 κ r) ≠ 0 := (ENNReal.ofReal_pos.2 hΔ).ne'
  have hQtop : perimeter 1 μ (eball p (ENNReal.ofReal r)) /
      ENNReal.ofReal (modelArea 1 κ r) ≠ ⊤ := by
    rw [heq]
    exact ENNReal.div_ne_top (measure_eball_ne_top_aux hμ p r) hΔ0
  have hint : μ (eball p (ENNReal.ofReal r)) - μ (eball p (ENNReal.ofReal 0)) ≤
      perimeter 1 μ (eball p (ENNReal.ofReal r)) /
        ENNReal.ofReal (modelArea 1 κ r) *
      ENNReal.ofReal (volModel 1 κ r - volModel 1 κ 0) := by
    rw [h0, sub_zero, heq, ENNReal.div_mul_cancel hΔ0 ENNReal.ofReal_ne_top]
    exact tsub_le_self
  have hconst := polarRatio_const_of_ge hRic' hμ hL (le_refl 0) hr hrk hQtop
    (fun t ht ↦ perimeter_eball_div_le_polar_div hRic' hμ hL ht.1 ht.2 hrk) hint
  have hQ1 : perimeter 1 μ (eball p (ENNReal.ofReal r)) /
      ENNReal.ofReal (modelArea 1 κ r) = 1 := by
    have h1 := tendsto_polarPerimeter_div_modelArea hRic' hμ hL
    have h2 : Tendsto (fun _ : ℝ ↦ perimeter 1 μ (eball p (ENNReal.ofReal r)) /
        ENNReal.ofReal (modelArea 1 κ r)) (𝓝[>] 0) (𝓝 1) :=
      h1.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hr) hconst)
    exact tendsto_nhds_unique tendsto_const_nhds h2
  exact isModelBall_of_polarPerimeter_div_const_dimOne (m := 0) rfl hL (le_refl 0) hr
    (by rw [hQ1]; exact one_ne_zero) hconst


end One

section General

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M]

/-- **Equality in Theorem 8.5 (i)**, all `n ≥ 1` (`n = 1` by `…_dimOne`). -/
theorem isModelBall_of_perimeter_ratio_eq_of_one_le (hn : 1 ≤ n) {k : ℝ}
    (hRic : RicciGE n M ((n - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hR : k ≤ 0 ∨ R < Real.pi / √k)
    (heq : perimeter n μ (eball p (ENNReal.ofReal r)) / ENNReal.ofReal (modelArea n k r) =
      perimeter n μ (eball p (ENNReal.ofReal R)) / ENNReal.ofReal (modelArea n k R))
    (hpos : perimeter n μ (eball p (ENNReal.ofReal R)) / ENNReal.ofReal (modelArea n k R) ≠ 0) :
    ∀ L : (𝔼 n) ≃L[ℝ] (𝔼 n), IsOrthonormalCoord p L → IsModelBall k R p L := by
  by_cases h1 : n = 1
  · subst h1
    exact isModelBall_of_perimeter_ratio_eq_dimOne (by simpa using hRic) hμ p hr hrR hR heq hpos
  · exact isModelBall_of_perimeter_ratio_eq (by omega) hRic hμ p hr hrR hR heq hpos

/-- **Equality in Theorem 8.5 (iv), first inequality**, all `n ≥ 1`. -/
theorem isModelBall_of_perimeter_eq_annulus_ratio_of_one_le (hn : 1 ≤ n) {k : ℝ}
    (hRic : RicciGE n M ((n - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h₁₂ : r₁ < r₂) (hr₂ : k ≤ 0 ∨ r₂ < Real.pi / √k)
    (heq : perimeter n μ (eball p (ENNReal.ofReal r₂)) / ENNReal.ofReal (modelArea n k r₂) =
      (μ (eball p (ENNReal.ofReal r₂)) - μ (eball p (ENNReal.ofReal r₁))) /
        ENNReal.ofReal (volModel n k r₂ - volModel n k r₁))
    (hpos : perimeter n μ (eball p (ENNReal.ofReal r₂)) / ENNReal.ofReal (modelArea n k r₂) ≠ 0) :
    ∀ L : (𝔼 n) ≃L[ℝ] (𝔼 n), IsOrthonormalCoord p L → IsModelBall k r₂ p L := by
  by_cases h1 : n = 1
  · subst h1
    exact isModelBall_of_perimeter_eq_annulus_ratio_dimOne (by simpa using hRic) hμ p hr₁ h₁₂ hr₂
      heq hpos
  · exact isModelBall_of_perimeter_eq_annulus_ratio (by omega) hRic hμ p hr₁ h₁₂ hr₂ heq hpos

/-- **Equality in Theorem 8.5 (iv), second inequality**, all `n ≥ 1`. -/
theorem isModelBall_of_annulus_ratio_eq_perimeter_of_one_le (hn : 1 ≤ n) {k : ℝ}
    (hRic : RicciGE n M ((n - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h₁₂ : r₁ < r₂) (hr₂ : k ≤ 0 ∨ r₂ < Real.pi / √k)
    (heq : (μ (eball p (ENNReal.ofReal r₂)) - μ (eball p (ENNReal.ofReal r₁))) /
        ENNReal.ofReal (volModel n k r₂ - volModel n k r₁) =
      perimeter n μ (eball p (ENNReal.ofReal r₁)) / ENNReal.ofReal (modelArea n k r₁))
    (hpos : perimeter n μ (eball p (ENNReal.ofReal r₁)) / ENNReal.ofReal (modelArea n k r₁) ≠ 0) :
    ∀ L : (𝔼 n) ≃L[ℝ] (𝔼 n), IsOrthonormalCoord p L → IsModelBall k r₂ p L := by
  by_cases h1 : n = 1
  · subst h1
    exact isModelBall_of_annulus_ratio_eq_perimeter_dimOne (by simpa using hRic) hμ p hr₁ h₁₂ hr₂
      heq hpos
  · exact isModelBall_of_annulus_ratio_eq_perimeter (by omega) hRic hμ p hr₁ h₁₂ hr₂ heq hpos

/-- **Equality in Theorem 8.5 (v)**, all `n ≥ 1`. -/
theorem isModelBall_of_perimeter_eq_volume_ratio_of_one_le (hn : 1 ≤ n) {k : ℝ}
    (hRic : RicciGE n M ((n - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M)
    {r : ℝ} (hr : 0 < r) (hrk : k ≤ 0 ∨ r < Real.pi / √k)
    (heq : perimeter n μ (eball p (ENNReal.ofReal r)) / ENNReal.ofReal (modelArea n k r) =
      μ (eball p (ENNReal.ofReal r)) / ENNReal.ofReal (volModel n k r)) :
    ∀ L : (𝔼 n) ≃L[ℝ] (𝔼 n), IsOrthonormalCoord p L → IsModelBall k r p L := by
  by_cases h1 : n = 1
  · subst h1
    exact isModelBall_of_perimeter_eq_volume_ratio_dimOne (by simpa using hRic) hμ p hr hrk heq
  · exact isModelBall_of_perimeter_eq_volume_ratio (by omega) hRic hμ p hr hrk heq

end General

end RicciGeometry
