module

public import RicciGeometry.BV.BishopGromovPerimeterRatios
public import RicciGeometry.Comparison.RigidityPolar

/-!
# Bishop–Gromov rigidity: equality in Theorem 8.5 (i), (iv), (v)

Lecture notes, Theorem 8.5, equality clauses (pp. 47--49).  Equality in the perimeter ratio
clause (i), in either inequality of (iv), or in (v) forces the polar ratio `P_pol(t)/S(t)` to be a
positive constant on an interval `(a, b)`; the core lemma
`isModelBall_of_polarPerimeter_div_const` then gives `IsModelBall k b p L` for every orthonormal
coordinate system `L`.  Stated for `2 ≤ n` (the core uses connectedness of `S^{n-1}`).
The registered forms are the `_of_one_le` theorems (n ≥ 1) in `BV/BishopGromovRigidityDimOne.lean`.

The "positive common ratio" of the printed statements is `≠ 0` in `ℝ≥0∞` (the ratios are finite);
for (v) positivity is automatic (the polar ratio tends to `1` at `0⁺`).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology Real

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace RicciGeometry

/-- An antitone function on `(a, b)` that is a.e. equal to a constant there equals it everywhere. -/
theorem eq_const_of_antitoneOn_ae {a b : ℝ} {φ : ℝ → ℝ≥0∞} {Q : ℝ≥0∞}
    (hφ : AntitoneOn φ (Ioo a b)) (h : ∀ᵐ t ∂(volume.restrict (Ioo a b)), φ t = Q) :
    ∀ t ∈ Ioo a b, φ t = Q := by
  intro t ht
  have h' : ∀ᵐ s, s ∈ Ioo a b → φ s = Q := (ae_restrict_iff' measurableSet_Ioo).1 h
  have hex : ∀ u v : ℝ, u < v → Ioo u v ⊆ Ioo a b → ∃ s ∈ Ioo u v, φ s = Q := by
    intro u v huv hsub
    by_contra hcon
    push Not at hcon
    have h0 : volume (Ioo u v) = 0 := by
      refine measure_mono_null (t := {x | ¬(x ∈ Ioo a b → φ x = Q)})
        (fun s hs hh ↦ hcon s hs (hh (hsub hs))) (ae_iff.1 h')
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
    linarith
  obtain ⟨s, hs, hsQ⟩ := hex a t ht.1 (Ioo_subset_Ioo le_rfl ht.2.le)
  obtain ⟨s', hs', hs'Q⟩ := hex t b ht.2 (Ioo_subset_Ioo ht.1.le le_rfl)
  refine le_antisymm ?_ ?_
  · rw [← hsQ]
    exact hφ ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2.le
  · rw [← hs'Q]
    exact hφ ht ⟨ht.1.trans hs'.1, hs'.2⟩ hs'.1.le

section Succ

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M] {μ : Measure M}
  {p : M} {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))} {κ : ℝ}

/-- The polar ratio is antitone on `(a, b)` (`0 ≤ a`, `b` inside the window). -/
theorem antitoneOn_polarRatio_Ioo (hRic : RicciGE (m + 1) M (m * κ))
    (hL : IsOrthonormalCoord p L) {a b : ℝ} (ha : 0 ≤ a) (hb : κ ≤ 0 ∨ b < π / √κ) :
    AntitoneOn (fun t ↦ polarPerimeter p L t / ENNReal.ofReal (modelArea (m + 1) κ t))
      (Ioo a b) :=
  (antitoneOn_polarPerimeter_div_modelArea hRic hL).mono fun t ht ↦
    ⟨ha.trans_lt ht.1, hb.imp_right fun h ↦ ht.2.trans h⟩

/-- `P_pol = Q · S` a.e. on `(a, b)` gives the polar ratio equal to `Q` everywhere on `(a, b)`. -/
theorem polarRatio_const_of_ae (hRic : RicciGE (m + 1) M (m * κ)) (hL : IsOrthonormalCoord p L)
    {a b : ℝ} (ha : 0 ≤ a) (hb : κ ≤ 0 ∨ b < π / √κ) {Q : ℝ≥0∞}
    (h : ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      polarPerimeter p L t = Q * ENNReal.ofReal (modelArea (m + 1) κ t)) :
    ∀ t ∈ Ioo a b, polarPerimeter p L t / ENNReal.ofReal (modelArea (m + 1) κ t) = Q := by
  refine eq_const_of_antitoneOn_ae (antitoneOn_polarRatio_Ioo hRic hL ha hb) ?_
  filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with t ht hmem
  have hS := modelArea_pos_anyK (Nat.add_one_pos m) (ha.trans_lt hmem.1)
    (hb.imp_right fun h ↦ hmem.2.trans h)
  show polarPerimeter p L t / ENNReal.ofReal (modelArea (m + 1) κ t) = Q
  rw [ht]
  rw [div_eq_mul_inv, mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hS).ne'
    ENNReal.ofReal_ne_top, mul_one]

/-- Squeeze from below: `P_pol / S ≥ Q` on `(a, b)` and `μ(B_b) - μ(B_a) ≤ Q (v(b) - v(a))` force
the polar ratio to equal `Q` on `(a, b)`. -/
theorem polarRatio_const_of_ge (hRic : RicciGE (m + 1) M (m * κ))
    (hμ : IsRiemannianVolume (m + 1) M μ) (hL : IsOrthonormalCoord p L) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : κ ≤ 0 ∨ b < π / √κ) {Q : ℝ≥0∞} (hQ : Q ≠ ⊤)
    (hge : ∀ t ∈ Ioo a b,
      Q ≤ polarPerimeter p L t / ENNReal.ofReal (modelArea (m + 1) κ t))
    (hint : μ (eball p (ENNReal.ofReal b)) - μ (eball p (ENNReal.ofReal a)) ≤
      Q * ENNReal.ofReal (volModel (m + 1) κ b - volModel (m + 1) κ a)) :
    ∀ t ∈ Ioo a b, polarPerimeter p L t / ENNReal.ofReal (modelArea (m + 1) κ t) = Q := by
  have hmeas := (continuous_modelArea (m + 1) κ).measurable.ennreal_ofReal
  have hI : ∫⁻ t in Ioo a b, Q * ENNReal.ofReal (modelArea (m + 1) κ t) =
      Q * ENNReal.ofReal (volModel (m + 1) κ b - volModel (m + 1) κ a) := by
    rw [setLIntegral_congr (Ioo_ae_eq_Ioc (μ := volume) (a := a) (b := b)),
      lintegral_const_mul _ hmeas,
      lintegral_Ioc_modelArea_anyK (m + 1) ha hab.le (hb.imp_right le_of_lt)]
  refine polarRatio_const_of_ae hRic hL ha hb ?_
  refine (ae_eq_of_ae_le_of_lintegral_le (f := fun t ↦ Q * ENNReal.ofReal (modelArea (m + 1) κ t))
    (g := polarPerimeter p L) ?_ ?_ measurable_polarPerimeter.aemeasurable ?_).symm
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hS := modelArea_pos_anyK (Nat.add_one_pos m) (ha.trans_lt ht.1)
      (hb.imp_right fun h ↦ ht.2.trans h)
    exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hS).ne')
      (Or.inl ENNReal.ofReal_ne_top)).1 (hge t ht)
  · rw [hI]
    exact ENNReal.mul_ne_top hQ ENNReal.ofReal_ne_top
  · rw [hI, setLIntegral_congr (Ioo_ae_eq_Ioc (μ := volume) (a := a) (b := b)),
      ← measure_eball_sub_eq_lintegral_Ioc hμ hL ha hab.le]
    exact hint

/-- Squeeze from above: `P_pol / S ≤ Q` on `(a, b)` and `Q (v(b) - v(a)) ≤ μ(B_b) - μ(B_a)` force
the polar ratio to equal `Q` on `(a, b)`. -/
theorem polarRatio_const_of_le (hRic : RicciGE (m + 1) M (m * κ))
    (hμ : IsRiemannianVolume (m + 1) M μ) (hL : IsOrthonormalCoord p L) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : κ ≤ 0 ∨ b < π / √κ) {Q : ℝ≥0∞}
    (hle : ∀ t ∈ Ioo a b,
      polarPerimeter p L t / ENNReal.ofReal (modelArea (m + 1) κ t) ≤ Q)
    (hint : Q * ENNReal.ofReal (volModel (m + 1) κ b - volModel (m + 1) κ a) ≤
      μ (eball p (ENNReal.ofReal b)) - μ (eball p (ENNReal.ofReal a))) :
    ∀ t ∈ Ioo a b, polarPerimeter p L t / ENNReal.ofReal (modelArea (m + 1) κ t) = Q := by
  have hmeas := (continuous_modelArea (m + 1) κ).measurable.ennreal_ofReal
  have hI : ∫⁻ t in Ioo a b, Q * ENNReal.ofReal (modelArea (m + 1) κ t) =
      Q * ENNReal.ofReal (volModel (m + 1) κ b - volModel (m + 1) κ a) := by
    rw [setLIntegral_congr (Ioo_ae_eq_Ioc (μ := volume) (a := a) (b := b)),
      lintegral_const_mul _ hmeas,
      lintegral_Ioc_modelArea_anyK (m + 1) ha hab.le (hb.imp_right le_of_lt)]
  have hf : ∫⁻ t in Ioo a b, polarPerimeter p L t =
      μ (eball p (ENNReal.ofReal b)) - μ (eball p (ENNReal.ofReal a)) := by
    rw [setLIntegral_congr (Ioo_ae_eq_Ioc (μ := volume) (a := a) (b := b)),
      measure_eball_sub_eq_lintegral_Ioc hμ hL ha hab.le]
  refine polarRatio_const_of_ae hRic hL ha hb ?_
  refine ae_eq_of_ae_le_of_lintegral_le (f := polarPerimeter p L)
    (g := fun t ↦ Q * ENNReal.ofReal (modelArea (m + 1) κ t)) ?_ ?_
    (hmeas.const_mul Q).aemeasurable ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hS := modelArea_pos_anyK (Nat.add_one_pos m) (ha.trans_lt ht.1)
      (hb.imp_right fun h ↦ ht.2.trans h)
    exact (ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hS).ne' ENNReal.ofReal_ne_top).1 (hle t ht)
  · rw [hf]
    exact ne_top_of_le_ne_top (measure_eball_ne_top_aux hμ p b) tsub_le_self
  · rw [hI, hf]
    exact hint

/-- Equality in 8.5 (i), `n = m + 1`. -/
theorem isModelBall_of_perimeter_ratio_eq_succ (hm : 0 < m) (hRic : RicciGE (m + 1) M (m * κ))
    (hμ : IsRiemannianVolume (m + 1) M μ) (p : M) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hR : κ ≤ 0 ∨ R < π / √κ)
    (heq : perimeter (m + 1) μ (eball p (ENNReal.ofReal r)) /
        ENNReal.ofReal (modelArea (m + 1) κ r) =
      perimeter (m + 1) μ (eball p (ENNReal.ofReal R)) /
        ENNReal.ofReal (modelArea (m + 1) κ R))
    (hpos : perimeter (m + 1) μ (eball p (ENNReal.ofReal R)) /
        ENNReal.ofReal (modelArea (m + 1) κ R) ≠ 0) :
    ∀ L' : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1)), IsOrthonormalCoord p L' → IsModelBall κ R p L' := by
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := m + 1) p
  refine isModelBall_of_polarPerimeter_div_const hm hRic hL hr.le hrR hR hpos fun t ht ↦ ?_
  have hwt : κ ≤ 0 ∨ t < π / √κ := hR.imp_right fun h ↦ ht.2.trans h
  exact le_antisymm
    ((polarPerimeter_div_le_perimeter_div hRic hμ hL hr ht.1 hwt).trans_eq heq)
    (perimeter_eball_div_le_polar_div hRic hμ hL (hr.trans ht.1) ht.2 hR)

/-- Equality in the first inequality of 8.5 (iv), `n = m + 1`. -/
theorem isModelBall_of_perimeter_eq_annulus_ratio_succ (hm : 0 < m)
    (hRic : RicciGE (m + 1) M (m * κ)) (hμ : IsRiemannianVolume (m + 1) M μ) (p : M)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h₁₂ : r₁ < r₂) (hr₂ : κ ≤ 0 ∨ r₂ < π / √κ)
    (heq : perimeter (m + 1) μ (eball p (ENNReal.ofReal r₂)) /
        ENNReal.ofReal (modelArea (m + 1) κ r₂) =
      (μ (eball p (ENNReal.ofReal r₂)) - μ (eball p (ENNReal.ofReal r₁))) /
        ENNReal.ofReal (volModel (m + 1) κ r₂ - volModel (m + 1) κ r₁))
    (hpos : perimeter (m + 1) μ (eball p (ENNReal.ofReal r₂)) /
        ENNReal.ofReal (modelArea (m + 1) κ r₂) ≠ 0) :
    ∀ L' : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1)), IsOrthonormalCoord p L' → IsModelBall κ r₂ p L' := by
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := m + 1) p
  have hΔ := volModel_sub_pos_anyK (κ := κ) (Nat.add_one_pos m) hr₁.le h₁₂ hr₂
  have hΔ0 : ENNReal.ofReal (volModel (m + 1) κ r₂ - volModel (m + 1) κ r₁) ≠ 0 :=
    (ENNReal.ofReal_pos.2 hΔ).ne'
  have hQtop : perimeter (m + 1) μ (eball p (ENNReal.ofReal r₂)) /
      ENNReal.ofReal (modelArea (m + 1) κ r₂) ≠ ⊤ := by
    rw [heq]
    exact ENNReal.div_ne_top
      (ne_top_of_le_ne_top (measure_eball_ne_top_aux hμ p r₂) tsub_le_self) hΔ0
  have hint : μ (eball p (ENNReal.ofReal r₂)) - μ (eball p (ENNReal.ofReal r₁)) ≤
      perimeter (m + 1) μ (eball p (ENNReal.ofReal r₂)) /
        ENNReal.ofReal (modelArea (m + 1) κ r₂) *
      ENNReal.ofReal (volModel (m + 1) κ r₂ - volModel (m + 1) κ r₁) := by
    rw [heq, ENNReal.div_mul_cancel hΔ0 ENNReal.ofReal_ne_top]
  exact isModelBall_of_polarPerimeter_div_const hm hRic hL hr₁.le h₁₂ hr₂ hpos
    (polarRatio_const_of_ge hRic hμ hL hr₁.le h₁₂ hr₂ hQtop
      (fun t ht ↦ perimeter_eball_div_le_polar_div hRic hμ hL (hr₁.trans ht.1) ht.2 hr₂) hint)

/-- Equality in the second inequality of 8.5 (iv), `n = m + 1`. -/
theorem isModelBall_of_annulus_ratio_eq_perimeter_succ (hm : 0 < m)
    (hRic : RicciGE (m + 1) M (m * κ)) (hμ : IsRiemannianVolume (m + 1) M μ) (p : M)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h₁₂ : r₁ < r₂) (hr₂ : κ ≤ 0 ∨ r₂ < π / √κ)
    (heq : (μ (eball p (ENNReal.ofReal r₂)) - μ (eball p (ENNReal.ofReal r₁))) /
        ENNReal.ofReal (volModel (m + 1) κ r₂ - volModel (m + 1) κ r₁) =
      perimeter (m + 1) μ (eball p (ENNReal.ofReal r₁)) /
        ENNReal.ofReal (modelArea (m + 1) κ r₁))
    (hpos : perimeter (m + 1) μ (eball p (ENNReal.ofReal r₁)) /
        ENNReal.ofReal (modelArea (m + 1) κ r₁) ≠ 0) :
    ∀ L' : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1)), IsOrthonormalCoord p L' → IsModelBall κ r₂ p L' := by
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := m + 1) p
  have hΔ := volModel_sub_pos_anyK (κ := κ) (Nat.add_one_pos m) hr₁.le h₁₂ hr₂
  have hΔ0 : ENNReal.ofReal (volModel (m + 1) κ r₂ - volModel (m + 1) κ r₁) ≠ 0 :=
    (ENNReal.ofReal_pos.2 hΔ).ne'
  have hint : perimeter (m + 1) μ (eball p (ENNReal.ofReal r₁)) /
        ENNReal.ofReal (modelArea (m + 1) κ r₁) *
      ENNReal.ofReal (volModel (m + 1) κ r₂ - volModel (m + 1) κ r₁) ≤
      μ (eball p (ENNReal.ofReal r₂)) - μ (eball p (ENNReal.ofReal r₁)) := by
    rw [← heq, ENNReal.div_mul_cancel hΔ0 ENNReal.ofReal_ne_top]
  exact isModelBall_of_polarPerimeter_div_const hm hRic hL hr₁.le h₁₂ hr₂ hpos
    (polarRatio_const_of_le hRic hμ hL hr₁.le h₁₂ hr₂
      (fun t ht ↦ polarPerimeter_div_le_perimeter_div hRic hμ hL hr₁ ht.1
        (hr₂.imp_right fun h ↦ ht.2.trans h)) hint)

/-- Equality in 8.5 (v), `n = m + 1`. -/
theorem isModelBall_of_perimeter_eq_volume_ratio_succ (hm : 0 < m)
    (hRic : RicciGE (m + 1) M (m * κ)) (hμ : IsRiemannianVolume (m + 1) M μ) (p : M) {r : ℝ}
    (hr : 0 < r) (hrk : κ ≤ 0 ∨ r < π / √κ)
    (heq : perimeter (m + 1) μ (eball p (ENNReal.ofReal r)) /
        ENNReal.ofReal (modelArea (m + 1) κ r) =
      μ (eball p (ENNReal.ofReal r)) / ENNReal.ofReal (volModel (m + 1) κ r)) :
    ∀ L' : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1)), IsOrthonormalCoord p L' → IsModelBall κ r p L' := by
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := m + 1) p
  have h0 : volModel (m + 1) κ 0 = 0 := by simp [volModel]
  have hΔ := volModel_sub_pos_anyK (κ := κ) (Nat.add_one_pos m) le_rfl hr hrk
  rw [h0, sub_zero] at hΔ
  have hΔ0 : ENNReal.ofReal (volModel (m + 1) κ r) ≠ 0 := (ENNReal.ofReal_pos.2 hΔ).ne'
  have hQtop : perimeter (m + 1) μ (eball p (ENNReal.ofReal r)) /
      ENNReal.ofReal (modelArea (m + 1) κ r) ≠ ⊤ := by
    rw [heq]
    exact ENNReal.div_ne_top (measure_eball_ne_top_aux hμ p r) hΔ0
  have hint : μ (eball p (ENNReal.ofReal r)) - μ (eball p (ENNReal.ofReal 0)) ≤
      perimeter (m + 1) μ (eball p (ENNReal.ofReal r)) /
        ENNReal.ofReal (modelArea (m + 1) κ r) *
      ENNReal.ofReal (volModel (m + 1) κ r - volModel (m + 1) κ 0) := by
    rw [h0, sub_zero, heq, ENNReal.div_mul_cancel hΔ0 ENNReal.ofReal_ne_top]
    exact tsub_le_self
  have hconst := polarRatio_const_of_ge hRic hμ hL (le_refl 0) hr hrk hQtop
    (fun t ht ↦ perimeter_eball_div_le_polar_div hRic hμ hL ht.1 ht.2 hrk) hint
  have hQ1 : perimeter (m + 1) μ (eball p (ENNReal.ofReal r)) /
      ENNReal.ofReal (modelArea (m + 1) κ r) = 1 := by
    have h1 := tendsto_polarPerimeter_div_modelArea hRic hμ hL
    have h2 : Tendsto (fun _ : ℝ ↦ perimeter (m + 1) μ (eball p (ENNReal.ofReal r)) /
        ENNReal.ofReal (modelArea (m + 1) κ r)) (𝓝[>] 0) (𝓝 1) :=
      h1.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hr) hconst)
    exact tendsto_nhds_unique tendsto_const_nhds h2
  exact isModelBall_of_polarPerimeter_div_const hm hRic hL (le_refl 0) hr hrk
    (by rw [hQ1]; exact one_ne_zero) hconst

end Succ

section General

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M]

/-- **Equality in Theorem 8.5 (i)** (p. 47): if `P(B_r)/s(r) = P(B_R)/s(R) > 0` for
`0 < r < R < T_k`, then `(B_R(p), g)` is a model ball, for every orthonormal coordinate system.
Stated for `2 ≤ n`. -/
theorem isModelBall_of_perimeter_ratio_eq (hn : 2 ≤ n) {k : ℝ}
    (hRic : RicciGE n M ((n - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hR : k ≤ 0 ∨ R < Real.pi / √k)
    (heq : perimeter n μ (eball p (ENNReal.ofReal r)) / ENNReal.ofReal (modelArea n k r) =
      perimeter n μ (eball p (ENNReal.ofReal R)) / ENNReal.ofReal (modelArea n k R))
    (hpos : perimeter n μ (eball p (ENNReal.ofReal R)) / ENNReal.ofReal (modelArea n k R) ≠ 0) :
    ∀ L : (𝔼 n) ≃L[ℝ] (𝔼 n), IsOrthonormalCoord p L → IsModelBall k R p L := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact isModelBall_of_perimeter_ratio_eq_succ (by omega) (ricciGE_succ_iff.2 hRic) hμ p hr hrR hR
    heq hpos

/-- **Equality in Theorem 8.5 (iv), first inequality** (p. 49). -/
theorem isModelBall_of_perimeter_eq_annulus_ratio (hn : 2 ≤ n) {k : ℝ}
    (hRic : RicciGE n M ((n - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h₁₂ : r₁ < r₂) (hr₂ : k ≤ 0 ∨ r₂ < Real.pi / √k)
    (heq : perimeter n μ (eball p (ENNReal.ofReal r₂)) / ENNReal.ofReal (modelArea n k r₂) =
      (μ (eball p (ENNReal.ofReal r₂)) - μ (eball p (ENNReal.ofReal r₁))) /
        ENNReal.ofReal (volModel n k r₂ - volModel n k r₁))
    (hpos : perimeter n μ (eball p (ENNReal.ofReal r₂)) / ENNReal.ofReal (modelArea n k r₂) ≠ 0) :
    ∀ L : (𝔼 n) ≃L[ℝ] (𝔼 n), IsOrthonormalCoord p L → IsModelBall k r₂ p L := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact isModelBall_of_perimeter_eq_annulus_ratio_succ (by omega) (ricciGE_succ_iff.2 hRic) hμ p
    hr₁ h₁₂ hr₂ heq hpos

/-- **Equality in Theorem 8.5 (iv), second inequality** (p. 49). -/
theorem isModelBall_of_annulus_ratio_eq_perimeter (hn : 2 ≤ n) {k : ℝ}
    (hRic : RicciGE n M ((n - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h₁₂ : r₁ < r₂) (hr₂ : k ≤ 0 ∨ r₂ < Real.pi / √k)
    (heq : (μ (eball p (ENNReal.ofReal r₂)) - μ (eball p (ENNReal.ofReal r₁))) /
        ENNReal.ofReal (volModel n k r₂ - volModel n k r₁) =
      perimeter n μ (eball p (ENNReal.ofReal r₁)) / ENNReal.ofReal (modelArea n k r₁))
    (hpos : perimeter n μ (eball p (ENNReal.ofReal r₁)) / ENNReal.ofReal (modelArea n k r₁) ≠ 0) :
    ∀ L : (𝔼 n) ≃L[ℝ] (𝔼 n), IsOrthonormalCoord p L → IsModelBall k r₂ p L := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact isModelBall_of_annulus_ratio_eq_perimeter_succ (by omega) (ricciGE_succ_iff.2 hRic) hμ p
    hr₁ h₁₂ hr₂ heq hpos

/-- **Equality in Theorem 8.5 (v)** (p. 49): `P(B_r)/s(r) = μ(B_r)/v(r)` forces a model ball
(no positivity hypothesis: the common ratio is `1`). -/
theorem isModelBall_of_perimeter_eq_volume_ratio (hn : 2 ≤ n) {k : ℝ}
    (hRic : RicciGE n M ((n - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M)
    {r : ℝ} (hr : 0 < r) (hrk : k ≤ 0 ∨ r < Real.pi / √k)
    (heq : perimeter n μ (eball p (ENNReal.ofReal r)) / ENNReal.ofReal (modelArea n k r) =
      μ (eball p (ENNReal.ofReal r)) / ENNReal.ofReal (volModel n k r)) :
    ∀ L : (𝔼 n) ≃L[ℝ] (𝔼 n), IsOrthonormalCoord p L → IsModelBall k r p L := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact isModelBall_of_perimeter_eq_volume_ratio_succ (by omega) (ricciGE_succ_iff.2 hRic) hμ p hr
    hrk heq

end General

end RicciGeometry
