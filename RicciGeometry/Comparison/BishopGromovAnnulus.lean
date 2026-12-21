module

public import RicciGeometry.BV.BishopGromovPerimeterRatios
public import RicciGeometry.Comparison.Lemma86Eq

/-!
# Theorem 8.5 (ii): annulus ratios

Lecture notes, Theorem 8.5 (ii) (p. 46).  For `M` complete and connected, `Ric ≥ (n - 1) k`, `μ`
the Riemannian volume, `p ∈ M`, `0 ≤ r₁ < r₂ ≤ r₃ < r₄` (and `r₄ < T_k` if `k > 0`):
`(μ(B_{r₄}) - μ(B_{r₃})) / (v(r₄) - v(r₃)) ≤ (μ(B_{r₂}) - μ(B_{r₁})) / (v(r₂) - v(r₁))`.

Proof.  Lemma 8.6 (`integral_div_integral_le_of_antitoneOn`) with `f = P_pol` (real part) and
`g = S`; `P_pol / S` is nonincreasing on `(0, T_k)`, and
`μ(B_b) - μ(B_a) = ∫_{(a,b]} P_pol`, `v(b) - v(a) = ∫_{(a,b]} S`.  The volume differences are the
truncated differences in `ℝ≥0∞` (the true differences, since balls have finite volume).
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
  {p : M} {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))} {κ : ℝ}

/-- For a finite `x` and `d > 0`: `x / ofReal d = ofReal (x.toReal / d)`. -/
theorem ennreal_div_ofReal_eq {x : ℝ≥0∞} (hx : x ≠ ⊤) {d : ℝ} (hd : 0 < d) :
    x / ENNReal.ofReal d = ENNReal.ofReal (x.toReal / d) := by
  rw [ENNReal.ofReal_div_of_pos hd, ENNReal.ofReal_toReal hx]

/-- The real integral of the real part of the polar perimeter over `[a, b]`. -/
theorem intervalIntegral_toReal_polarPerimeter (hRic : RicciGE (m + 1) M (m * κ))
    (hμ : IsRiemannianVolume (m + 1) M μ) (hL : IsOrthonormalCoord p L) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) :
    ∫ t in a..b, (polarPerimeter p L t).toReal =
      (μ (eball p (ENNReal.ofReal b)) - μ (eball p (ENNReal.ofReal a))).toReal := by
  rw [intervalIntegral.integral_of_le hab, measure_eball_sub_eq_lintegral_Ioc hμ hL ha hab,
    integral_toReal measurable_polarPerimeter.aemeasurable]
  refine Eventually.of_forall fun t ↦ (polarPerimeter_le_modelArea hRic hL t).trans_lt
    ENNReal.ofReal_lt_top

/-- **Theorem 8.5 (ii)** for `n = m + 1`. -/
theorem annulus_ratio_le_succ (hRic : RicciGE (m + 1) M (m * κ))
    (hμ : IsRiemannianVolume (m + 1) M μ) (p : M) {r₁ r₂ r₃ r₄ : ℝ} (h01 : 0 ≤ r₁)
    (h12 : r₁ < r₂) (h23 : r₂ ≤ r₃) (h34 : r₃ < r₄) (hr₄ : κ ≤ 0 ∨ r₄ < π / √κ) :
    (μ (eball p (ENNReal.ofReal r₄)) - μ (eball p (ENNReal.ofReal r₃))) /
        ENNReal.ofReal (volModel (m + 1) κ r₄ - volModel (m + 1) κ r₃) ≤
      (μ (eball p (ENNReal.ofReal r₂)) - μ (eball p (ENNReal.ofReal r₁))) /
        ENNReal.ofReal (volModel (m + 1) κ r₂ - volModel (m + 1) κ r₁) := by
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := m + 1) p
  have h13 : r₁ < r₃ := h12.trans_le h23
  have h14 : r₁ < r₄ := h13.trans h34
  have hw : ∀ t ∈ Ioo r₁ r₄, 0 < t ∧ (κ ≤ 0 ∨ t < π / √κ) := fun t ht ↦
    ⟨h01.trans_lt ht.1, hr₄.imp_right fun h ↦ ht.2.trans h⟩
  have hSpos : ∀ t ∈ Ioo r₁ r₄, 0 < modelArea (m + 1) κ t := fun t ht ↦
    modelArea_pos_anyK (Nat.add_one_pos m) (hw t ht).1 (hw t ht).2
  set f : ℝ → ℝ := fun t ↦ (polarPerimeter p L t).toReal with hf
  set g : ℝ → ℝ := modelArea (m + 1) κ with hg
  have hgc : IntervalIntegrable g volume r₁ r₄ :=
    (continuous_modelArea (m + 1) κ).intervalIntegrable _ _
  have hfi : IntervalIntegrable f volume r₁ r₄ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h14.le]
    refine integrable_toReal_of_lintegral_ne_top measurable_polarPerimeter.aemeasurable ?_
    rw [← measure_eball_sub_eq_lintegral_Ioc hμ hL h01 h14.le]
    exact ne_top_of_le_ne_top (measure_eball_ne_top_aux hμ p r₄) tsub_le_self
  have hanti : AntitoneOn (fun t ↦ f t / g t) (Ioo r₁ r₄) := by
    intro s hs t ht hst
    have h := antitoneOn_polarPerimeter_div_modelArea hRic hL (hw s hs) (hw t ht) hst
    have hne : ∀ u ∈ Ioo r₁ r₄, polarPerimeter p L u / ENNReal.ofReal (modelArea (m + 1) κ u) ≠ ⊤ :=
      fun u _ ↦ ne_top_of_le_ne_top ENNReal.one_ne_top (polarPerimeter_div_modelArea_le_one hRic hL u)
    have := ENNReal.toReal_mono (hne s hs) h
    simp only [hf, hg]
    have e1 : (ENNReal.ofReal (modelArea (m + 1) κ s)).toReal = modelArea (m + 1) κ s :=
      ENNReal.toReal_ofReal (hSpos s hs).le
    have e2 : (ENNReal.ofReal (modelArea (m + 1) κ t)).toReal = modelArea (m + 1) κ t :=
      ENNReal.toReal_ofReal (hSpos t ht).le
    rw [ENNReal.toReal_div, ENNReal.toReal_div, e1, e2] at this
    exact this
  have key := integral_div_integral_le_of_antitoneOn h12 h23 h34 hfi hgc hSpos hanti
  have hI : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∫ t in a..b, f t =
      (μ (eball p (ENNReal.ofReal b)) - μ (eball p (ENNReal.ofReal a))).toReal :=
    fun a b ha hab ↦ intervalIntegral_toReal_polarPerimeter hRic hμ hL ha hab
  rw [hI r₃ r₄ (h01.trans h13.le) h34.le, hI r₁ r₂ h01 h12.le, hg, integral_modelArea,
    integral_modelArea] at key
  have hd34 := volModel_sub_pos_anyK (κ := κ) (Nat.add_one_pos m) (h01.trans h13.le) h34 hr₄
  have hd12 := volModel_sub_pos_anyK (κ := κ) (Nat.add_one_pos m) h01 h12
    (hr₄.imp_right fun h ↦ (h23.trans_lt h34).trans h)
  rw [ennreal_div_ofReal_eq (ne_top_of_le_ne_top (measure_eball_ne_top_aux hμ p r₄) tsub_le_self)
      hd34, ennreal_div_ofReal_eq
      (ne_top_of_le_ne_top (measure_eball_ne_top_aux hμ p r₂) tsub_le_self) hd12]
  exact ENNReal.ofReal_le_ofReal key

end Succ

section General

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M]

/-- **Theorem 8.5 (ii)** (annulus ratios, p. 46).  Stated for `1 ≤ n`; the volume differences are
the truncated differences in `ℝ≥0∞`, which are the true differences because balls have finite
volume. -/
theorem annulus_ratio_le (hn : 1 ≤ n) {k : ℝ} (hRic : RicciGE n M ((n - 1) * k))
    {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M) {r₁ r₂ r₃ r₄ : ℝ} (h01 : 0 ≤ r₁)
    (h12 : r₁ < r₂) (h23 : r₂ ≤ r₃) (h34 : r₃ < r₄) (hr₄ : k ≤ 0 ∨ r₄ < Real.pi / √k) :
    (μ (eball p (ENNReal.ofReal r₄)) - μ (eball p (ENNReal.ofReal r₃))) /
        ENNReal.ofReal (volModel n k r₄ - volModel n k r₃) ≤
      (μ (eball p (ENNReal.ofReal r₂)) - μ (eball p (ENNReal.ofReal r₁))) /
        ENNReal.ofReal (volModel n k r₂ - volModel n k r₁) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact annulus_ratio_le_succ (ricciGE_succ_iff.2 hRic) hμ p h01 h12 h23 h34 hr₄

end General

end RicciGeometry
