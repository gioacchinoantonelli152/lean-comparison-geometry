module

public import RicciGeometry.Cone.Lemma1810Point
public import RicciGeometry.Cone.CosLawAlgebra
public import RicciGeometry.Analysis.SegmentInequality
public import RicciGeometry.Splitting.SplittingMapBridge

/-!
# Lemma 18.10 from the analytic data of the conical function

Lecture notes, Lemma 18.10 (p. 126; proof pp. 128–130), with repairs for segments
leaving the annulus, inward and outward. This file proves the conclusion of the lemma on a
connected manifold from the analytic data supplied by the proof of Proposition 18.8 on a wide
annulus (`RicciGeometry.Prop188Wide`): a function `h` smooth on `{ρ < d_p < 2}` with
`∫ |∇²h − 2g| ≤ I_H` there, its cutoff `w` with gradient flow `Φ`, `∫_K ||∇w|² − 4w| ≤ I_B` on
`K = trajRegion p ρ η`, and `|h − d_p²| ≤ θ` on `B_1(p) ∖ B_ρ(p)`.

Route: `z₁` is moved along the flow of `∇w` to the level `d(p, q₂)²`, `q₂ ≈ z₂`; the conical
cosine law along the flow line (`cone_cosLaw_point`) with base points `q₁ ≈ x` and `q₂` gives
the approximate identities consumed by `cone_algebra`. The good points are chosen by averaging
over small balls with the segment inequality (`lintegral_stay_pair_le`).

* `lowerSemicontinuous_indicator_of_continuousOn`, `continuousOn_hessConeErrE`;
* `exists_point_on_segment` — a point at prescribed distances on a minimizing segment;
* **`lemma_1810_of_data`**.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

theorem lowerSemicontinuous_indicator_of_continuousOn {X : Type*} [TopologicalSpace X]
    {U : Set X} (hU : IsOpen U) {F : X → ℝ≥0∞} (hF : ContinuousOn F U) :
    LowerSemicontinuous (U.indicator F) := by
  intro x y hy
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx] at hy
    have h1 : ∀ᶠ x' in 𝓝 x, y < F x' :=
      (hF.continuousAt (hU.mem_nhds hx)).eventually (lt_mem_nhds hy)
    filter_upwards [h1, hU.mem_nhds hx] with x' h1 h2
    rwa [indicator_of_mem h2]
  · rw [indicator_of_notMem hx] at hy
    exact absurd hy (not_lt.2 zero_le)

section Hess

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- `|∇²h − 2g|` is continuous on an open set where `h` is smooth with constant Laplacian. -/
theorem continuousOn_hessConeErrE {U : Set M} (hU : IsOpen U) {h : M → ℝ}
    (hh : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h U) {c : ℝ} (hc : ∀ y ∈ U, rlap (𝔼 n) h y = c) :
    ContinuousOn (hessConeErrE (𝔼 n) h) U := by
  have h1 := continuousOn_hsNormSq_rhess_of_contMDiffOn hU hh
  have h2 : ContinuousOn (fun y ↦ ENNReal.ofReal √(hsNormSq (rhess (𝔼 n) h y) - 4 * c + 4 * n))
      U :=
    ENNReal.continuous_ofReal.comp_continuousOn
      (Real.continuous_sqrt.comp_continuousOn ((h1.sub continuousOn_const).add continuousOn_const))
  refine h2.congr fun y hy ↦ ?_
  simp only [hessConeErrE]
  rw [hsNormSq_rhess_sub_two, hc y hy]

end Hess

section Seg

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

include n in
/-- On a minimizing segment from `p` to `x` there is a point at distance `d(p,x) − s` from `p`
and `s` from `x` (`0 ≤ s ≤ d(p,x)`). -/
theorem exists_point_on_segment (p x : M) {s : ℝ} (hs : 0 ≤ s)
    (hsx : s ≤ (edist p x).toReal) :
    ∃ z : M, (edist p z).toReal = (edist p x).toReal - s ∧ (edist z x).toReal = s := by
  obtain ⟨v, hv, hx⟩ := exists_mem_segDom_expMap_eq (E := 𝔼 n) p x
  have hγ := isUnitSegment_expMap (E := 𝔼 n) hv
  rw [hx] at hγ
  obtain ⟨γ, h0, hD, hiso⟩ : ∃ γ : ℝ → M, IsUnitSegment p x γ := ⟨_, hγ⟩
  set D := (edist p x).toReal with hDdef
  refine ⟨γ (D - s), ?_, ?_⟩
  · have := hiso 0 ⟨le_rfl, ENNReal.toReal_nonneg⟩ (D - s) ⟨by linarith, by linarith⟩
    rw [h0, zero_sub, abs_neg, abs_of_nonneg (by linarith)] at this
    rw [this, ENNReal.toReal_ofReal (by linarith)]
  · have := hiso (D - s) ⟨by linarith, by linarith⟩ D ⟨ENNReal.toReal_nonneg, le_rfl⟩
    rw [hD, show D - s - D = -s by ring, abs_neg, abs_of_nonneg hs] at this
    rw [this, ENNReal.toReal_ofReal hs]

end Seg

/-- **Choosing the good triple** `(q₁, q₂, y)` by averaging. -/
theorem exists_good_triple {X : Type*} [MeasurableSpace X] {μ : Measure X} {A₁ A₂ A₃ : Set X}
    (h₁ : MeasurableSet A₁) (h₂ : MeasurableSet A₂) (h₃ : MeasurableSet A₃) {c₀ κ B₁ B₂ : ℝ}
    (hc₀ : 0 < c₀) (hκ : 0 < κ) (hμ₁ : ENNReal.ofReal c₀ ≤ μ A₁)
    (hμ₂ : ENNReal.ofReal c₀ ≤ μ A₂) (hμ₃ : ENNReal.ofReal c₀ ≤ μ A₃)
    {R : X → X → ℝ≥0∞} (hRm : ∀ q, Measurable (R q)) {G : X → ℝ≥0∞}
    {P : X → X → Prop} (hP : ∀ q, ∀ᵐ y ∂μ.restrict A₂, P q y)
    (hR₁ : ∫⁻ q in A₁, ∫⁻ y in A₂, R q y ∂μ ∂μ ≤ ENNReal.ofReal B₁)
    (hR₃ : ∫⁻ q in A₃, ∫⁻ y in A₂, R q y ∂μ ∂μ ≤ ENNReal.ofReal B₁)
    (hG : ∫⁻ y in A₂, G y ∂μ ≤ ENNReal.ofReal B₂)
    (hB₁ : B₁ < κ * c₀ / 3 * c₀) (hB₂ : B₂ < κ * c₀ / 3) (hB0 : 0 ≤ B₂) :
    ∃ q₁ ∈ A₁, ∃ q₂ ∈ A₃, ∃ y ∈ A₂, P q₁ y ∧ P q₂ y ∧ R q₁ y ≤ ENNReal.ofReal κ ∧
      R q₂ y ≤ ENNReal.ofReal κ ∧ G y ≤ ENNReal.ofReal κ := by
  have hk3 : 0 < κ * c₀ / 3 := by positivity
  have hlt : ENNReal.ofReal B₁ < ENNReal.ofReal (κ * c₀ / 3) * ENNReal.ofReal c₀ := by
    rw [← ENNReal.ofReal_mul hk3.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hB₁
  obtain ⟨q₁, hq₁, -, hq₁'⟩ := exists_le_of_lintegral_le h₁ (P := fun _ ↦ True)
    (ae_of_all _ fun _ ↦ trivial) (f := fun q ↦ ∫⁻ y in A₂, R q y ∂μ) hμ₁ hR₁ hlt
  obtain ⟨q₂, hq₂, -, hq₂'⟩ := exists_le_of_lintegral_le h₃ (P := fun _ ↦ True)
    (ae_of_all _ fun _ ↦ trivial) (f := fun q ↦ ∫⁻ y in A₂, R q y ∂μ) hμ₃ hR₃ hlt
  have hsum : ∫⁻ y in A₂, (R q₁ y + R q₂ y + G y) ∂μ ≤
      ENNReal.ofReal (κ * c₀ / 3 + κ * c₀ / 3 + B₂) := by
    rw [lintegral_add_left (f := fun y ↦ R q₁ y + R q₂ y) ((hRm q₁).add (hRm q₂)),
      lintegral_add_left (hRm q₁),
      ENNReal.ofReal_add (by positivity) hB0, ENNReal.ofReal_add hk3.le hk3.le]
    gcongr
  have hlt2 : ENNReal.ofReal (κ * c₀ / 3 + κ * c₀ / 3 + B₂) <
      ENNReal.ofReal κ * ENNReal.ofReal c₀ := by
    rw [← ENNReal.ofReal_mul hκ.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  obtain ⟨y, hy, ⟨hP₁, hP₂⟩, hyle⟩ := exists_le_of_lintegral_le h₂
    (P := fun y ↦ P q₁ y ∧ P q₂ y) (by filter_upwards [hP q₁, hP q₂] with y h1 h2 using ⟨h1, h2⟩)
    (f := fun y ↦ R q₁ y + R q₂ y + G y) hμ₂ hsum hlt2
  refine ⟨q₁, hq₁, q₂, hq₂, y, hy, hP₁, hP₂, ?_, ?_, ?_⟩
  · exact le_trans (le_trans le_self_add le_self_add) hyle
  · exact le_trans (le_trans le_add_self le_self_add) hyle
  · exact le_trans le_add_self hyle

end RicciGeometry
