module

public import RicciGeometry.Comparison.SingularSetLowDimLine
public import RicciGeometry.Cone.ConeEverywhereCone
public import RicciGeometry.Cone.VertexLine
public import RicciGeometry.Cone.TangentConeEuclidean
public import RicciGeometry.Cone.TangentConeExists
public import RicciGeometry.Comparison.TangentConeDimension
public import RicciGeometry.Comparison.LimitMeasureBG
public import RicciGeometry.GromovHausdorff.LimitProduct

/-!
# Tangent cones at good points in dimension one

For `n = 1` and a good point `x'` of the limit measure (hypotheses of `IsGoodPoint.exists_cone_at`),
a geodesic tangent cone `(C, o)` at `x'` is isometric to `ℝ`:

1. `C` is not a point (`IsTangentCone.le_of_isometryEquiv_euclidean`, with `k = 0`);
2. two distinct points are vertices of metric-cone structures (`exists_cone_at`), so `C`
   contains a line (`exists_isLine_of_two_vertices`);
3. `C` is a weak limit of rescaled components of `1`-manifolds (`exists_blowup_approx`),
   so `C ≃ᵢ ℝ` (`exists_isometryEquiv_real_of_approx_dim_one`).

Consequently `IsTangentCone X x' (𝔼 1) 0`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter TopologicalSpace
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u v w

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- `C ≃ᵢ (C, 1⁻¹ d)`. -/
def isometryEquivRescaledOne (C : Type v) [MetricSpace C] : C ≃ᵢ Rescaled 1 C where
  toEquiv := ⟨toRescaled 1, ofRescaled, fun _ ↦ rfl, fun _ ↦ rfl⟩
  isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
    show dist (toRescaled 1 a) (toRescaled 1 b) = dist a b
    rw [dist_toRescaled one_pos, inv_one, one_mul]

section Main

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  {p : ∀ i, M i} [∀ i, MeasurableSpace (PointedComponent n (p i))]
  [∀ i, BorelSpace (PointedComponent n (p i))]
  {X : Type v} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] {x : X}
  {Z : Type w} [MetricSpace Z] [CompleteSpace Z] [SeparableSpace Z] [MeasurableSpace Z]
  [BorelSpace Z] {Ψi : ∀ i, PointedComponent n (p i) → Z} {Ψ : X → Z}

/-- **I1 (isometry with `ℝ`).** For `n = 1`, a geodesic tangent cone `C` at a good point `x'` of the
limit measure is isometric to `ℝ`. The hypotheses are those of `IsGoodPoint.exists_cone_at`
(with `hn : n = 1`). -/
theorem IsGoodPoint.nonempty_isometryEquiv_real_of_dim_one (hn : n = 1)
    (hRic : ∀ i, RicciGE n (M i) (-1))
    {v : ℝ} (hv0 : 0 < v)
    (hv : ∀ i, v ≤ (notesVolume n (M i) (eball (p i) (ENNReal.ofReal 1))).toReal)
    (hΨi : ∀ i, Isometry (Ψi i)) (hΨ : Isometry Ψ)
    (hclause : ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
        dist (Ψi i (PointedComponent.base n (p i))) (Ψ x) ≤ ε ∧
        Ψi i '' closedBall (PointedComponent.base n (p i)) R ⊆
          cthickening ε (Ψ '' closedBall x (R + ε)) ∧
        Ψ '' closedBall x R ⊆
          cthickening ε (Ψi i '' closedBall (PointedComponent.base n (p i)) (R + ε)))
    {ms : ℕ → ℕ} (hms : StrictMono ms) {μ : Measure Z} [IsLocallyFiniteMeasure μ]
    (hconc : μ (range Ψ)ᶜ = 0)
    (hL : IsPushforwardLimit (fun i ↦ (hausdorffMeasureNotes (n : ℝ) :
      Measure (PointedComponent n (p i)))) Ψi ms μ)
    {x' : X} (hx' : IsGoodPoint n (μ.comap Ψ) x')
    {C : Type v} [MetricSpace C] [ProperSpace C] {o : C} (hC : IsGeodesicSpace C)
    (hT : IsTangentCone X x' C o) : Nonempty (C ≃ᵢ ℝ) := by
  subst hn
  have hn1 : 1 ≤ 1 := le_rfl
  obtain ⟨-, hBG, -⟩ := isBGMeasure_limit hn1 hRic hv0 hv hΨi hΨ hclause hms hconc hL
  -- `C` is not a point
  obtain ⟨o', ho'⟩ : ∃ b : C, b ≠ o := by
    by_contra hcon
    push Not at hcon
    let e : C ≃ᵢ 𝔼 0 :=
      { toEquiv := ⟨fun _ ↦ 0, fun _ ↦ o, fun a ↦ (hcon a).symm,
          fun b ↦ Subsingleton.elim _ _⟩
        isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
          show dist (0 : 𝔼 0) 0 = dist a b
          rw [hcon a, hcon b]; simp }
    have := IsTangentCone.le_of_isometryEquiv_euclidean hn1 hBG hT e
    omega
  -- two vertices, a line
  obtain ⟨Z₁, i₁, -, e₁, h₁⟩ := IsGoodPoint.exists_cone_at hn1 hRic hv0 hv hΨi hΨ hclause hms hconc
    hL hx' hC hT o
  obtain ⟨Z₂, i₂, -, e₂, h₂⟩ := IsGoodPoint.exists_cone_at hn1 hRic hv0 hv hΨi hΨ hclause hms hconc
    hL hx' hC hT o'
  obtain ⟨γ, hγ, -, -⟩ := exists_isLine_of_two_vertices e₁ e₂ ho'.symm h₁ h₂
  -- blow-up approximants
  obtain ⟨r, hr0, -, φ, -, hconv⟩ := hT
  obtain ⟨k, z', q, -, -, -, hq⟩ := exists_blowup_approx hΨi hΨ hclause hms hC hr0 hconv o
    one_pos (ε := fun _ ↦ 1) (fun _ ↦ one_pos) (fun _ _ _ _ ↦ True)
    (fun _ _ ↦ Eventually.of_forall fun _ _ _ ↦ trivial)
  have hA : ∀ j (q₀ qp qm : Rescaled (1 * r (φ j)) (PointedComponent 1 (p (ms (k j)))))
      (T E : ℝ), 0 < T → T ≤ dist q₀ qp → T ≤ dist q₀ qm →
      dist q₀ qp + dist q₀ qm - dist qp qm ≤ E → E < 2 * T →
      ∃ σ : ℝ → Rescaled (1 * r (φ j)) (PointedComponent 1 (p (ms (k j)))),
        IsPointedApprox σ 0 q₀ T E :=
    fun j q₀ qp qm T E hT hTp hTm hE hE2 ↦
      exists_isPointedApprox_real_rescaled (M := componentOpens (𝔼 1) (p (ms (k j))))
        (mul_pos one_pos (hr0 (φ j))) q₀ qp qm hT hTp hTm hE hE2
  have hline : IsLine (fun t ↦ (isometryEquivRescaledOne C) (γ t)) :=
    isLine_iff_isometry.2 ((isometryEquivRescaledOne C).isometry.comp hγ.isometry)
  obtain ⟨e⟩ := exists_isometryEquiv_real_of_approx_dim_one hA
    (isGeodesicSpace_rescaled hC) hq hline
  exact ⟨(isometryEquivRescaledOne C).trans e⟩

/-- **I1 (the Euclidean line is a tangent cone).** For `n = 1`, `(𝔼 1, 0)` is a tangent cone at a good
point `x'` of the limit measure, provided some geodesic tangent cone at `x'` is given. -/
theorem IsGoodPoint.isTangentCone_euclidean_of_dim_one (hn : n = 1)
    (hRic : ∀ i, RicciGE n (M i) (-1))
    {v : ℝ} (hv0 : 0 < v)
    (hv : ∀ i, v ≤ (notesVolume n (M i) (eball (p i) (ENNReal.ofReal 1))).toReal)
    (hΨi : ∀ i, Isometry (Ψi i)) (hΨ : Isometry Ψ)
    (hclause : ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
        dist (Ψi i (PointedComponent.base n (p i))) (Ψ x) ≤ ε ∧
        Ψi i '' closedBall (PointedComponent.base n (p i)) R ⊆
          cthickening ε (Ψ '' closedBall x (R + ε)) ∧
        Ψ '' closedBall x R ⊆
          cthickening ε (Ψi i '' closedBall (PointedComponent.base n (p i)) (R + ε)))
    {ms : ℕ → ℕ} (hms : StrictMono ms) {μ : Measure Z} [IsLocallyFiniteMeasure μ]
    (hconc : μ (range Ψ)ᶜ = 0)
    (hL : IsPushforwardLimit (fun i ↦ (hausdorffMeasureNotes (n : ℝ) :
      Measure (PointedComponent n (p i)))) Ψi ms μ)
    {x' : X} (hx' : IsGoodPoint n (μ.comap Ψ) x')
    {C : Type v} [MetricSpace C] [ProperSpace C] {o : C} (hC : IsGeodesicSpace C)
    (hT : IsTangentCone X x' C o) : IsTangentCone X x' (𝔼 1) 0 := by
  obtain ⟨e⟩ := IsGoodPoint.nonempty_isometryEquiv_real_of_dim_one hn hRic hv0 hv hΨi hΨ hclause
    hms hconc hL hx' hC hT
  exact isTangentCone_euclidean_of_isometryEquiv' hT (e.trans isometryEquivEuclideanOne.symm)

/-- **I1 (existence form).** For `n = 1`, if `X` is geodesic, then `(𝔼 1, 0)` is a tangent cone at
every good point `x'` of the limit measure (the tangent cone is produced by `exists_isTangentCone`,
which needs `IsGeodesicSpace X`). -/
theorem IsGoodPoint.isTangentCone_euclidean_of_dim_one' (hn : n = 1)
    (hRic : ∀ i, RicciGE n (M i) (-1))
    {v : ℝ} (hv0 : 0 < v)
    (hv : ∀ i, v ≤ (notesVolume n (M i) (eball (p i) (ENNReal.ofReal 1))).toReal)
    (hΨi : ∀ i, Isometry (Ψi i)) (hΨ : Isometry Ψ)
    (hclause : ∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
        dist (Ψi i (PointedComponent.base n (p i))) (Ψ x) ≤ ε ∧
        Ψi i '' closedBall (PointedComponent.base n (p i)) R ⊆
          cthickening ε (Ψ '' closedBall x (R + ε)) ∧
        Ψ '' closedBall x R ⊆
          cthickening ε (Ψi i '' closedBall (PointedComponent.base n (p i)) (R + ε)))
    {ms : ℕ → ℕ} (hms : StrictMono ms) {μ : Measure Z} [IsLocallyFiniteMeasure μ]
    (hconc : μ (range Ψ)ᶜ = 0)
    (hL : IsPushforwardLimit (fun i ↦ (hausdorffMeasureNotes (n : ℝ) :
      Measure (PointedComponent n (p i)))) Ψi ms μ)
    (hX : IsGeodesicSpace X) {x' : X} (hx' : IsGoodPoint n (μ.comap Ψ) x') :
    IsTangentCone X x' (𝔼 1) 0 := by
  have hBG := (isBGMeasure_limit (le_of_eq hn.symm) hRic hv0 hv hΨi hΨ hclause hms hconc hL).2.1
  subst hn
  obtain ⟨C, i₁, i₂, o, hC, hT⟩ := exists_isTangentCone hX le_rfl hBG x'
  exact IsGoodPoint.isTangentCone_euclidean_of_dim_one rfl hRic hv0 hv hΨi hΨ hclause hms hconc hL
    hx' hC hT

end Main

end RicciGeometry
