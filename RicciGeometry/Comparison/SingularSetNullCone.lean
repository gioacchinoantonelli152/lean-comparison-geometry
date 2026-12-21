module

public import RicciGeometry.Comparison.SingularSetLowDimOne
public import RicciGeometry.Splitting.SplitBlowup
public import RicciGeometry.GromovHausdorff.ProductLine

/-!
# Euclidean tangent cones at good points

For a good point `x'` of the vague limit `ν = μ.comap Ψ` of the component volumes of a noncollapsed
sequence with `Ric ≥ −1` (hypotheses of `IsGoodPoint.exists_cone_at`), and a geodesic limit `X`:

* `IsGoodPoint.exists_isometryEquiv_withLp_succ` — the induction step: if a geodesic tangent cone
  `C` at `x'` is isometric to `ℝᵏ × W` (`ℓ²` product, `W` proper geodesic) and `W` has two distinct
  points `w ≠ w'`, then `k + 1 ≤ n` and, for `2 ≤ n`, `C ≃ᵢ ℝ^{k+1} × W'` with `W'` proper
  geodesic. Route: `a = e⁻¹(0, w)`, `b = e⁻¹(0, w')` are cone vertices,
  so `C` contains a line through `a` and `b`; its `W`-projection is a line in `W` through
  `w = (e a).2`; blow-up approximants at `a` and the controlled splitting
  `tangentCone_split_succ` give the extra Euclidean factor.
* `IsGoodPoint.isTangentCone_euclidean` — for `2 ≤ n`, `(𝔼 n, 0)` is a tangent cone at `x'`:
  induction on `n − k` starting from `C ≃ᵢ ℝ⁰ × C`; when `W` is a point, `C ≃ᵢ ℝᵏ` with `n ≤ k`
  and `k ≤ n`, and the base point is then moved to `0`.
* `IsGoodPoint.isTangentCone_euclidean_of_one_le` — the same for `1 ≤ n` (the case `n = 1` is
  treated in dimension one).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter TopologicalSpace
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u v w

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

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

/-- **J1, induction step.** If a geodesic tangent cone `C` at a good point is isometric to
`ℝᵏ × W` (`W` proper geodesic with two distinct points), then `k + 1 ≤ n` and, for `2 ≤ n`, `C` is
isometric to `ℝ^{k+1} × W'` with `W'` proper geodesic. The hypotheses are those of
`IsGoodPoint.exists_cone_at` (with `2 ≤ n`). -/
theorem IsGoodPoint.exists_isometryEquiv_withLp_succ (hn : 2 ≤ n)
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
    (hT : IsTangentCone X x' C o) {k : ℕ} {W : Type v} [MetricSpace W] [ProperSpace W]
    (hW : IsGeodesicSpace W) (e : C ≃ᵢ WithLp 2 ((𝔼 k) × W)) {w w' : W} (hww : w ≠ w') :
    k + 1 ≤ n ∧ ∃ (W' : Type v) (_ : MetricSpace W'), ProperSpace W' ∧ IsGeodesicSpace W' ∧
      Nonempty (C ≃ᵢ WithLp 2 ((𝔼 (k + 1)) × W')) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨-, hBG, -⟩ := isBGMeasure_limit hn1 hRic hv0 hv hΨi hΨ hclause hms hconc hL
  have hk : k + 1 ≤ n := hT.succ_le_of_isometryEquiv_withLp hn1 hBG hW e hww
  refine ⟨hk, ?_⟩
  -- two cone vertices `a`, `b` in the slice `{0} × W`
  set a : C := e.symm (WithLp.toLp 2 (0, w)) with ha
  set b : C := e.symm (WithLp.toLp 2 (0, w')) with hb
  have hea : (e a).snd = w := by simp [ha]
  have heb : (e b).snd = w' := by simp [hb]
  have hab : a ≠ b := by
    intro h
    apply hww
    rw [← hea, ← heb, h]
  obtain ⟨Z₁, i₁, -, e₁, h₁⟩ := IsGoodPoint.exists_cone_at hn1 hRic hv0 hv hΨi hΨ hclause hms
    hconc hL hx' hC hT a
  obtain ⟨Z₂, i₂, -, e₂, h₂⟩ := IsGoodPoint.exists_cone_at hn1 hRic hv0 hv hΨi hΨ hclause hms
    hconc hL hx' hC hT b
  -- a line through `a` and `b`, and its projection to `W`
  obtain ⟨γ, hγ, hγ0, hγd⟩ := exists_isLine_of_two_vertices e₁ e₂ hab h₁ h₂
  have hline : IsLine (fun t ↦ e (γ t)) :=
    isLine_iff_isometry.2 (e.isometry.comp hγ.isometry)
  obtain ⟨σ, hσ, hσ0⟩ := exists_isLine_snd hline ⟨0, dist a b, by
    show (e (γ 0)).snd ≠ (e (γ (dist a b))).snd
    rw [hγ0, hγd, hea, heb]
    exact hww⟩
  have hσa : σ 0 = (e a).snd := by rw [hσ0]; exact congrArg (fun c ↦ (e c).snd) hγ0
  -- blow-up approximants recentred at `a`, then the controlled splitting
  obtain ⟨r, hr0, hrt, φ, hφ, hconv⟩ := hT
  obtain ⟨kk, z', q, -, -, -, hq⟩ := exists_blowup_approx hΨi hΨ hclause hms hC hr0 hconv a
    one_pos (ε := fun _ ↦ 1) (fun _ ↦ one_pos) (fun _ _ _ _ ↦ True)
    (fun _ _ ↦ Eventually.of_forall fun _ _ _ ↦ trivial)
  have hq1 := PointedGHCloseConverges.rescale_one (A := fun j ↦ PointedComponent n (p (ms (kk j))))
    (r := fun j ↦ r (φ j)) (fun j ↦ hr0 (φ j)) hq
  exact tangentCone_split_succ hn (by omega) (M := fun j ↦ M (ms (kk j)))
    (fun j ↦ ricciGE_normalize hn1 (hRic _)) (p := fun j ↦ p (ms (kk j)))
    (fun j ↦ hr0 (φ j)) (hrt.comp hφ.tendsto_atTop) q hC hq1 hW e hσ hσa

/-- **J1.** For `2 ≤ n` and a geodesic limit `X`, `(𝔼 n, 0)` is a tangent cone at every good point
`x'` of the limit measure. The hypotheses are those of `IsGoodPoint.exists_cone_at` (with `2 ≤ n`)
and `IsGeodesicSpace X` (needed by `exists_isTangentCone`; it holds for every Definition 9.6 limit
of the components, `isGeodesicSpace_of_pointedGHCloseConverges`). -/
theorem IsGoodPoint.isTangentCone_euclidean (hn : 2 ≤ n)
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
    IsTangentCone X x' (𝔼 n) 0 := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨-, hBG, -⟩ := isBGMeasure_limit hn1 hRic hv0 hv hΨi hΨ hclause hms hconc hL
  obtain ⟨C, _, _, o, hC, hT⟩ := exists_isTangentCone hX hn1 hBG x'
  suffices H : ∀ m k : ℕ, n - k = m → k ≤ n → ∀ (W : Type v) [MetricSpace W] [ProperSpace W],
      IsGeodesicSpace W → (C ≃ᵢ WithLp 2 ((𝔼 k) × W)) → IsTangentCone X x' (𝔼 n) 0 from
    H _ 0 rfl (Nat.zero_le _) C hC (isometryEquivWithLpZero C)
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro k hm hkn W _ _ hW e
  by_cases hsub : Subsingleton W
  · have := hsub
    have : Nonempty W := ⟨(e o).snd⟩
    let e' : C ≃ᵢ 𝔼 k := e.trans (isometryEquiv_withLp_subsingleton k)
    have hnk : n ≤ k := hT.le_of_isometryEquiv_euclidean hn1 hBG e'
    obtain rfl : k = n := le_antisymm hkn hnk
    exact isTangentCone_euclidean_of_isometryEquiv' hT e'
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨w, w', hww⟩ := exists_pair_ne W
    obtain ⟨hk, W', _, _, hW', ⟨e'⟩⟩ := IsGoodPoint.exists_isometryEquiv_withLp_succ hn hRic hv0
      hv hΨi hΨ hclause hms hconc hL hx' hC hT hW e hww
    exact ih (n - (k + 1)) (by omega) (k + 1) rfl hk W' hW' e'

/-- **J1 for `1 ≤ n`.** `(𝔼 n, 0)` is a tangent cone at every good point (cases `n = 1`, **I1**,
and `2 ≤ n`, **J1**). Same hypotheses as `IsGoodPoint.isTangentCone_euclidean` with `1 ≤ n`. -/
theorem IsGoodPoint.isTangentCone_euclidean_of_one_le (hn : 1 ≤ n)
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
    IsTangentCone X x' (𝔼 n) 0 := by
  rcases eq_or_lt_of_le hn with h1 | h2
  · have h1' : n = 1 := h1.symm
    have := IsGoodPoint.isTangentCone_euclidean_of_dim_one' h1' hRic hv0 hv hΨi hΨ hclause hms
      hconc hL hX hx'
    rw [h1']
    exact this
  · exact IsGoodPoint.isTangentCone_euclidean h2 hRic hv0 hv hΨi hΨ hclause hms hconc hL hX hx'

end Main

end RicciGeometry
