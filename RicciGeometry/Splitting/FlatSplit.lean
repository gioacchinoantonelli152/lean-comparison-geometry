module

public import RicciGeometry.Comparison.NCRicciLimit
public import RicciGeometry.Splitting.SplitBlowup
public import RicciGeometry.GromovHausdorff.ProductLine
public import RicciGeometry.Cone.ConeFlat

/-!
# Flat tangent cones split

If a tangent cone `C` of a pointed Gromov-Hausdorff limit `X` of complete Riemannian `n`-manifolds
with `Ric ≥ -1` (no volume hypothesis) contains an isometric copy of `ℝᵐ` through its base point,
`2 ≤ n` and `m ≤ n`, then `C ≃ᵢ ℝᵐ × W` (`ℓ²` product, `W` proper geodesic) with the base point sent
to `(0, w₀)`.

* `exists_isometryEquiv_withLp_of_isometry` — the volume-free core. Induction on `j ≤ m`: in
  `ℝʲ × W` with `j < m` some line `t ↦ ι (t v)` has non-constant `W`-part (otherwise `ι` would give an
  isometric embedding `ℝᵐ → ℝʲ`, impossible), `exists_isLine_snd` gives a line in `W`
  through `(e o).2`, and `tangentCone_split_succ` (with the approximants
  `exists_blowup_approx`) gives `ℝ^{j+1} × W'`. No packing hypothesis is needed: `j < m ≤ n` is all
  that `tangentCone_split_succ` asks.
* `IsNCRicciLimit.exists_isometryEquiv_withLp_of_isometry` — the noncollapsed wrapper.
-/

@[expose] public section

noncomputable section

open Set Metric Manifold Bundle Filter
open scoped ENNReal Manifold ContDiff Topology

universe u v w

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- A map into an `ℓ²` product whose second component is constant has an isometric first
component. -/
theorem isometry_fst_of_snd_const {A : Type*} {V : Type u} {W : Type v} [PseudoMetricSpace A]
    [PseudoMetricSpace V] [MetricSpace W] {g : A → WithLp 2 (V × W)} (hg : Isometry g)
    {w : W} (hw : ∀ y, (g y).snd = w) : Isometry (fun y ↦ (g y).fst) := by
  refine Isometry.of_dist_eq fun y z ↦ ?_
  have h4 := withLp_dist_sq (g y) (g z)
  rw [hw y, hw z, dist_self, hg.dist_eq y z] at h4
  show dist (g y).fst (g z).fst = dist y z
  have h5 : dist (g y).fst (g z).fst ^ 2 = dist y z ^ 2 := by rw [h4]; ring
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h5

/-- If the `W`-component of `g` is not constant on `ℝᵐ`, some line `t ↦ g (t v)`, `‖v‖ = 1`,
has non-constant `W`-component. -/
theorem exists_unit_line_snd_ne {m : ℕ} {Y : Type v} {T : Type*} {g : (𝔼 m) → Y} {s : Y → T}
    (h : ∃ y, s (g y) ≠ s (g 0)) :
    ∃ (v : 𝔼 m) (t : ℝ), ‖v‖ = 1 ∧ s (g (t • v)) ≠ s (g 0) := by
  obtain ⟨y, hy⟩ := h
  have hy0 : y ≠ 0 := fun h0 ↦ hy (by rw [h0])
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy0
  refine ⟨‖y‖⁻¹ • y, ‖y‖, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn], ?_⟩
  rwa [smul_smul, mul_inv_cancel₀ hn, one_smul]

section Main

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]

/-- **Flat tangent cone splits** (volume-free core). Let `(X, x)` be a pointed
Gromov-Hausdorff limit of the pointed components of complete Riemannian `n`-manifolds with
`Ric ≥ -1`, `(C, o)` a tangent cone of `X` at `x'`, `2 ≤ n`, `m ≤ n`, and `ι : ℝᵐ → C` an isometric
embedding with `ι 0 = o`. Then `C ≃ᵢ ℝᵐ × W` (`ℓ²` product, `W` proper geodesic in the universe
of `C`) with `o ↦ (0, w₀)`. -/
theorem exists_isometryEquiv_withLp_of_isometry {m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n)
    (hRic : ∀ i, RicciGE n (M i) (-1)) {p : ∀ i, M i}
    {X : Type v} [MetricSpace X] [ProperSpace X] {x : X}
    (hconv : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x)
    {x' : X} {C : Type v} [MetricSpace C] [ProperSpace C] {o : C} (hT : IsTangentCone X x' C o)
    {ι : (𝔼 m) → C} (hι : Isometry ι) (hι0 : ι 0 = o) :
    ∃ (W : Type v) (_ : MetricSpace W), ProperSpace W ∧ IsGeodesicSpace W ∧
      ∃ (e : C ≃ᵢ WithLp 2 ((𝔼 m) × W)) (w₀ : W), e o = WithLp.toLp 2 (0, w₀) := by
  have hX : IsGeodesicSpace X := isGeodesicSpace_of_pointedGHCloseConverges
    (fun i ↦ isGeodesicSpace_pointedComponent (p i)) hconv.pointedGHCloseConverges
  obtain ⟨r, hr0, hrt, φ, hφ, hconvC⟩ := hT
  have hC : IsGeodesicSpace C := isGeodesicSpace_of_pointedGHCloseConverges
    (fun j ↦ isGeodesicSpace_rescaled hX) hconvC.pointedGHCloseConverges
  obtain ⟨Z, _, hc, hsep, Ψi, Ψ, hΨi, hΨ, hclause⟩ := id hconv
  -- one splitting step
  have step : ∀ j, j < m → ∀ (W : Type v) [MetricSpace W] [ProperSpace W], IsGeodesicSpace W →
      ∀ e : C ≃ᵢ WithLp 2 ((𝔼 j) × W), ∃ (W' : Type v) (_ : MetricSpace W'), ProperSpace W' ∧
        IsGeodesicSpace W' ∧ Nonempty (C ≃ᵢ WithLp 2 ((𝔼 (j + 1)) × W')) := by
    intro j hj W _ _ hW e
    have hnc : ∃ y, (e (ι y)).snd ≠ (e (ι 0)).snd := by
      by_contra hcon
      push Not at hcon
      exact not_exists_isometry_euclidean_of_lt hj
        ⟨_, isometry_fst_of_snd_const (g := fun y ↦ e (ι y))
          (e.isometry.comp hι) (w := (e (ι 0)).snd) hcon⟩
    obtain ⟨v, t, hv, hvt⟩ := exists_unit_line_snd_ne (g := fun y ↦ e (ι y))
      (s := fun a ↦ a.snd) hnc
    have hline : IsLine (fun t : ℝ ↦ e (ι (t • v))) := fun s t ↦ by
      rw [e.dist_eq, hι.dist_eq, dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs]
    obtain ⟨σ, hσ, hσ0⟩ := exists_isLine_snd hline ⟨t, 0, by simpa using hvt⟩
    have hσ' : σ 0 = (e o).snd := by rw [hσ0]; simp [hι0]
    obtain ⟨kk, z', q, -, -, -, hq⟩ := exists_blowup_approx (n := n) (M := M) (p := p) hΨi hΨ
      hclause (ms := fun i ↦ i) (fun a b hab ↦ hab) hC hr0 hconvC o (R := 1) one_pos
      (ε := fun _ ↦ 1) (fun _ ↦ one_pos) (fun _ _ _ _ ↦ True)
      (fun _ _ ↦ Eventually.of_forall fun _ _ _ ↦ trivial)
    have hq1 := PointedGHCloseConverges.rescale_one
      (A := fun j ↦ PointedComponent n (p (kk j))) (r := fun j ↦ r (φ j))
      (fun j ↦ hr0 (φ j)) hq
    exact tangentCone_split_succ hn (lt_of_lt_of_le hj hm) (M := fun j ↦ M (kk j))
      (fun j ↦ ricciGE_normalize (by omega) (hRic _)) (p := fun j ↦ p (kk j))
      (fun j ↦ hr0 (φ j)) (hrt.comp hφ.tendsto_atTop) q hC hq1 hW e hσ hσ'
  -- induction on `j ≤ m`
  have ind : ∀ j, j ≤ m → ∃ (W : Type v) (_ : MetricSpace W), ProperSpace W ∧
      IsGeodesicSpace W ∧ Nonempty (C ≃ᵢ WithLp 2 ((𝔼 j) × W)) := by
    intro j
    induction j with
    | zero => exact fun _ ↦ ⟨C, inferInstance, inferInstance, hC, ⟨isometryEquivWithLpZero C⟩⟩
    | succ j ih =>
      intro hj
      obtain ⟨W, _, _, hW, ⟨e⟩⟩ := ih (by omega)
      exact step j (by omega) W hW e
  obtain ⟨W, _, hP, hW, ⟨e⟩⟩ := ind m le_rfl
  obtain ⟨e', he'⟩ := exists_isometryEquiv_withLp_apply_eq e o
  exact ⟨W, inferInstance, hP, hW, e', _, he'⟩

end Main

namespace IsNCRicciLimit

/-- **Flat tangent cones of noncollapsed Ricci limits split** (wrapper of
`exists_isometryEquiv_withLp_of_isometry`; no packing hypothesis is needed since
`m ≤ n` already gives `j < n` along the induction). -/
theorem exists_isometryEquiv_withLp_of_isometry {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n)
    {X : Type v} [MetricSpace X] [ProperSpace X] {x : X} (h : IsNCRicciLimit.{u, v} n X x)
    {x' : X} {C : Type v} [MetricSpace C] [ProperSpace C] {o : C} (hT : IsTangentCone X x' C o)
    {ι : (𝔼 m) → C} (hι : Isometry ι) (hι0 : ι 0 = o) :
    ∃ (W : Type v) (_ : MetricSpace W), ProperSpace W ∧ IsGeodesicSpace W ∧
      ∃ (e : C ≃ᵢ WithLp 2 ((𝔼 m) × W)) (w₀ : W), e o = WithLp.toLp 2 (0, w₀) := by
  obtain ⟨M, _, _, _, _, _, _, _, _, _, hRic, p, -, hconv⟩ := h
  exact RicciGeometry.exists_isometryEquiv_withLp_of_isometry hn hm hRic hconv hT hι hι0

end IsNCRicciLimit

end RicciGeometry
