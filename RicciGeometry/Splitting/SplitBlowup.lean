module

public import RicciGeometry.Splitting.SplitBlowupSplit
public import RicciGeometry.Splitting.SplitLimitSucc

/-!
# One more Euclidean factor on a blow-up limit

If `C ≃ᵢ ℝᵏ × W` is a pointed limit of rescaled pointed components `(M j, s_j⁻¹ d, q j)` with
`Ric ≥ -(n-1)` and `s_j → 0`, and `W` contains a line through `(e o).2`, then
`C ≃ᵢ ℝ^{k+1} × W'` with `W'` proper geodesic in the universe of `C`.  Diagonal choice
`ε_m = 1/(m+2)` in `eventually_isSplit_rescaled_of_blowup`, then the abstract limit statement
`isometryEquiv_withLp_succ_of_eventually_isSplit`.
-/

@[expose] public section

noncomputable section

open Set Metric Manifold Bundle Filter
open scoped ENNReal Manifold ContDiff Topology

universe u v

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Euclidean space is locally connected (a shortcut for instance search on the model space). -/
local instance instLocallyConnectedSpaceEuclideanBlowup' (n : ℕ) : LocallyConnectedSpace (𝔼 n) :=
  inferInstance

/-- `1/(m+2) → 0`. -/
theorem tendsto_one_div_nat_add_two_atTop :
    Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)

/-- **A tangent cone splitting off `ℝᵏ` splits off `ℝ^{k+1}`** when it contains a further line
(Lemma 4.1 plus the diagonal argument; `R = 1` blow-up statement). -/
theorem tangentCone_split_succ {n k : ℕ} (hn : 2 ≤ n) (hk : k < n)
    {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
    [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
    [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
    (hRic : ∀ i, RicciGE n (M i) (((n : ℝ) - 1) * (-1))) {p : ∀ i, M i}
    {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (hs0 : Tendsto s atTop (𝓝 0))
    (q : ∀ j, PointedComponent n (p j))
    {C : Type v} [MetricSpace C] [ProperSpace C] (hC : IsGeodesicSpace C) {o : C}
    (hconv : PointedGHCloseConverges (X := fun j ↦ Rescaled (s j) (PointedComponent n (p j)))
      (fun j ↦ toRescaled (s j) (q j)) o)
    {W : Type v} [MetricSpace W] [ProperSpace W] (hW : IsGeodesicSpace W)
    (e : C ≃ᵢ WithLp 2 ((𝔼 k) × W)) {σ : ℝ → W} (hσ : IsLine σ) (hσ0 : σ 0 = (e o).snd) :
    ∃ (W' : Type v) (_ : MetricSpace W'), ProperSpace W' ∧ IsGeodesicSpace W' ∧
      Nonempty (C ≃ᵢ WithLp 2 ((𝔼 (k + 1)) × W')) := by
  set εs : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 2) with hεs
  have hεs0 : ∀ m, 0 < εs m := fun m ↦ by positivity
  have hεs1 : ∀ m, εs m < 1 := fun m ↦ by
    simp only [hεs]
    rw [div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hsplit : ∀ m, ∀ᶠ j in atTop, IsSplit (k + 1) (εs m) 1 (toRescaled (s j) (q j)) :=
    fun m ↦ eventually_isSplit_rescaled_of_blowup hn hk hRic hs hs0 q hC hconv hW e hσ hσ0
      (hεs0 m) (hεs1 m)
  obtain ⟨mm, hmm, hmmP⟩ := exists_tendsto_atTop_eventually hsplit
  exact isometryEquiv_withLp_succ_of_eventually_isSplit
    (A := fun j ↦ Rescaled (s j) (PointedComponent n (p j)))
    (fun j ↦ isGeodesicSpace_rescaled (isGeodesicSpace_pointedComponent (p j))) hC hconv
    (ε := fun j ↦ εs (mm j)) (tendsto_one_div_nat_add_two_atTop.comp hmm)
    (Eventually.of_forall fun j ↦ hεs0 _) hmmP

end RicciGeometry
