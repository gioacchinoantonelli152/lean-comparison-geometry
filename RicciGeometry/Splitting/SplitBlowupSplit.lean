module

public import RicciGeometry.Splitting.SplitBlowupRescale
public import RicciGeometry.Splitting.RicciLimitCover
public import RicciGeometry.GromovHausdorff.ProductLine
public import RicciGeometry.GromovHausdorff.Precompactness
public import IntermediateCurvature.Splitting.Lemma41

/-!
# Splitting of the blow-up approximants

If the rescaled pointed components `(M j, s_j⁻¹ d, q j)` with `Ric ≥ -(n-1)` converge to a proper
geodesic space `C ≃ᵢ ℝᵏ × W` pointed at `o`, and `W` contains a line through `(e o).2`, then for
every `ε ∈ (0,1)` the approximants are eventually `(k+1, ε)`-split at unit scale.  Route: Lemma 4.1
(`lemma41Input`) at scale `s j` on the unrescaled component; the pointed approximation is scaled up
by `GHClose.scale`/`prodScale` and the conclusion scaled back by `isSplit_rescaled`.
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
local instance instLocallyConnectedSpaceEuclideanBlowup (n : ℕ) : LocallyConnectedSpace (𝔼 n) :=
  inferInstance

/-- **Eventual `(k+1, ε)`-splitting of blow-up approximants** (Lemma 4.1 at scale `s j`). -/
theorem eventually_isSplit_rescaled_of_blowup {n k : ℕ} (hn : 2 ≤ n) (hk : k < n)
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
    (e : C ≃ᵢ WithLp 2 ((𝔼 k) × W)) {σ : ℝ → W} (hσ : IsLine σ) (hσ0 : σ 0 = (e o).snd)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ j in atTop, IsSplit (k + 1) ε 1 (toRescaled (s j) (q j)) := by
  obtain ⟨hL, hδ0, hδ1, H⟩ := lemma41Input.{u} n k hn hk ε hε hε1
  have hL0 : 0 ≤ L41 n k ε := le_trans (inv_pos.2 hε).le hL.le
  -- normalise the splitting and move the factor to the universe of the manifolds
  obtain ⟨e₁, he₁⟩ := exists_isometryEquiv_withLp_apply_eq e o
  obtain ⟨W', _, ⟨eW⟩⟩ : ∃ (W' : Type u) (_ : MetricSpace W'), Nonempty (W ≃ᵢ W') :=
    exists_isometryEquiv_univ W
  have : ProperSpace W' := ProperSpace.of_isometryEquiv eW
  have hW' : IsGeodesicSpace W' := hW.of_isometryEquiv eW
  obtain ⟨e2, he2⟩ : ∃ e2 : C ≃ᵢ WithLp 2 ((𝔼 k) × W'),
      e2 o = WithLp.toLp 2 (0, eW (e o).snd) :=
    ⟨e₁.trans (IsometryEquiv.withLpProdCongr 2 (IsometryEquiv.refl _) eW), by
      simp only [IsometryEquiv.trans_apply, he₁]
      exact WithLp.ofLp_injective 2 (Prod.ext rfl rfl)⟩
  have hσ' : ∀ a b, dist (eW (σ a)) (eW (σ b)) = |a - b| := fun a b ↦ by
    rw [eW.dist_eq]; exact hσ a b
  obtain ⟨S, η, h, hS, hη, hh⟩ := hconv.pointedConverges hC
  have hlim : Tendsto (fun j ↦ ((n : ℝ) - 1) * s j ^ 2) atTop (𝓝 0) := by
    simpa using (hs0.pow 2).const_mul ((n : ℝ) - 1)
  filter_upwards [hh, hS.eventually_ge_atTop (L41 n k ε + 1),
    hη.eventually (ge_mem_nhds (show (0 : ℝ) < δs41 n k ε / 6 from div_pos hδ0 (by norm_num))),
    hlim.eventually (ge_mem_nhds hδ0)] with j hi hSj hηj hsq
  have : Fact (0 < s j) := ⟨hs j⟩
  have hη0 : 0 ≤ η j := hi.nonneg (by linarith)
  have hc : GHClose (h j) (toRescaled (s j) (q j)) o (L41 n k ε) (δs41 n k ε) :=
    ((hi.ghClose (by linarith)).restrict hC.hasApproxSegments hL0 (by linarith)).mono
      (by unfold recenterConst; linarith)
  have hc₃ := (hc.isometryEquiv_comp e2).scale (c := s j) (hs j) (φ := toRescaled (s j))
    toRescaled_surjective
    (fun a b ↦ by
      rw [dist_toRescaled (hs j), ← mul_assoc, mul_inv_cancel₀ (hs j).ne', one_mul]) (ψ := prodScale (s j))
    prodScale_surjective dist_prodScale (a := q j)
  rw [he2, prodScale_toLp, smul_zero, mul_comm (s j) (L41 n k ε),
    mul_comm (s j) (δs41 n k ε)] at hc₃
  obtain ⟨γ, hγ0, hγ⟩ := ScaledMetric.exists_segment_scaled (c := s j) (L := L41 n k ε)
    (z := eW (e o).snd) ⟨fun t ↦ eW (σ t), by simp [hσ0], fun a _ b _ ↦ hσ' a b⟩
  have hpos : 0 < s j ^ 2 := pow_pos (hs j) 2
  have h₁ : -(δs41 n k ε / s j ^ 2) ≤ ((n : ℝ) - 1) * (-1) := by
    have := (le_div_iff₀ hpos).2 hsq
    linarith
  have hRic' : RicciGE n (componentOpens (𝔼 n) (p j)) (-(δs41 n k ε / s j ^ 2)) :=
    ricciGE_restrict _ (ricciGE_mono_l41 (hRic j) h₁)
  refine isSplit_rescaled (hs j) (H (componentOpens (𝔼 n) (p j)) (ofMetricOf (q j)) (s j) (hs j)
    hRic' (ScaledMetric (s j) W') inferInstance (ScaledMetric.isGeodesicSpace_scaled hW')
    (ScaledMetric.toScaled (s j) (eW (e o).snd)) ⟨_, hc₃⟩ ⟨γ, hγ0, fun a ha b hb ↦ ?_⟩)
  rw [mul_comm (L41 n k ε) (s j)] at ha hb
  exact hγ a ha b hb

end RicciGeometry
