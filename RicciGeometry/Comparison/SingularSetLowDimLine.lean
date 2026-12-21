module

public import RicciGeometry.Cone.Rescale
public import RicciGeometry.GromovHausdorff.ConvergenceGluing
public import RicciGeometry.GromovHausdorff.LimitGeodesic
public import RicciGeometry.GromovHausdorff.LimitUnique
public import RicciGeometry.GromovHausdorff.Line
public import RicciGeometry.Splitting.RicciLimitLowDim

/-!
# A geodesic limit of one-dimensional-like spaces with a line is `ℝ`

* `exists_isometryEquiv_real_of_approx_dim_one`: if every `A i` satisfies the interval
  approximation property of a complete connected `1`-manifold
  (`exists_isPointedApprox_real_of_dim_one`) and `(A i, a i) → (Y, y)` weakly with `Y` proper,
  geodesic and containing a line, then `Y ≃ᵢ ℝ`. This is the proof of
  `ricciLimit_isometryEquiv_real_of_eq_one` made independent of the sequence of manifolds.
* `exists_isPointedApprox_real_rescaled`: the approximation property is scale invariant, so it holds
  for `Rescaled s (PointedComponent 1 p)`.
-/

@[expose] public section

noncomputable section

open Set Metric Manifold Bundle Filter
open scoped ENNReal Manifold ContDiff Topology

universe u v w

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **A geodesic limit of spaces approximated by intervals, containing a line, is `ℝ`.** The
hypothesis `hA` is the interval-approximation property of complete connected `1`-manifolds
(`exists_isPointedApprox_real_of_dim_one`), stated for the spaces `A i`. -/
theorem exists_isometryEquiv_real_of_approx_dim_one {A : ℕ → Type u} [∀ i, MetricSpace (A i)]
    (hA : ∀ i (q₀ qp qm : A i) (T E : ℝ), 0 < T → T ≤ dist q₀ qp → T ≤ dist q₀ qm →
      dist q₀ qp + dist q₀ qm - dist qp qm ≤ E → E < 2 * T →
      ∃ σ : ℝ → A i, IsPointedApprox σ 0 q₀ T E)
    {Y : Type v} [MetricSpace Y] [ProperSpace Y] (hX : IsGeodesicSpace Y) {a : ∀ i, A i} {y : Y}
    (hconv : PointedGHCloseConverges a y) {γ : ℝ → Y} (hγ : IsLine γ) :
    Nonempty (Y ≃ᵢ ℝ) := by
  classical
  obtain ⟨q, hq, -⟩ := PointedConverges.exists_recenter hX
    (hconv.pointedConverges hX) (γ 0)
  obtain ⟨S, η, h, hS, hη, hh⟩ := hq
  set T : ℕ → ℝ := fun i ↦ S i / 2 - 3 * η i with hTdef
  set E : ℕ → ℝ := fun i ↦ 9 * η i + 2 * (7 * η i) with hEdef
  have hσ : ∀ i, ∃ σ : ℝ → Y, (IsPointedApprox (h i) (q i) (γ 0) (S i) (η i) ∧ 1 ≤ S i ∧
      η i ≤ 1 / 100) → IsPointedApprox σ 0 (γ 0) (T i) (E i) := by
    intro i
    by_cases hi : IsPointedApprox (h i) (q i) (γ 0) (S i) (η i) ∧ 1 ≤ S i ∧ η i ≤ 1 / 100
    · obtain ⟨hi1, hS1, hη1⟩ := hi
      have hη0 : 0 ≤ η i := hi1.nonneg (by linarith)
      obtain ⟨hbar, hbar1, -, -⟩ := hi1.exists_quasiInverse
      set A' := S i / 2 with hA'
      have hmem : ∀ t : ℝ, |t| ≤ A' → γ t ∈ closedBall (γ 0) (S i) := fun t ht ↦ by
        rw [mem_closedBall, hγ t 0, sub_zero]
        linarith
      have hA0 : 0 ≤ A' := by linarith
      have hp := hmem A' (by rw [abs_of_nonneg hA0])
      have hm := hmem (-A') (by rw [abs_neg, abs_of_nonneg hA0])
      have h0 := hmem 0 (by rw [abs_zero]; linarith)
      have gA : dist (γ 0) (γ A') = A' := by rw [hγ 0 A', zero_sub, abs_neg, abs_of_nonneg hA0]
      have gmA : dist (γ 0) (γ (-A')) = A' := by
        rw [hγ 0 (-A'), zero_sub, neg_neg, abs_of_nonneg hA0]
      have gpm : dist (γ A') (γ (-A')) = 2 * A' := by
        rw [hγ A' (-A'), sub_neg_eq_add, abs_of_nonneg (by linarith)]; ring
      have dp := hbar1.distortion _ h0 _ hp
      have dm := hbar1.distortion _ h0 _ hm
      have dpm := hbar1.distortion _ hp _ hm
      rw [hbar1.map_base, gA, abs_le] at dp
      rw [hbar1.map_base, gmA, abs_le] at dm
      rw [gpm, abs_le] at dpm
      obtain ⟨σ₀, hσ₀⟩ := hA i (q i) (hbar (γ A')) (hbar (γ (-A'))) (T i) (9 * η i)
        (show 0 < S i / 2 - 3 * η i by linarith)
        (show S i / 2 - 3 * η i ≤ dist (q i) (hbar (γ A')) by linarith)
        (show S i / 2 - 3 * η i ≤ dist (q i) (hbar (γ (-A'))) by linarith)
        (show dist (q i) (hbar (γ A')) + dist (q i) (hbar (γ (-A'))) -
          dist (hbar (γ A')) (hbar (γ (-A'))) ≤ 9 * η i by linarith)
        (show 9 * η i < 2 * (S i / 2 - 3 * η i) by linarith)
      obtain ⟨h', hh', -⟩ := (hi1.ghClose (by linarith)).exists_isPointedApprox hX
        (show (0 : ℝ) ≤ S i / 2 - 3 * η i by linarith)
        (show S i / 2 - 3 * η i ≤ S i by linarith)
      exact ⟨fun t ↦ h' (σ₀ t), fun _ ↦ hσ₀.comp hh'⟩
    · exact ⟨fun _ ↦ γ 0, fun h' ↦ absurd h' hi⟩
  choose σ hσ using hσ
  have hTt : Tendsto T atTop atTop := by
    have h3 : Tendsto (fun i ↦ -(3 * η i)) atTop (𝓝 (-(3 * 0))) := (hη.const_mul 3).neg
    have := (hS.atTop_div_const (by norm_num : (0 : ℝ) < 2)).atTop_add h3
    refine this.congr fun i ↦ ?_
    simp only [hTdef]
    ring
  have hEt : Tendsto E atTop (𝓝 0) := by
    have := (hη.const_mul 9).add ((hη.const_mul 7).const_mul 2)
    have h0 : (9 : ℝ) * 0 + 2 * (7 * 0) = 0 := by norm_num
    rw [h0] at this
    exact this
  have hconst : PointedConverges (Z := fun _ : ℕ ↦ ℝ) (fun _ ↦ (0 : ℝ)) (γ 0) := by
    refine ⟨T, E, σ, hTt, hEt, ?_⟩
    filter_upwards [hh, hS.eventually_ge_atTop 1, hη.eventually (ge_mem_nhds
      (by norm_num : (0 : ℝ) < 1 / 100))] with i h1 h2 h3
    exact hσ i ⟨h1, h2, h3⟩
  obtain ⟨e, -⟩ := exists_isometryEquiv_of_pointedConverges hconst
  exact ⟨e.symm⟩

section Rescaled

variable {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 1) M] [IsManifold 𝓘(ℝ, 𝔼 1) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 1) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 1) ∞ (𝔼 1) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 1) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 1) M] [CompleteSpace M] [ConnectedSpace M]

/-- **Scale invariance of `exists_isPointedApprox_real_of_dim_one`**: the interval approximation
property holds in `(M, s⁻¹ d)`, `s > 0`, for a complete connected `1`-manifold `M`. -/
theorem exists_isPointedApprox_real_rescaled {s : ℝ} (hs : 0 < s)
    (q₀ qp qm : Rescaled s (MetricOf M)) {T E : ℝ} (hT : 0 < T) (hTp : T ≤ dist q₀ qp)
    (hTm : T ≤ dist q₀ qm) (hE : dist q₀ qp + dist q₀ qm - dist qp qm ≤ E) (hE2 : E < 2 * T) :
    ∃ σ : ℝ → Rescaled s (MetricOf M), IsPointedApprox σ 0 q₀ T E := by
  have hd : ∀ a b : Rescaled s (MetricOf M), dist a b = s⁻¹ * dist (ofRescaled a) (ofRescaled b) :=
    dist_rescaled hs
  have hsT : 0 < s * T := mul_pos hs hT
  rw [hd] at hTp hTm
  rw [hd q₀ qp, hd q₀ qm, hd qp qm] at hE
  have hE' : dist (ofRescaled q₀) (ofRescaled qp) + dist (ofRescaled q₀) (ofRescaled qm) -
      dist (ofRescaled qp) (ofRescaled qm) ≤ s * E := by
    have h := mul_le_mul_of_nonneg_left hE hs.le
    have e : s * (s⁻¹ * dist (ofRescaled q₀) (ofRescaled qp) +
        s⁻¹ * dist (ofRescaled q₀) (ofRescaled qm) - s⁻¹ * dist (ofRescaled qp) (ofRescaled qm)) =
        dist (ofRescaled q₀) (ofRescaled qp) + dist (ofRescaled q₀) (ofRescaled qm) -
        dist (ofRescaled qp) (ofRescaled qm) := by field_simp
    linarith
  obtain ⟨σ₀, hσ₀⟩ := exists_isPointedApprox_real_of_dim_one
    (M := M) (ofMetricOf (ofRescaled q₀)) (ofMetricOf (ofRescaled qp))
    (ofMetricOf (ofRescaled qm)) (T := s * T) (E := s * E) hsT
    ((le_inv_mul_iff₀ hs).1 hTp) ((le_inv_mul_iff₀ hs).1 hTm) hE'
    (by have := mul_lt_mul_of_pos_left hE2 hs; linarith)
  simp only [toMetricOf_ofMetricOf] at hσ₀
  have hR : ∀ t t' : ℝ, dist (s * t) (s * t') = s * dist t t' := fun t t' ↦ by
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hs]
  refine ⟨fun t ↦ toRescaled s (σ₀ (s * t)), ?_, ?_, ?_, ?_⟩
  · intro t ht
    have h1 := hσ₀.mapsTo (x := s * t) (by
      rw [mem_closedBall] at ht ⊢
      have := hR t 0
      rw [mul_zero] at this
      rw [this]
      exact mul_le_mul_of_nonneg_left ht hs.le)
    rw [mem_closedBall] at h1 ⊢
    rw [hd]
    exact (inv_mul_le_iff₀ hs).2 h1
  · show toRescaled s (σ₀ (s * 0)) = q₀
    rw [mul_zero, hσ₀.map_base]
    rfl
  · intro t ht t' ht'
    have h1 := hσ₀.distortion (s * t) (by
      rw [mem_closedBall] at ht ⊢
      have := hR t 0
      rw [mul_zero] at this
      rw [this]
      exact mul_le_mul_of_nonneg_left ht hs.le) (s * t') (by
      rw [mem_closedBall] at ht' ⊢
      have := hR t' 0
      rw [mul_zero] at this
      rw [this]
      exact mul_le_mul_of_nonneg_left ht' hs.le)
    rw [hR] at h1
    show |dist (toRescaled s (σ₀ (s * t))) (toRescaled s (σ₀ (s * t'))) - dist t t'| ≤ E
    rw [dist_toRescaled hs]
    have e : dist t t' = s⁻¹ * (s * dist t t') := by field_simp
    rw [e, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hs)]
    calc _ ≤ s⁻¹ * (s * E) := by gcongr
      _ = E := by field_simp
  · intro y hy
    rw [mem_closedBall, hd] at hy
    obtain ⟨c, hc, hcd⟩ := hσ₀.dense (ofRescaled y) (by
      rw [mem_closedBall]
      exact (inv_mul_le_iff₀ hs).1 hy)
    refine ⟨c / s, ?_, ?_⟩
    · rw [mem_closedBall, Real.dist_eq, sub_zero] at hc ⊢
      rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
      linarith
    · show dist (toRescaled s (σ₀ (s * (c / s)))) y ≤ E
      rw [mul_div_cancel₀ _ hs.ne', hd]
      rw [ofRescaled_toRescaled]
      calc _ ≤ s⁻¹ * (s * E) := by gcongr
        _ = E := by field_simp

end Rescaled

end RicciGeometry
