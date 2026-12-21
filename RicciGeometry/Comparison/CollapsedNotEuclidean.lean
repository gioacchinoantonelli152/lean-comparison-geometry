module

public import RicciGeometry.Comparison.CollapsedRicciLimit
public import RicciGeometry.Comparison.VolumeConvergenceLowerFinal
public import RicciGeometry.Comparison.Corollary1620

/-!
# A collapsed Ricci limit is never `𝔼 n`

Theorem 16.18, first part (Colding's volume convergence), forbids a collapsed Ricci limit `C` from
being isometric to `𝔼 n` (`n ≥ 1`): rescaling by a fixed `σ` with `Ric ≥ -σ² ≥ -Λ`, the unit balls of
the rescaled manifolds are Gromov-Hausdorff close to the Euclidean unit ball, so by 16.18 the volume
of the rescaled `B_{1/2}` is bounded below by `ω_n 2^{-n} / 2`, while it is `σ^{-n} |B_{σ/2}(p_i)| → 0`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u w

namespace RicciGeometry

open IntermediateCurvature OpenSubset Rescale

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **A collapsed Ricci limit is never isometric to `𝔼 n`** (`n ≥ 1`; Theorem 16.18, first part). -/
theorem IsCollapsedRicciLimit.not_isometryEquiv_euclidean {n : ℕ} {C : Type w} [MetricSpace C]
    [ProperSpace C] {o : C} (hn : 1 ≤ n) (h : IsCollapsedRicciLimit.{u, w} n C o)
    (e : C ≃ᵢ (𝔼 n)) : False := by
  have hCg : IsGeodesicSpace C := h.isGeodesicSpace
  obtain ⟨M, _, _, _, _, _, _, _, _, _, hRic, p, hv, hconv⟩ := h
  have hω : 0 < unitBallVolume n := unitBallVolume_pos (Nat.cast_nonneg n)
  set ε : ℝ := unitBallVolume n * (1 / 2) ^ n / 2 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨Λ, hΛ, δ, hδ, F⟩ := theorem_16_18_vol_lower.{u} n hε0
  set σ : ℝ := min 1 Λ with hσdef
  have hσ : 0 < σ := lt_min one_pos hΛ
  have hσ1 : σ ≤ 1 := min_le_left _ _
  have hσΛ : σ ≤ Λ := min_le_right _ _
  have : Fact (0 < σ⁻¹) := ⟨inv_pos.2 hσ⟩
  -- convergence of the rescaled components
  have hconvσ := hconv.pointedGHCloseConverges.rescale hσ
  have hW := pointedGHCloseConverges_of_rescaleComponent (M := M) (p := p)
    (q := fun i ↦ PointedComponent.base n (p i)) (s := fun _ ↦ σ) (fun _ ↦ hσ) hconvσ
  have hAg : ∀ i, HasApproxSegments (PointedComponent n (toRescale σ⁻¹ (p i))) := fun i ↦
    (isGeodesicSpace_pointedComponent _).hasApproxSegments
  have hBg : HasApproxSegments (Rescaled σ C) := (isGeodesicSpace_rescaled hCg).hasApproxSegments
  have hlim := tendsto_pghEDist_eball_of_weak hW hAg hBg one_pos
  have hδ2 : (0 : ℝ≥0∞) < ENNReal.ofReal (δ / 2) := ENNReal.ofReal_pos.2 (by positivity)
  -- the limit ball is Euclidean
  have hB0 : pghEDist (EBall (toRescaled σ o) 1) (EBall (0 : 𝔼 n) 1) (EBall.center _ one_pos)
      (EBall.center 0 one_pos) = 0 := by
    have h1 := pghEDist_eball_toRescaled' o hσ one_pos hσ (mul_one σ) n
    rw [pghEDist_eball_eq_zero_of_isometryEquiv e o hσ] at h1
    have h2 : ENNReal.ofReal σ ≠ 0 := by simpa using hσ
    exact (mul_eq_zero.1 h1.symm).resolve_left h2
  -- unit balls of the rescaled manifolds are Euclidean-close
  have hclose : ∀ᶠ i in atTop, pghEDist (EBall (toRescale σ⁻¹ (p i)) 1) (EBall (0 : 𝔼 n) 1)
      (EBall.center _ one_pos) (EBall.center 0 one_pos) < ENNReal.ofReal δ := by
    filter_upwards [hlim.eventually (gt_mem_nhds hδ2)] with i hi
    have t1 := pghEDist_triangle (EBall.center (toRescale σ⁻¹ (p i)) one_pos)
      (EBall.center (PointedComponent.base n (toRescale σ⁻¹ (p i))) one_pos)
      (EBall.center (0 : 𝔼 n) one_pos)
    have t2 := pghEDist_triangle (EBall.center (PointedComponent.base n (toRescale σ⁻¹ (p i)))
      one_pos) (EBall.center (toRescaled σ o) one_pos) (EBall.center (0 : 𝔼 n) one_pos)
    rw [pghEDist_eball_pointedComponent (n := n)] at t1
    rw [hB0, add_zero] at t2
    have : pghEDist (EBall (toRescale σ⁻¹ (p i)) 1) (EBall (0 : 𝔼 n) 1) (EBall.center _ one_pos)
        (EBall.center 0 one_pos) < ENNReal.ofReal (δ / 2) :=
      lt_of_le_of_lt (t1.trans (by rw [zero_add]; exact t2)) hi
    refine this.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  -- Colding: the rescaled half-ball has volume at least `ε`
  have hlow : ∀ᶠ i in atTop, ε < ballVolume (notesVolume n (Rescale σ⁻¹ (M i)))
      (toRescale σ⁻¹ (p i)) (1 / 2) := by
    filter_upwards [hclose] with i hi
    have hRicσ : RicciGE n (Rescale σ⁻¹ (M i)) (-Λ) := by
      have h2 := (ricciGE_rescale_iff (n := n) (M := M i) (c := σ⁻¹) (-1)).2 (hRic i)
      have hle : (-Λ : ℝ) ≤ -1 / σ⁻¹ ^ 2 := by
        rw [inv_pow, div_inv_eq_mul]
        nlinarith [mul_pos hσ hσ]
      exact fun x e v ↦ (mul_le_mul_of_nonneg_right hle (by positivity)).trans (h2 x e v)
    have := F (Rescale σ⁻¹ (M i)) (notesVolume n (Rescale σ⁻¹ (M i)))
      isRiemannianVolume_notesVolume hRicσ (toRescale σ⁻¹ (p i)) hi
    unfold ballVolume
    linarith
  -- collapse: the rescaled half-ball has volume tending to `0`
  set K : ℝ := (σ⁻¹) ^ n with hK
  have hK0 : 0 ≤ K := by positivity
  have hup : ∀ i, ballVolume (notesVolume n (Rescale σ⁻¹ (M i))) (toRescale σ⁻¹ (p i)) (1 / 2) ≤
      K * (notesVolume n (M i) (eball (p i) (ENNReal.ofReal 1))).toReal := fun i ↦ by
    have h1 : ballVolume (notesVolume n (Rescale σ⁻¹ (M i))) (toRescale σ⁻¹ (p i)) (1 / 2) =
        K * ballVolume (notesVolume n (M i)) (p i) (σ * (1 / 2)) := by
      rw [notesVolume_rescale, rescale_ballVolume hσ]
    have h2 := ballVolume_notesVolume_le hn (hRic i) (x := p i) (p := p i) (s := σ * (1 / 2))
      (D := 1) (by simp) (by positivity) (by simp; linarith) le_rfl
    have hV1 := volModel_pos hn (by norm_num : (-1 : ℝ) ≤ 0) one_pos
    rw [div_self hV1.ne', one_mul] at h2
    rw [h1]
    exact mul_le_mul_of_nonneg_left h2 hK0
  have hlim0 : Tendsto (fun i ↦ K * (notesVolume n (M i) (eball (p i)
      (ENNReal.ofReal 1))).toReal) atTop (𝓝 0) := by
    simpa using hv.const_mul K
  have hsmall : ∀ᶠ i in atTop, K * (notesVolume n (M i) (eball (p i)
      (ENNReal.ofReal 1))).toReal < ε := hlim0.eventually (gt_mem_nhds hε0)
  obtain ⟨i, hi1, hi2⟩ := (hlow.and hsmall).exists
  exact absurd (hi1.trans_le (hup i)) (not_lt.2 hi2.le)

end RicciGeometry
