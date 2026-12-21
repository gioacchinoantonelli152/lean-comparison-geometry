module

public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Smooth limits: first-order step (auxiliary file)

Pure real analysis on a finite-dimensional real normed space `V`.

* `hmSL_landau`: the Landau interpolation `‖Da(z)‖ ≤ 2 s/δ + M δ` on a ball of radius `δ`;
* `hmSL_step`: if `f j` have uniformly bounded first and second derivatives on an open set `B` and
  converge pointwise to `g`, then `f j → g` and `fderiv (f j) → fderiv g` locally uniformly on `B`,
  and `g` is differentiable on `B`.
-/

@[expose] public section

noncomputable section

open Set Filter Metric Topology

namespace RicciGeometry

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Landau interpolation: on a ball `closedBall z δ ⊆ S` (`S` open) with `‖a‖ ≤ s` and
`‖D²a‖ ≤ M`, one has `‖Da z‖ ≤ 2 s / δ + M δ`. -/
theorem hmSL_landau {S : Set V} {a : V → F} (ha : ∀ x ∈ S, DifferentiableAt ℝ a x)
    (ha' : ∀ x ∈ S, DifferentiableAt ℝ (fderiv ℝ a) x) {M s δ : ℝ} (hδ : 0 < δ) {z : V}
    (hz : closedBall z δ ⊆ S) (hM : ∀ x ∈ S, ‖fderiv ℝ (fderiv ℝ a) x‖ ≤ M)
    (hs : ∀ x ∈ closedBall z δ, ‖a x‖ ≤ s) : ‖fderiv ℝ a z‖ ≤ 2 * s / δ + M * δ := by
  have hzm : z ∈ closedBall z δ := mem_closedBall_self hδ.le
  have hs0 : 0 ≤ s := (norm_nonneg _).trans (hs z hzm)
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ a) z)) (hM z (hz hzm))
  -- Lipschitz bound for `fderiv a` on the ball
  have hlip : ∀ x ∈ closedBall z δ, ‖fderiv ℝ a x - fderiv ℝ a z‖ ≤ M * ‖x - z‖ := fun x hx =>
    (convex_closedBall z δ).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => ha' y (hz hy)) (fun y hy => hM y (hz hy)) hzm hx
  -- `ψ x = a x - Da(z) x`
  set L := fderiv ℝ a z with hL
  have hψ : ∀ x ∈ closedBall z δ,
      HasFDerivAt (fun x => a x - L x) (fderiv ℝ a x - L) x := fun x hx =>
    ((ha x (hz hx)).hasFDerivAt).sub L.hasFDerivAt
  have key : ∀ w : V, ‖w‖ = δ → ‖L w‖ ≤ 2 * s + M * δ * δ := by
    intro w hw
    have hwm : z + w ∈ closedBall z δ := by simp [mem_closedBall, hw]
    have h1 := (convex_closedBall z δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun x => a x - L x) (f' := fun x => fderiv ℝ a x - L) (C := M * δ)
      (fun x hx => (hψ x hx).hasFDerivWithinAt)
      (fun x hx => (hlip x hx).trans (by
        have : ‖x - z‖ ≤ δ := by simpa [mem_closedBall, dist_eq_norm] using hx
        exact mul_le_mul_of_nonneg_left this hM0)) hzm hwm
    have h2 : ‖a (z + w) - a z‖ ≤ 2 * s :=
      (norm_sub_le _ _).trans (by linarith [hs _ hwm, hs z hzm])
    have h3 : ‖L w‖ ≤ ‖a (z + w) - a z‖ + ‖(a (z + w) - L (z + w)) - (a z - L z)‖ := by
      have : L w = (a (z + w) - a z) - ((a (z + w) - L (z + w)) - (a z - L z)) := by
        rw [map_add]; abel
      rw [this]; exact norm_sub_le _ _
    have h4 : ‖z + w - z‖ = δ := by simp [hw]
    rw [h4] at h1
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  by_cases hu : u = 0
  · simp [hu]
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hw : ‖(δ / ‖u‖) • u‖ = δ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  have := key _ hw
  rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)] at this
  have h5 : δ / ‖u‖ * ‖L u‖ ≤ 2 * s + M * δ * δ := this
  rw [div_mul_eq_mul_div, div_le_iff₀ hun] at h5
  have h6 : δ * ‖L u‖ ≤ (2 * s + M * δ * δ) * ‖u‖ := h5
  have : ‖L u‖ ≤ (2 * s + M * δ * δ) / δ * ‖u‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
  calc ‖L u‖ ≤ (2 * s + M * δ * δ) / δ * ‖u‖ := this
    _ = (2 * s / δ + M * δ) * ‖u‖ := by field_simp


/-- Equi-Lipschitz (locally) families are equicontinuous at every point of `B`. -/
theorem hmSL_equicontinuousAt {B : Set V} (hB : IsOpen B) {f : ℕ → V → F}
    (hd : ∀ j, ∀ x ∈ B, DifferentiableAt ℝ (f j) x) {C : ℝ}
    (hC : ∀ j, ∀ y ∈ B, ‖fderiv ℝ (f j) y‖ ≤ C) {x : V} (hx : x ∈ B) :
    EquicontinuousAt (fun j => f j) x := by
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.mp hB x hx
  have hC0 : 0 ≤ C := le_trans (norm_nonneg (fderiv ℝ (f 0) x)) (hC 0 x hx)
  have hρ : 0 < min r (ε / (C + 1)) := lt_min hr (by positivity)
  filter_upwards [Metric.ball_mem_nhds x hρ] with y hy j
  have hyr : y ∈ ball x r := ball_subset_ball (min_le_left _ _) hy
  have := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => hd j z (hrB hz)) (fun z hz => hC j z (hrB hz)) (mem_ball_self hr) hyr
  rw [dist_eq_norm, ← norm_neg, neg_sub]
  have hyd : ‖y - x‖ < ε / (C + 1) := by
    have := (mem_ball_iff_norm.mp hy); exact lt_of_lt_of_le this (min_le_right _ _)
  calc ‖f j y - f j x‖ ≤ C * ‖y - x‖ := this
    _ ≤ C * ‖y - x‖ + ‖y - x‖ := by linarith [norm_nonneg (y - x)]
    _ = (C + 1) * ‖y - x‖ := by ring
    _ < (C + 1) * (ε / (C + 1)) := by gcongr
    _ = ε := by field_simp

variable [FiniteDimensional ℝ V]

/-- Equi-Lipschitz plus pointwise convergence gives locally uniform convergence. -/
theorem hmSL_unif0 {B : Set V} (hB : IsOpen B) {f : ℕ → V → F} {g : V → F}
    (hd : ∀ j, ∀ x ∈ B, DifferentiableAt ℝ (f j) x) {C : ℝ}
    (hC : ∀ j, ∀ y ∈ B, ‖fderiv ℝ (f j) y‖ ≤ C)
    (hlim : ∀ y ∈ B, Tendsto (fun j => f j y) atTop (𝓝 (g y))) :
    TendstoLocallyUniformlyOn f g atTop B := by
  have : ProperSpace V := FiniteDimensional.proper_real V
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hB]
  intro K hKB hK
  have heq : EquicontinuousOn (fun j => f j) K := fun x hx =>
    (hmSL_equicontinuousAt hB hd hC (hKB hx)).equicontinuousWithinAt K
  have := (EquicontinuousOn.tendsto_uniformOnFun_iff_pi' (ι := ℕ) (α := F) (𝔖 := {K})
    (by simpa using hK) (by simpa using heq) atTop g).mpr (by
      rw [sUnion_singleton, tendsto_pi_nhds]
      intro x; exact hlim x (hKB x.2))
  rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn] at this
  exact this K (mem_singleton K)


/-- The first-order step: bounded first and second derivatives plus pointwise convergence give
locally uniform convergence of `f j` and of the derivatives, and differentiability of the limit. -/
theorem hmSL_step [CompleteSpace F] {B : Set V} (hB : IsOpen B) {f : ℕ → V → F} {g : V → F}
    (hd : ∀ j, ∀ x ∈ B, DifferentiableAt ℝ (f j) x)
    (hd2 : ∀ j, ∀ x ∈ B, DifferentiableAt ℝ (fderiv ℝ (f j)) x) {C1 C2 : ℝ}
    (h1 : ∀ j, ∀ y ∈ B, ‖fderiv ℝ (f j) y‖ ≤ C1)
    (h2 : ∀ j, ∀ y ∈ B, ‖fderiv ℝ (fderiv ℝ (f j)) y‖ ≤ C2)
    (hlim : ∀ y ∈ B, Tendsto (fun j => f j y) atTop (𝓝 (g y))) :
    TendstoLocallyUniformlyOn f g atTop B ∧ (∀ y ∈ B, DifferentiableAt ℝ g y) ∧
      TendstoLocallyUniformlyOn (fun j => fderiv ℝ (f j)) (fderiv ℝ g) atTop B := by
  have : ProperSpace V := FiniteDimensional.proper_real V
  have hU := hmSL_unif0 hB hd h1 hlim
  -- uniform Cauchy property of the derivatives on compact subsets
  have hcau : ∀ K : Set V, IsCompact K → K ⊆ B →
      UniformCauchySeqOn (fun j => fderiv ℝ (f j)) atTop K := by
    intro K hK hKB
    obtain ⟨δ0, hδ0, hth⟩ := hK.exists_cthickening_subset_open hB hKB
    have hKU := (tendstoLocallyUniformlyOn_iff_forall_isCompact hB).mp hU _ hth hK.cthickening
    rw [Metric.uniformCauchySeqOn_iff]
    intro η hη
    set M : ℝ := 2 * max C2 0 with hM
    have hM0 : 0 ≤ M := by positivity
    set δ : ℝ := min δ0 (η / (4 * (M + 1))) with hδ
    have hδpos : 0 < δ := lt_min hδ0 (by positivity)
    set s : ℝ := η * δ / 8 with hs
    have hspos : 0 < s := by positivity
    obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.mp hKU) (s / 2) (by positivity) |>.exists_forall_of_atTop
    refine ⟨N, fun j hj k hk z hz => ?_⟩
    have hball : closedBall z δ ⊆ cthickening δ0 K :=
      (closedBall_subset_closedBall (min_le_left _ _)).trans (by
        intro y hy
        exact (mem_cthickening_of_dist_le y z δ0 K hz (by simpa using hy)))
    have hzB : ∀ x ∈ B, DifferentiableAt ℝ (f j - f k) x := fun x hx =>
      (hd j x hx).sub (hd k x hx)
    have hev : ∀ x ∈ B, fderiv ℝ (f j - f k) =ᶠ[𝓝 x] fun y => fderiv ℝ (f j) y - fderiv ℝ (f k) y :=
      fun x hx => Filter.eventually_of_mem (hB.mem_nhds hx) fun y hy =>
        fderiv_sub (hd j y hy) (hd k y hy)
    have hz2 : ∀ x ∈ B, DifferentiableAt ℝ (fderiv ℝ (f j - f k)) x := fun x hx =>
      ((hd2 j x hx).sub (hd2 k x hx)).congr_of_eventuallyEq (hev x hx)
    have hbd : ∀ x ∈ B, ‖fderiv ℝ (fderiv ℝ (f j - f k)) x‖ ≤ M := by
      intro x hx
      rw [(hev x hx).fderiv_eq, fderiv_fun_sub (hd2 j x hx) (hd2 k x hx)]
      refine (norm_sub_le (fderiv ℝ (fderiv ℝ (f j)) x) (fderiv ℝ (fderiv ℝ (f k)) x)).trans ?_
      have a1 := h2 j x hx
      have a2 := h2 k x hx
      have : C2 ≤ max C2 0 := le_max_left _ _
      rw [hM]; linarith
    have hsm : ∀ x ∈ closedBall z δ, ‖(f j - f k) x‖ ≤ s := by
      intro x hx
      have e1 := hN j hj x (hball hx)
      have e2 := hN k hk x (hball hx)
      rw [dist_comm] at e1
      have : ‖f j x - f k x‖ ≤ dist (g x) (f j x) + dist (g x) (f k x) := by
        rw [dist_eq_norm, dist_eq_norm] at *
        calc ‖f j x - f k x‖ = ‖(g x - f k x) - (g x - f j x)‖ := by congr 1; abel
          _ ≤ _ := (norm_sub_le _ _).trans (le_of_eq (add_comm _ _))
      have e1' := hN j hj x (hball hx)
      simp only [Pi.sub_apply]
      linarith
    have hL := hmSL_landau (S := B) hzB hz2 hδpos (hball.trans hth |> fun h => h)
      hbd hsm
    have hz' : z ∈ B := hKB hz
    have hdist : dist (fderiv ℝ (f j) z) (fderiv ℝ (f k) z) = ‖fderiv ℝ (f j - f k) z‖ := by
      rw [dist_eq_norm, fderiv_sub (hd j z hz') (hd k z hz')]
    rw [hdist]
    have a1 : 2 * s / δ = η / 4 := by rw [hs]; field_simp; ring
    have a2 : M * δ ≤ η / 4 := by
      calc M * δ ≤ M * (η / (4 * (M + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM0
        _ = η / 4 * (M / (M + 1)) := by field_simp
        _ ≤ η / 4 * 1 := by
          gcongr
          exact (div_le_one (by positivity)).mpr (by linarith)
        _ = η / 4 := by ring
    linarith
  have hPtw : ∀ x, ∃ l, x ∈ B → Tendsto (fun j => fderiv ℝ (f j) x) atTop (𝓝 l) := by
    intro x
    by_cases hx : x ∈ B
    · obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete
        ((hcau {x} isCompact_singleton (by simpa using hx)).cauchySeq (mem_singleton x))
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose Ψ hΨ using hPtw
  have hT : TendstoLocallyUniformlyOn (fun j => fderiv ℝ (f j)) Ψ atTop B := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hB]
    intro K hKB hK
    exact (hcau K hK hKB).tendstoUniformlyOn_of_tendsto fun x hx => hΨ x (hKB hx)
  have hder : ∀ x ∈ B, HasFDerivAt g (Ψ x) x := fun x hx =>
    hasFDerivAt_of_tendstoLocallyUniformlyOn hB hT
      (fun n y hy => (hd n y hy).hasFDerivAt) hlim hx
  refine ⟨hU, fun y hy => (hder y hy).differentiableAt, ?_⟩
  intro u hu x hx
  obtain ⟨t, ht, h⟩ := hT u hu x hx
  refine ⟨t ∩ B, inter_mem ht self_mem_nhdsWithin, h.mono fun n hn y hy => ?_⟩
  rw [(hder y hy.2).fderiv]
  exact hn y hy.1

end RicciGeometry
