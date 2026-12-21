module

public import IntermediateCurvature.Splitting.QSSelect
public import IntermediateCurvature.Splitting.QSNetGH
public import IntermediateCurvature.Splitting.QSGrid

/-!
# The QS net from good samples (verification step)

With the cut-off data `QSSetup`, a net `s`
of `B̄_{Rn t}(q)`, a direction set `D ∋ u(i)` (`i ∈ s`) and good samples `z i ∈ B_{rt/2}(i)`
(`exists_good_samples`), `isQSNet_of_samples` verifies every field of `IsQSNet` for
`X = MetricOf M`, `u = qsVec u`, `T_w = Φ_w(|w|)`, `z̃ i = z i`, `a i = Φ_{u(i)}(-|u(i)|) (z i)`,
`v i = u(i)`, with `r = qsCell`, `L = k K`, `e = (L + 1) r t`, `e₂ = (rt)²`, `W = qsW`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

attribute [local irreducible] qsFlow

open QSSetup (qsBack)

theorem norm_mul_qsCoef {k : ℕ} (w : 𝔼 k) (b : Fin k) : ‖w‖ * qsCoef w b = w b := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [qsCoef]
  · rw [qsCoef, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hw)]

theorem sum_abs_le_of_mul_le {k : ℕ} {x : Fin k → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ b, (k : ℝ) * |x b| ≤ c) : ∑ b, |x b| ≤ c := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using hc
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  calc ∑ b, |x b| ≤ ∑ _b : Fin k, c / k :=
        Finset.sum_le_sum fun b _ ↦ by rw [le_div_iff₀ hk', mul_comm]; exact h b
    _ = c := by simp [Finset.card_univ]; field_simp

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M] {μ : Measure M} {k : ℕ}

namespace QSSetup

variable {q : M} {u ũ : Fin k → M → ℝ} {K ρ₁ : ℝ}

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M] in
theorem qsVec_eq (h : QSSetup (n := m + 1) q u ũ K ρ₁) {x : M}
    (hx : x ∈ eball q (ENNReal.ofReal ρ₁)) : qsVec ũ x = qsVec u x := by
  ext a
  exact (h.eq a x hx).eq_of_nhds

omit [MeasurableSpace M] [BorelSpace M] [CompleteSpace M] in
/-- `u : M → ℝᵏ` is `k K`-Lipschitz on `B_ρ(q)` when `2ρ ≤ ρ₁`. -/
theorem norm_qsVec_sub_le (h : QSSetup (n := m + 1) q u ũ K ρ₁) (hK : 0 ≤ K) {ρ : ℝ}
    (hρ : 2 * ρ ≤ ρ₁) {x y : M} (hx : x ∈ eball q (ENNReal.ofReal ρ))
    (hy : y ∈ eball q (ENNReal.ofReal ρ)) :
    ‖qsVec u x - qsVec u y‖ ≤ k * K * (edist x y).toReal := by
  have hsub : eball q (ENNReal.ofReal (2 * ρ)) ⊆ eball q (ENNReal.ofReal ρ₁) :=
    eball_subset_eball (ENNReal.ofReal_le_ofReal hρ)
  have hab : ∀ a, |u a x - u a y| ≤ K * (edist x y).toReal := by
    intro a
    have hL := lipschitzOnWith_of_norm_rgrad_le_on_eball (E := 𝔼 (m + 1)) (f := u a) (x := q)
      (ρ := ρ) (K := K.toNNReal) (fun z hz ↦ ((h.contMDiffAt_u a (hsub hz)).of_le
        (by simp)).contMDiffWithinAt) (fun z hz ↦ by rw [Real.coe_toNNReal _ hK]; exact h.grad a z (hsub hz))
    have h1 := hL hx hy
    rw [edist_dist, Real.dist_eq] at h1
    have hfin : edist x y ≠ ⊤ := edist_ne_top_of_connectedSpace x y
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) h1
    rwa [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul, ENNReal.coe_toReal,
      Real.coe_toNNReal _ hK] at h2
  calc ‖qsVec u x - qsVec u y‖ ≤ ∑ a, |(qsVec u x - qsVec u y) a| := norm_le_sum_abs _
    _ ≤ ∑ _a : Fin k, K * (edist x y).toReal := Finset.sum_le_sum fun a _ ↦ by
        simpa [qsVec] using hab a
    _ = k * K * (edist x y).toReal := by simp; ring

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] in
/-- A cosine-law instance at points of the region, in the form of `IsQSNet`. -/
theorem abs_cosLaw_of_le (h : QSSetup (n := m + 1) q u ũ K ρ₁) {w : 𝔼 k} {x y : M}
    (hx : x ∈ eball q (ENNReal.ofReal ρ₁)) (hy : y ∈ eball q (ENNReal.ofReal ρ₁)) {c : ℝ}
    (hc : 0 ≤ c) (hle : cosLawErr (qsPot ũ w) (qsFlow (m + 1) ũ w) ‖w‖ x y ≤ ENNReal.ofReal c) :
    |dist (toMetricOf x) (toMetricOf (qsFlow (m + 1) ũ w ‖w‖ y)) ^ 2 -
        dist (toMetricOf x) (toMetricOf y) ^ 2 - 2 * ⟪w, qsVec u y - qsVec u x⟫ - ‖w‖ ^ 2| ≤ c := by
  have e : 2 * ‖w‖ * (qsPot ũ w y - qsPot ũ w x) = 2 * ⟪w, qsVec u y - qsVec u x⟫ := by
    rw [mul_assoc, mul_qsPot_sub, h.qsVec_eq hx, h.qsVec_eq hy]
  rw [cosLawErr, ENNReal.ofReal_le_ofReal_iff hc, e] at hle
  exact hle

end QSSetup

variable {K R Rg ε t : ℝ}

omit [MeasurableSpace M] [BorelSpace M] [CompleteSpace M] in
/-- **Verification of `IsQSNet`** from good samples. -/
theorem isQSNet_of_samples (hK : 0 < K) (hR : 0 ≤ R) (hRg : 0 ≤ Rg) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (ht : 0 < t) {q : M} {u ũ : Fin k → M → ℝ}
    (hS : QSSetup (n := m + 1) q u ũ K (2 * (qsRp k K R Rg * t))) (hq : ∀ a, u a q = 0)
    (s : Finset M) (hsmem : ∀ z ∈ s, z ∈ closedEBall q (ENNReal.ofReal (qsRn k K R Rg * t)))
    (hcov : closedEBall q (ENNReal.ofReal (qsRn k K R Rg * t)) ⊆
      ⋃ w ∈ s, closedEBall w (ENNReal.ofReal (qsCell k K R Rg ε * t / 2)))
    (D : Finset (𝔼 k)) (hvD : ∀ i : s, qsVec u i ∈ D)
    (hDnet : ∀ w : 𝔼 k, ‖w‖ ≤ R * t → ∃ w' ∈ D, ‖w - w'‖ ≤ qsCell k K R Rg ε * t)
    (hDW : ∀ w ∈ D, ‖w‖ ≤ qsW k K R Rg * t) (z : s → M)
    (hz : ∀ i : s, z i ∈ eball (i : M) (ENNReal.ofReal (qsCell k K R Rg ε * t / 2)))
    (hcl1 : ∀ j i : s, j ≠ i → ∀ w ∈ D, cosLawErr (qsPot ũ w) (qsFlow (m + 1) ũ w) ‖w‖
      (qsBack m ũ 0 (z j)) (qsBack m ũ (qsVec u i) (z i)) ≤
        ENNReal.ofReal ((qsCell k K R Rg ε * t) ^ 2))
    (hcl2 : ∀ i j : s, i ≠ j → cosLawErr (qsPot ũ (qsVec u j)) (qsFlow (m + 1) ũ (qsVec u j))
      ‖qsVec u j‖ (qsBack m ũ (qsVec u i) (z i)) (qsBack m ũ (qsVec u j) (z j)) ≤
        ENNReal.ofReal ((qsCell k K R Rg ε * t) ^ 2))
    (hgram : ∀ i : s, ∀ w ∈ D, ∀ b, (k : ℝ) * |ũ b (qsFlow (m + 1) ũ w ‖w‖
      (qsBack m ũ (qsVec u i) (z i))) - ũ b (qsBack m ũ (qsVec u i) (z i)) - ‖w‖ * qsCoef w b| ≤
        qsCell k K R Rg ε * t / 2) :
    IsQSNet (fun x ↦ qsVec u (ofMetricOf x))
      (fun w x ↦ toMetricOf (qsFlow (m + 1) ũ w ‖w‖ (ofMetricOf x))) (toMetricOf q)
      (fun i : s ↦ toMetricOf (z i)) (fun i ↦ toMetricOf (qsBack m ũ (qsVec u i) (z i)))
      (fun i ↦ qsVec u i) (D : Set (𝔼 k)) (qsCell k K R Rg ε * t) (qsL k K)
      ((qsL k K + 1) * qsCell k K R Rg ε * t) ((qsCell k K R Rg ε * t) ^ 2) (qsW k K R Rg * t)
      ((qsRn k K R Rg + 1) * t) (qsRn k K R Rg * t) (R * t) ∧
    ∀ i : s, dist (toMetricOf (qsBack m ũ (qsVec u i) (z i))) (toMetricOf q) <
      qsRp k K R Rg * t := by
  classical
  set r := qsCell k K R Rg ε with hr_def
  set W := qsW k K R Rg with hW_def
  set Rn := qsRn k K R Rg with hRn_def
  set Rp := qsRp k K R Rg with hRp_def
  set L := qsL k K with hL_def
  have hr : 0 < r := qsCell_pos hK.le hR hRg hε
  have hr1 : (L + 1) * r ≤ 1 / 4000 := qsCell_le_one hK.le hR hRg hε hε1
  have hL : 0 ≤ L := qsL_nonneg hK.le
  have hW1 : 1 ≤ W := one_le_qsW hK.le hR hRg
  have hRpe : Rp = Rn + 2 + 2 * L * W := rfl
  have hLK : (k : ℝ) * K = L := rfl
  have hRn : 0 ≤ Rn := qsRn_nonneg hK.le hR hRg
  have hr' : r ≤ 1 / 4000 := by nlinarith
  have hLWt : 0 ≤ L * W * t := mul_nonneg (mul_nonneg hL (zero_le_one.trans hW1)) ht.le
  set ρs := (Rn + 1) * t with hρs
  -- positions
  have hzq : ∀ i, z i ∈ eball q (ENNReal.ofReal ρs) := by
    intro i
    have h1 := (mem_closedEBall_ofReal_iff_dist (by positivity)).1 (hsmem i i.2)
    have h2 := mem_eball_ofReal_iff_dist.1 (hz i)
    rw [mem_eball_ofReal_iff_dist]
    have : r * t / 2 < t := by nlinarith
    linarith [dist_triangle (toMetricOf (z i)) (toMetricOf (i : M)) (toMetricOf q)]
  have hkK : 0 ≤ (k : ℝ) * K := by positivity
  have hΦ : ∀ w, IsGradFlow (n := m + 1) (qsPot ũ w) (qsFlow (m + 1) ũ w) := fun w ↦
    isGradFlow_qsFlow hS.smooth hS.supp w
  have hRpt : 0 < Rp * t := mul_pos (by nlinarith) ht
  have hreg : ∀ w ∈ D, ∀ w₁ ∈ D, ρs + k * K * ‖w₁‖ + k * K * ‖w‖ ≤ Rp * t := by
    intro w hw w₁ hw₁
    have a1 := mul_le_mul_of_nonneg_left (hDW w₁ hw₁) hL
    have a2 := mul_le_mul_of_nonneg_left (hDW w hw) hL
    rw [hLK, hρs, hRpe]
    linarith only [a1, a2, ht.le]
  set v : s → 𝔼 k := fun i ↦ qsVec u i with hv_def
  set a : s → M := fun i ↦ qsBack m ũ (v i) (z i) with ha_def
  have ha : ∀ i, a i ∈ eball q (ENNReal.ofReal (ρs + k * K * ‖v i‖)) := by
    intro i
    have hρT : ρs + k * K * ‖v i‖ ≤ 2 * (Rp * t) := by
      have := hreg (v i) (hvD i) (v i) (hvD i); nlinarith [norm_nonneg (v i)]
    exact hS.mapsTo_flow hK.le (v i) (hΦ (v i)) hρT (by rw [abs_neg, abs_norm])
      ⟨z i, hzq i, rfl⟩
  have hsub : ∀ ρ, ρ ≤ 2 * (Rp * t) →
      eball q (ENNReal.ofReal ρ) ⊆ eball q (ENNReal.ofReal (2 * (Rp * t))) := fun ρ hρ ↦
    eball_subset_eball (ENNReal.ofReal_le_ofReal hρ)
  have ha' : ∀ i, a i ∈ eball q (ENNReal.ofReal (2 * (Rp * t))) := fun i ↦
    hsub _ (by have := hreg (v i) (hvD i) (v i) (hvD i); nlinarith [norm_nonneg (v i)]) (ha i)
  have hz' : ∀ i, z i ∈ eball q (ENNReal.ofReal (2 * (Rp * t))) := fun i ↦
    hsub _ (by rw [hρs, hRpe]; nlinarith [hLWt]) (hzq i)
  have hTa : ∀ i, ∀ w ∈ D, qsFlow (m + 1) ũ w ‖w‖ (a i) ∈
      eball q (ENNReal.ofReal (2 * (Rp * t))) := by
    intro i w hw
    have h1 := hreg w hw (v i) (hvD i)
    exact hsub _ (by linarith) (hS.mapsTo_flow hK.le w (hΦ w) (ρ := ρs + k * K * ‖v i‖)
      (T := ‖w‖) (by linarith) (by rw [abs_norm]) ⟨a i, ha i, rfl⟩)
  have hback : ∀ i, qsFlow (m + 1) ũ (v i) ‖v i‖ (a i) = z i := fun i ↦
    (hΦ (v i)).apply_neg _ _
  -- the Lipschitz bound
  have hball : ∀ x : M, dist (toMetricOf x) (toMetricOf q) ≤ (Rn + 1) * t →
      x ∈ eball q (ENNReal.ofReal ((Rn + 2) * t)) := by
    intro x hx; rw [mem_eball_ofReal_iff_dist]; linarith
  have hlip : ∀ x y : M, x ∈ eball q (ENNReal.ofReal ((Rn + 2) * t)) →
      y ∈ eball q (ENNReal.ofReal ((Rn + 2) * t)) →
      ‖qsVec u x - qsVec u y‖ ≤ L * dist (toMetricOf x) (toMetricOf y) := fun x y hx hy ↦
    hS.norm_qsVec_sub_le hK.le (by rw [hRpe]; nlinarith [hLWt]) hx hy
  have hzi : ∀ i : s, dist (toMetricOf (z i)) (toMetricOf (i : M)) ≤ r * t / 2 := fun i ↦
    (mem_eball_ofReal_iff_dist.1 (hz i)).le
  have hiq : ∀ i : s, dist (toMetricOf (i : M)) (toMetricOf q) ≤ Rn * t := fun i ↦
    (mem_closedEBall_ofReal_iff_dist (by positivity)).1 (hsmem i i.2)
  have hzv : ∀ i, ‖qsVec u (z i) - v i‖ ≤ L * (r * t / 2) := by
    intro i
    have hd1 := hzi i
    have hd2 := hiq i
    have hd3 := dist_triangle (toMetricOf (z i)) (toMetricOf (i : M)) (toMetricOf q)
    have hrt : r * t / 2 ≤ t := by nlinarith
    have h1 := hball (z i) (by linarith)
    have h2 := hball (i : M) (by have := hiq i; nlinarith)
    exact (hlip _ _ h1 h2).trans (mul_le_mul_of_nonneg_left (hzi i) hL)
  -- the flow-Gram bounds in vector form
  have hgram' : ∀ i, ∀ w ∈ D, ‖qsVec u (qsFlow (m + 1) ũ w ‖w‖ (a i)) - qsVec u (a i) - w‖ ≤
      r * t / 2 := by
    intro i w hw
    rw [← hS.qsVec_eq (hTa i w hw), ← hS.qsVec_eq (ha' i)]
    refine (norm_le_sum_abs _).trans (sum_abs_le_of_mul_le (by positivity) fun b ↦ ?_)
    have h := hgram i w hw b
    rw [norm_mul_qsCoef] at h
    simp only [PiLp.sub_apply, qsVec]
    exact h
  have hua : ∀ i, ‖qsVec u (a i)‖ ≤ (L + 1) * r * t / 2 := by
    intro i
    have h1 := hgram' i (v i) (hvD i)
    rw [hback] at h1
    have h2 := hzv i
    calc ‖qsVec u (a i)‖ = ‖(qsVec u (z i) - v i) - (qsVec u (z i) - qsVec u (a i) - v i)‖ := by
          congr 1; abel
      _ ≤ ‖qsVec u (z i) - v i‖ + ‖qsVec u (z i) - qsVec u (a i) - v i‖ := norm_sub_le _ _
      _ ≤ (L + 1) * r * t / 2 := by nlinarith
  have hc : 0 ≤ (r * t) ^ 2 := sq_nonneg _
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hDnet, ?_, ?_, ?_, ?_, ?_⟩, fun i ↦ ?_⟩
  · intro x hx
    rw [mem_closedBall] at hx
    have hx' : ofMetricOf x ∈ closedEBall q (ENNReal.ofReal (Rn * t)) :=
      (mem_closedEBall_ofReal_iff_dist (by positivity)).2 hx
    obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 (hcov hx')
    refine ⟨⟨w, hw⟩, ?_⟩
    have h1 := (mem_closedEBall_ofReal_iff_dist (by positivity)).1 hxw
    have h2 := hzi ⟨w, hw⟩
    have := dist_triangle x (toMetricOf w) (toMetricOf (z ⟨w, hw⟩))
    rw [dist_comm (toMetricOf w)] at this
    show dist x (toMetricOf (z ⟨w, hw⟩)) ≤ r * t
    have e : dist x (toMetricOf w) = dist (toMetricOf (ofMetricOf x)) (toMetricOf w) := rfl
    linarith
  · nlinarith
  · intro x hx y hy
    rw [mem_closedBall] at hx hy
    exact hlip _ _ (hball _ hx) (hball _ hy)
  · intro j
    rw [mem_closedBall]
    exact (mem_eball_ofReal_iff_dist.1 (hzq j)).le
  · ext a; exact hq a
  · intro j
    have h0 : 0 ≤ r * t := by positivity
    exact (hzv j).trans (by nlinarith [mul_nonneg hL h0])
  · intro i
    have h0 : 0 ≤ (L + 1) * r * t := by positivity
    exact (hua i).trans (by linarith)
  · intro i
    show toMetricOf (qsFlow (m + 1) ũ (v i) ‖v i‖ (a i)) = toMetricOf (z i)
    rw [hback]
  · intro i; exact Finset.mem_coe.2 (hvD i)
  · intro w hw; exact hDW w (Finset.mem_coe.1 hw)
  · intro i w hw
    have hw' := Finset.mem_coe.1 hw
    have h1 := hreg w hw' (v i) (hvD i)
    have h2 := hS.edist_flow_le hK.le w (hΦ w) (ρ := ρs + k * K * ‖v i‖) (norm_nonneg w)
      (by linarith) (ha i)
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h2
  · intro i w hw
    have hw' := Finset.mem_coe.1 hw
    have h1 := hgram' i w hw'
    have h2 := hua i
    calc ‖qsVec u (qsFlow (m + 1) ũ w ‖w‖ (a i)) - w‖ =
          ‖(qsVec u (qsFlow (m + 1) ũ w ‖w‖ (a i)) - qsVec u (a i) - w) + qsVec u (a i)‖ := by
          congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ (L + 1) * r * t := by nlinarith
  · intro j i hji w hw
    have h1 := hcl1 j i hji w (Finset.mem_coe.1 hw)
    have h0 : qsBack m ũ (0 : 𝔼 k) (z j) = z j := by
      simp only [qsBack, norm_zero, neg_zero]; exact (hΦ 0).zero _
    rw [h0] at h1
    exact hS.abs_cosLaw_of_le (hz' j) (ha' i) hc h1
  · intro i j hij
    have h1 := hS.abs_cosLaw_of_le (ha' i) (ha' j) hc (hcl2 i j hij)
    rw [hback] at h1
    exact h1

  · have h1 := mem_eball_ofReal_iff_dist.1 (ha i)
    have h2 := hreg (v i) (hvD i) (v i) (hvD i)
    have h3 : 0 ≤ k * K * ‖v i‖ := by positivity
    linarith

end IntermediateCurvature
