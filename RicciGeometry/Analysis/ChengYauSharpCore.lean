module

public import RicciGeometry.Analysis.ChengYauSharp

/-!
# Theorem 10.4 (Cheng–Yau, `Ric ≥ 0`), reading (A): the core with barrier hypotheses

No `[CompleteSpace M]`, no `[ConnectedSpace M]`: compactness of `B̄_a(p)` comes from
`hcpt : IsCompact (closedEBall p (ofReal (2R)))`, finiteness of `edist p ·` from membership in
balls, and the barrier families are hypotheses.

* `CalabiBarrierOn n M p ρ lam`: Calabi's barriers for `d(p, ·)` at every `x ∈ B_ρ(p) \ {p}`
  (the conclusion of `laplacianComparisonBarrier_on`).  Internal.
* `CentreSqBarrier n M p`: the conclusion of `exists_center_sq_barrier`.  Internal.
* `exists_sq_barrier_of_barrier`, `sharp_estimate_of_barrier`,
  `chengYau_sharp_closedEBall_of_barrier`, `chengYau_sharp_of_barrier`.

These barrier predicates are theorem-shaped hypotheses and are used only internally.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- Calabi barriers for `d(p, ·)` at every `x ∈ B_ρ(p) \ {p}` (the conclusion of
`laplacianComparisonBarrier_on`).  Internal. -/
def CalabiBarrierOn (n : ℕ) (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M]
    [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    (p : M) (ρ lam : ℝ) : Prop :=
  ∀ x, x ≠ p → edist p x < ENNReal.ofReal ρ → ∀ η > 0, ∃ β : M → ℝ, CMDiffAt 2 β x ∧
    (∀ᶠ y in 𝓝 x, (edist p y).toReal ≤ β y) ∧ β x = (edist p x).toReal ∧
    ‖rgrad (E := 𝔼 n) β x‖ ≤ 1 ∧
    rlap (𝔼 n) β x ≤ ((n : ℝ) - 1) / (edist p x).toReal + √(((n : ℝ) - 1) * lam) + η

/-- The conclusion of `exists_center_sq_barrier` (and of `exists_center_sq_barrier_local`).
Internal. -/
def CentreSqBarrier (n : ℕ) (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M]
    [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    (p : M) : Prop :=
  ∃ b : M → ℝ, CMDiffAt 2 b p ∧ (∀ᶠ y in 𝓝 p, (edist p y).toReal ^ 2 ≤ b y) ∧ b p = 0 ∧
    rgrad (E := 𝔼 n) b p = 0 ∧ rlap (𝔼 n) b p = 2 * n

/-! ### The barrier for `r²` at an arbitrary point -/

/-- `exists_sq_barrier` from the barrier families (`lam = 0`). -/
theorem exists_sq_barrier_of_barrier {p : M} {ρ : ℝ} (hcen : CentreSqBarrier n M p)
    (hbar : CalabiBarrierOn n M p ρ 0) {x : M} (hx : edist p x < ENNReal.ofReal ρ) {η : ℝ}
    (hη : 0 < η) :
    ∃ β₂ : M → ℝ, CMDiffAt 2 β₂ x ∧ (∀ᶠ y in 𝓝 x, (edist p y).toReal ^ 2 ≤ β₂ y) ∧
      β₂ x = (edist p x).toReal ^ 2 ∧
      ‖rgrad (E := 𝔼 n) β₂ x‖ ≤ 2 * (edist p x).toReal ∧
      rlap (𝔼 n) β₂ x ≤ 2 * n + 2 * (edist p x).toReal * η := by
  by_cases hxp : x = p
  · subst hxp
    obtain ⟨b, hb, hlow, hb0, hg, hl⟩ := hcen
    refine ⟨b, hb, hlow, ?_, ?_, ?_⟩
    · simp [hb0]
    · simp [hg]
    · simp [hl]
  obtain ⟨β, hβ, hβge, hβx, hβg, hβΔ⟩ := hbar x hxp hx η hη
  set D := (edist p x).toReal with hD
  have hD0 : 0 < D := by
    rw [hD]
    refine ENNReal.toReal_pos (fun h ↦ hxp (edist_eq_zero.mp h).symm) ?_
    exact ne_top_of_lt hx
  refine ⟨fun y ↦ β y * β y, hβ.mul hβ, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hβge] with y hy
    have h0 : 0 ≤ (edist p y).toReal := ENNReal.toReal_nonneg
    rw [sq]
    exact mul_self_le_mul_self h0 hy
  · show β x * β x = D ^ 2
    rw [hβx, sq]
  · rw [rgrad_mul (hβ.mdifferentiableAt two_ne_zero) (hβ.mdifferentiableAt two_ne_zero), hβx]
    calc ‖D • rgrad (E := 𝔼 n) β x + D • rgrad (E := 𝔼 n) β x‖
        ≤ ‖D • rgrad (E := 𝔼 n) β x‖ + ‖D • rgrad (E := 𝔼 n) β x‖ := norm_add_le _ _
      _ = 2 * (D * ‖rgrad (E := 𝔼 n) β x‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hD0]; ring
      _ ≤ 2 * (D * 1) := by gcongr
      _ = 2 * D := by ring
  · rw [rlap_mul hβ hβ, hβx, real_inner_self_eq_norm_sq]
    have hs : √(((n : ℝ) - 1) * 0) = 0 := by simp
    rw [hs, add_zero] at hβΔ
    have h1 : D * rlap (𝔼 n) β x ≤ D * (((n : ℝ) - 1) / D + η) :=
      mul_le_mul_of_nonneg_left hβΔ hD0.le
    have h2 : D * (((n : ℝ) - 1) / D + η) = ((n : ℝ) - 1) + D * η := by
      field_simp
    have h3 : ‖rgrad (E := 𝔼 n) β x‖ ^ 2 ≤ 1 := by
      have := norm_nonneg (rgrad (E := 𝔼 n) β x)
      nlinarith
    linarith


/-! ### The estimate on `B_a(p)` and the theorem -/

/-- **Step 2 of the proof, reading (A)**: for `0 < a < 2R` and `z ∈ B̄_a(p)`:
`(a² − d(p, z)²) |∇ log u|(z) ≤ 6na`. -/
theorem sharp_estimate_of_barrier (hn : 1 ≤ n) {p : M} {R : ℝ}
    (hcpt : IsCompact (closedEBall p (ENNReal.ofReal (2 * R))))
    (hcen : CentreSqBarrier n M p) (hbar : CalabiBarrierOn n M p (2 * R) 0)
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) 0) {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball p (ENNReal.ofReal (2 * R))))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = 0)
    {a : ℝ} (ha : 0 < a) (ha2 : a < 2 * R) {z : M}
    (hz : z ∈ closedEBall p (ENNReal.ofReal a)) :
    (a ^ 2 - (edist p z).toReal ^ 2) * ‖rgrad (E := 𝔼 n) (fun w ↦ Real.log (u w)) z‖ ≤
      6 * n * a := by
  set U := eball p (ENNReal.ofReal (2 * R)) with hUdef
  have hU : IsOpen U := Metric.isOpen_eball
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have huc : ∀ w ∈ U, CMDiffAt ∞ u w := fun w hw ↦ (hu w hw).contMDiffAt (hU.mem_nhds hw)
  set D : M → ℝ := fun w ↦ (edist p w).toReal with hD
  have hDc : ∀ w ∈ U, ContinuousAt D w := fun w hw ↦
    (ENNReal.continuousAt_toReal (ne_top_of_lt (mem_eball'.mp hw))).comp
      (continuous_const.edist continuous_id).continuousAt
  have hD0 : ∀ w, 0 ≤ D w := fun w ↦ ENNReal.toReal_nonneg
  set Q := cyQ n u with hQdef
  have hQc : ∀ w ∈ U, ContinuousAt Q w := fun w hw ↦ by
    have hf : CMDiffAt 3 (fun y ↦ Real.log (u y)) w :=
      (Real.contDiffAt_log.mpr (hpos w hw).ne').comp_contMDiffAt ((huc w hw).of_le (by simp))
    have hg := contMDiffAt_rgrad (E := 𝔼 n) (k := 2) (by norm_num) hf
    exact (contMDiffAt_inner_two hg hg).continuousAt
  have hQg : ∀ w, Q w = ‖rgrad (E := 𝔼 n) (fun y ↦ Real.log (u y)) w‖ ^ 2 := fun w ↦ by
    rw [← real_inner_self_eq_norm_sq]; rfl
  set G : M → ℝ := fun w ↦ (a ^ 2 - D w ^ 2) * (a ^ 2 - D w ^ 2) * Q w with hGdef
  set K := closedEBall p (ENNReal.ofReal a) with hKdef
  have hK : IsCompact K :=
    hcpt.of_isClosed_subset Metric.isClosed_closedEBall
      (closedEBall_subset_closedEBall (ENNReal.ofReal_le_ofReal ha2.le))
  have hKD : ∀ w ∈ K, D w ≤ a := fun w hw ↦ by
    rw [hKdef, mem_closedEBall'] at hw
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hw
    rwa [ENNReal.toReal_ofReal ha.le] at this
  have hKU : K ⊆ U := fun w hw ↦ by
    rw [hKdef, mem_closedEBall'] at hw
    exact mem_eball'.mpr (lt_of_le_of_lt hw ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 ha2))
  have hGc : ContinuousOn G K := fun w hw ↦ by
    have h1 : ContinuousAt (fun w ↦ (a ^ 2 - D w ^ 2) * (a ^ 2 - D w ^ 2)) w :=
      ((continuousAt_const.sub ((hDc w (hKU hw)).pow 2))).mul
        (continuousAt_const.sub ((hDc w (hKU hw)).pow 2))
    exact (h1.mul (hQc w (hKU hw))).continuousWithinAt
  obtain ⟨q, hqK, hmaxOn⟩ := hK.exists_isMaxOn ⟨p, mem_closedEBall_self⟩ hGc
  have hGq : G q ≤ (6 * n * a) ^ 2 := by
    by_cases hhq : a ^ 2 - D q ^ 2 = 0
    · have : G q = 0 := by simp [hGdef, hhq]
      rw [this]; positivity
    have hDq : D q < a := by
      rcases (hKD q hqK).lt_or_eq with h | h
      · exact h
      · exact absurd (by rw [h]; ring) hhq
    have hh : 0 < a ^ 2 - D q ^ 2 := by
      have := hD0 q
      nlinarith
    have hqU : q ∈ U := hKU hqK
    have hq2R : edist p q < ENNReal.ofReal (2 * R) := mem_eball'.mp hqU
    have hqfin : edist p q ≠ ⊤ := ne_top_of_lt hq2R
    set X := (a ^ 2 - D q ^ 2) * ‖rgrad (E := 𝔼 n) (fun y ↦ Real.log (u y)) q‖ with hXdef
    have hXineq : ∀ η > 0, X ^ 2 / n ≤
        (a ^ 2 - D q ^ 2) * (2 * n) + 12 * D q ^ 2 + 4 * D q * X +
          (a ^ 2 - D q ^ 2) * (2 * D q) * η := by
      intro η hη
      obtain ⟨β₂, hβ, hβge, hβx, hβg, hβΔ⟩ := exists_sq_barrier_of_barrier hcen hbar hq2R hη
      have hβx' : β₂ q = D q ^ 2 := hβx
      have hpos' : ∀ᶠ y in 𝓝 q, 0 < a ^ 2 - β₂ y := by
        have hc : ContinuousAt (fun y ↦ a ^ 2 - β₂ y) q :=
          continuousAt_const.sub hβ.continuousAt
        have : 0 < a ^ 2 - β₂ q := by rw [hβx']; exact hh
        exact hc.eventually (lt_mem_nhds this)
      have hnearK : ∀ᶠ y in 𝓝 q, y ∈ K := by
        have hqa : q ∈ eball p (ENNReal.ofReal a) := by
          rw [mem_eball', ← ENNReal.ofReal_toReal hqfin]
          exact (ENNReal.ofReal_lt_ofReal_iff ha).mpr hDq
        filter_upwards [Metric.isOpen_eball.mem_nhds hqa] with y hy
        exact eball_subset_closedEBall hy
      have hmax : IsLocalMax (fun y ↦ (a ^ 2 - β₂ y) * (a ^ 2 - β₂ y) * cyQ n u y) q := by
        filter_upwards [hβge, hpos', hnearK] with y hy1 hy2 hy3
        have k1 : (a ^ 2 - β₂ y) * (a ^ 2 - β₂ y) ≤ (a ^ 2 - D y ^ 2) * (a ^ 2 - D y ^ 2) :=
          mul_self_le_mul_self hy2.le (by linarith)
        have k2 := mul_le_mul_of_nonneg_right k1 (cyQ_nonneg (n := n) u y)
        have k3 : G y ≤ G q := hmaxOn hy3
        show _ ≤ (a ^ 2 - β₂ q) * (a ^ 2 - β₂ q) * cyQ n u q
        rw [hβx']
        exact k2.trans k3
      have key := sharp_maxPoint hn hU (hRic.mono subset_rfl) hu hpos hΔ hqU hβ (hD0 q)
        (by positivity : (0 : ℝ) ≤ 2 * D q * η) (by rw [hβx']; exact hh) hβg hβΔ hmax
      rw [hβx'] at key
      have e : (a ^ 2 - D q ^ 2) * (2 * n + 2 * D q * η) =
          (a ^ 2 - D q ^ 2) * (2 * n) + (a ^ 2 - D q ^ 2) * (2 * D q) * η := by ring
      linarith
    have hX2 : X ^ 2 / n ≤ (a ^ 2 - D q ^ 2) * (2 * n) + 12 * D q ^ 2 + 4 * D q * X :=
      le_of_forall_pos_le_add_mul (by have := hD0 q; positivity) hXineq
    have hXle : X ≤ 6 * n * a := by
      refine sharp_scalar hn1 ha (hD0 q) (hKD q hqK) (by positivity) ?_
      linarith
    have : G q = X ^ 2 := by rw [hGdef, hXdef, mul_pow, ← hQg]; ring
    rw [this]
    exact pow_le_pow_left₀ (by positivity) hXle 2
  have hGz : G z ≤ (6 * n * a) ^ 2 := (hmaxOn hz).trans hGq
  have hz0 : 0 ≤ a ^ 2 - D z ^ 2 := by
    have := hD0 z
    have := hKD z hz
    nlinarith
  have e : G z = ((a ^ 2 - D z ^ 2) * ‖rgrad (E := 𝔼 n) (fun y ↦ Real.log (u y)) z‖) ^ 2 := by
    rw [hGdef, mul_pow, ← hQg]; ring
  rw [e] at hGz
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hGz

/-- **Theorem 10.4 on the closed ball `B̄_R(p)`, reading (A) core.** -/
theorem chengYau_sharp_closedEBall_of_barrier (hn : 1 ≤ n) {p : M} {R : ℝ} (hR : 0 < R)
    (hcpt : IsCompact (closedEBall p (ENNReal.ofReal (2 * R))))
    (hcen : CentreSqBarrier n M p) (hbar : CalabiBarrierOn n M p (2 * R) 0)
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) 0) {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball p (ENNReal.ofReal (2 * R))))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = 0)
    {y : M} (hy : y ∈ closedEBall p (ENNReal.ofReal R)) :
    ‖rgrad (E := 𝔼 n) (fun w ↦ Real.log (u w)) y‖ ≤ 4 * n / R := by
  set X := ‖rgrad (E := 𝔼 n) (fun w ↦ Real.log (u w)) y‖ with hX
  set d := (edist p y).toReal with hd
  have hdR : d ≤ R := by
    rw [mem_closedEBall'] at hy
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hy
    rwa [ENNReal.toReal_ofReal hR.le] at this
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hX0 : 0 ≤ X := norm_nonneg _
  have hbound : ∀ a ∈ Ioo R (2 * R), (a ^ 2 - R ^ 2) * X ≤ 12 * n * R := by
    intro a ha
    have hya : y ∈ closedEBall p (ENNReal.ofReal a) :=
      closedEBall_subset_closedEBall (ENNReal.ofReal_le_ofReal ha.1.le) hy
    have h1 := sharp_estimate_of_barrier hn hcpt hcen hbar hRic hu hpos hΔ
      (by linarith [ha.1]) ha.2 hya
    have h2 : (a ^ 2 - R ^ 2) * X ≤ (a ^ 2 - d ^ 2) * X := by
      have : d ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hd0 hdR 2
      exact mul_le_mul_of_nonneg_right (by linarith) hX0
    have h3 : 6 * n * a ≤ 12 * n * R := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith [ha.2]
    linarith
  have hlim : (4 * R ^ 2 - R ^ 2) * X ≤ 12 * n * R := by
    have hc : Continuous fun a : ℝ ↦ (a ^ 2 - R ^ 2) * X := by fun_prop
    have ht : Tendsto (fun a : ℝ ↦ (a ^ 2 - R ^ 2) * X) (𝓝[<] (2 * R))
        (𝓝 ((4 * R ^ 2 - R ^ 2) * X)) := by
      have := (hc.tendsto (2 * R)).mono_left (nhdsWithin_le_nhds (s := Iio (2 * R)))
      convert this using 2
      ring
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT (by linarith : R < 2 * R)] with a ha
    exact hbound a ha
  rw [le_div_iff₀ hR]
  nlinarith

/-- **Theorem 10.4 (Cheng–Yau, `Ric ≥ 0`), reading (A), core with barrier hypotheses.**
The conclusion is that of `chengYau_sharp_of_isCompact`. -/
theorem chengYau_sharp_of_barrier (hn : 1 ≤ n) {p : M} {R : ℝ} (hR : 0 < R)
    (hcpt : IsCompact (closedEBall p (ENNReal.ofReal (2 * R))))
    (hcen : CentreSqBarrier n M p) (hbar : CalabiBarrierOn n M p (2 * R) 0)
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) 0) {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball p (ENNReal.ofReal (2 * R))))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = 0) :
    ∀ y ∈ eball p (ENNReal.ofReal R),
      ‖rgrad (E := 𝔼 n) (fun z ↦ Real.log (u z)) y‖ ≤ 4 * n / R :=
  fun _ hy ↦ chengYau_sharp_closedEBall_of_barrier hn hR hcpt hcen hbar hRic hu hpos hΔ
    (eball_subset_closedEBall hy)

end RicciGeometry
