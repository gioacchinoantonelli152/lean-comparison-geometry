module

public import RicciGeometry.Heat.LiYauLocalPoint
public import RicciGeometry.Analysis.LocalBarrier

/-!
# The localized Li-Yau estimate

`li_yau_alpha`: for `Ric ≥ 0`, `α > 1`, `R > 0`, `0 < ε < T`, `B̄_R(p)`
compact, every `(t, x) ∈ (ε, T] × B̄_{R/2}(p)` satisfies
`(t - ε)(|∇f|² - α ∂ₜf)(t, x) ≤ n α² / 2 + C(n, α) (T - ε) / R²`, `f = log u`,
`C(n, α) = liYauAlgConst n α cyC1 (cyC4 n 0)` (Li-Yau's constant for `K = 0`).

Proof: maximum of `G(t, x) = cyCutR R (d(p, x)) · F(t, x)` over the compact
`B̄_{3R/4}(p) × [ε, T]` (by continuity), the Calabi barrier cutoff at the maximum point
(`exists_cy_barrier_cutoff_of_barrier`, `calabiBarrierOn_of_isCompact`), and `li_yau_at_max`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [hRB : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- Joint continuity of the Li-Yau function on `(0, ∞) × M`. -/
theorem continuousOn_liYauF {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry u) (Ioi 0 ×ˢ univ))
    (hpos : ∀ t x, 0 < t → 0 < u t x) (ε α : ℝ) :
    ContinuousOn (fun q : ℝ × M ↦ liYauF n u ε α q.1 q.2) (Ioi 0 ×ˢ univ) := by
  have hf := contMDiffOn_log_spaceTime hu hpos
  have h1 := continuousOn_norm_sq_rgrad hf
  have h2 := continuousOn_timeDeriv hf
  exact (continuousOn_fst.sub continuousOn_const).mul (h1.sub (continuousOn_const.mul h2))

/-- **Localized Li-Yau estimate** (`α > 1`).  For `Ric ≥ 0`, `B̄_R(p)` compact, `0 < ε < T`,
`(t, x) ∈ (ε, T] × B̄_{R/2}(p)`:
`(t - ε)(|∇ log u|² - α ∂ₜ log u)(t, x) ≤ n α² / 2 + C(n, α) (T - ε) / R²`. -/
theorem li_yau_alpha [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] (hn : 1 ≤ n) (hRic : RicciGE n M 0)
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry u) (Ioi 0 ×ˢ univ))
    (hpos : ∀ t x, 0 < t → 0 < u t x)
    (hheat : ∀ t x, 0 < t → HasDerivAt (fun s ↦ u s x) (rlap (𝔼 n) (u t) x) t)
    {α : ℝ} (hα : 1 < α) {p : M} {R : ℝ} (hR : 0 < R)
    (hcpt : IsCompact (closedEBall p (ENNReal.ofReal R)))
    {ε T : ℝ} (hε : 0 < ε) (hεT : ε < T) {t : ℝ} (ht : t ∈ Ioc ε T) {x : M}
    (hx : x ∈ closedEBall p (ENNReal.ofReal (R / 2))) :
    (t - ε) * (‖rgrad (E := 𝔼 n) (fun y ↦ Real.log (u t y)) x‖ ^ 2 -
        α * deriv (fun s ↦ Real.log (u s x)) t) ≤
      n * α ^ 2 / 2 + liYauAlgConst n α cyC1 (cyC4 n 0) * (T - ε) / R ^ 2 := by
  have hn0 : 0 < n := hn
  have hR2 : 0 < R ^ 2 := by positivity
  have hcC4 : 0 ≤ cyC4 n 0 := cyC4_nonneg n le_rfl
  have hcC : 0 ≤ liYauAlgConst n α cyC1 (cyC4 n 0) := liYauAlgConst_nonneg n hα cyC1_nonneg hcC4
  set B : ℝ := n * α ^ 2 / 2 + liYauAlgConst n α cyC1 (cyC4 n 0) * (T - ε) / R ^ 2 with hBdef
  have hB0 : 0 ≤ B := by
    have : 0 ≤ liYauAlgConst n α cyC1 (cyC4 n 0) * (T - ε) / R ^ 2 :=
      div_nonneg (mul_nonneg hcC (by linarith)) hR2.le
    rw [hBdef]; positivity
  set F : ℝ → M → ℝ := fun τ z ↦ liYauF n u ε α τ z with hFdef
  have hFc : ContinuousOn (fun q : ℝ × M ↦ F q.1 q.2) (Ioi 0 ×ˢ univ) :=
    continuousOn_liYauF hu hpos ε α
  set D : M → ℝ := fun z ↦ (edist p z).toReal with hD
  set φ : M → ℝ := fun z ↦ cyCutR R (D z) with hφdef
  set G : ℝ × M → ℝ := fun q ↦ φ q.2 * F q.1 q.2 with hGdef
  set K₁ := closedEBall p (ENNReal.ofReal (3 * R / 4)) with hK₁def
  have h34 : ENNReal.ofReal (3 * R / 4) < ENNReal.ofReal R :=
    (ENNReal.ofReal_lt_ofReal_iff hR).mpr (by linarith)
  have hK₁c : IsCompact K₁ :=
    hcpt.of_isClosed_subset isClosed_closedEBall
      (closedEBall_subset_closedEBall (ENNReal.ofReal_le_ofReal (by linarith)))
  have hK₁U : K₁ ⊆ eball p (ENNReal.ofReal R) := fun z hz ↦
    mem_eball'.mpr (lt_of_le_of_lt (mem_closedEBall'.mp hz) h34)
  have hK₁top : ∀ z ∈ K₁, edist p z ≠ ⊤ := fun z hz ↦
    ((mem_eball'.mp (hK₁U hz)).trans ENNReal.ofReal_lt_top).ne
  have hDc : ∀ z ∈ K₁, ContinuousAt D z := fun z hz ↦ continuousAt_edist_toReal (hK₁top z hz)
  set K : Set (ℝ × M) := K₁ ×ˢ Icc ε T |>.image Prod.swap with hKdef
  have hKc : IsCompact K := (hK₁c.prod isCompact_Icc).image continuous_swap
  have hKmem : ∀ q : ℝ × M, q ∈ K ↔ q.2 ∈ K₁ ∧ q.1 ∈ Icc ε T := by
    intro q
    simp only [hKdef, mem_image, mem_prod, Prod.exists, Prod.swap_prod_mk]
    constructor
    · rintro ⟨a, b, ⟨h1, h2⟩, h3⟩
      rw [← h3]; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨q.2, q.1, ⟨h1, h2⟩, rfl⟩
  have hKpos : K ⊆ Ioi 0 ×ˢ univ := fun q hq ↦ ⟨lt_of_lt_of_le hε ((hKmem q).1 hq).2.1, trivial⟩
  have hGc : ContinuousOn G K := by
    intro q hq
    have hq' := (hKmem q).1 hq
    have hφc : ContinuousAt (fun q : ℝ × M ↦ φ q.2) q :=
      ((contDiff_cyCutR R).continuous.continuousAt.comp ((hDc q.2 hq'.1).comp continuousAt_snd))
    exact (hφc.continuousWithinAt).mul ((hFc.mono hKpos) q hq)
  have hne : K.Nonempty := ⟨(ε, p), (hKmem _).2 ⟨mem_closedEBall_self, left_mem_Icc.2 hεT.le⟩⟩
  obtain ⟨q₀, hq₀K, hmax⟩ := hKc.exists_isMaxOn hne hGc
  have hGq₀ : G q₀ ≤ B := by
    by_cases hGpos : 0 < G q₀
    · obtain ⟨t₀, x₀⟩ := q₀
      obtain ⟨hx₀K, ht₀I⟩ := (hKmem _).1 hq₀K
      simp only at hx₀K ht₀I
      have hφ₀ : 0 < φ x₀ := by
        by_contra h
        have : φ x₀ = 0 := le_antisymm (not_lt.mp h) (cyCut_nonneg _)
        simp [hGdef, this] at hGpos
      have hF₀ : 0 < F t₀ x₀ := (pos_iff_pos_of_mul_pos hGpos).1 hφ₀
      have hεt₀ : ε < t₀ := by
        refine lt_of_le_of_ne ht₀I.1 ?_
        rintro rfl
        simp [hFdef, liYauF] at hF₀
      have ht₀pos : 0 < t₀ := hε.trans hεt₀
      have hD₀ : D x₀ < 3 * R / 4 := by
        have := cyCut_pos_lt hφ₀
        rw [div_lt_iff₀ hR] at this
        linarith
      have hloc : ∀ᶠ z in 𝓝 x₀, z ∈ K₁ := by
        filter_upwards [(hDc x₀ hx₀K).eventually (Iio_mem_nhds hD₀),
          eventually_edist_ne_top (hK₁top x₀ hx₀K)] with z hz hzt
        rw [hK₁def, mem_closedEBall', ← ENNReal.ofReal_toReal hzt]
        exact ENNReal.ofReal_le_ofReal (le_of_lt hz)
      have hx₀U : edist p x₀ < ENNReal.ofReal R := mem_eball'.mp (hK₁U hx₀K)
      have hRic' : RicciGEOn n M (eball p (ENNReal.ofReal R)) (-0) := by
        rw [neg_zero]; exact ricciGEOn_of_ricciGE hRic _
      obtain ⟨φ', hφ'2, hφ'x, hφ'le, hφ'g, hφ'Δ⟩ :=
        exists_cy_barrier_cutoff_of_barrier hn (lam := 0) le_rfl hR
          (calabiBarrierOn_of_isCompact hn le_rfl hcpt hRic') hx₀U
      have hφ'x' : φ' x₀ = φ x₀ := hφ'x
      have hFz : ContinuousAt (F t₀) x₀ := by
        have h1 := hFc.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds (show (t₀, x₀) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set M) from ⟨ht₀pos, trivial⟩))
        exact h1.comp (continuousAt_const.prodMk continuousAt_id)
      have hFev : ∀ᶠ z in 𝓝 x₀, 0 < F t₀ z := hFz.eventually (Ioi_mem_nhds hF₀)
      have hspace : IsLocalMax (fun z ↦ φ' z * liYauF n u ε α t₀ z) x₀ := by
        filter_upwards [hloc.and (hφ'le.and hFev)] with z hz
        have h1 : φ' z * F t₀ z ≤ φ z * F t₀ z :=
          mul_le_mul_of_nonneg_right hz.2.1 hz.2.2.le
        have h2 : G (t₀, z) ≤ G (t₀, x₀) :=
          hmax ((hKmem _).2 ⟨hz.1, ht₀I⟩)
        show φ' z * F t₀ z ≤ φ' x₀ * F t₀ x₀
        rw [hφ'x']
        exact h1.trans h2
      have htime : ∀ s ∈ Ioc ε t₀, φ' x₀ * liYauF n u ε α s x₀ ≤
          φ' x₀ * liYauF n u ε α t₀ x₀ := by
        intro s hs
        have h2 : G (s, x₀) ≤ G (t₀, x₀) :=
          hmax ((hKmem _).2 ⟨hx₀K, ⟨hs.1.le, hs.2.trans ht₀I.2⟩⟩)
        rw [hφ'x']
        exact h2
      have hφ'pos : 0 < φ' x₀ := by rw [hφ'x']; exact hφ₀
      have hφ'1 : φ' x₀ ≤ 1 := by rw [hφ'x']; exact cyCut_le_one _
      have key := li_yau_at_max hn0 hRic hu hpos hheat hα hR cyC1_nonneg hcC4 ht₀pos hεt₀
        (S := T - ε) (by linarith [ht₀I.2]) x₀ hφ'2 hφ'pos hφ'1
        (by simpa using hφ'g) (by simpa using hφ'Δ) hspace htime
      rw [hφ'x'] at key
      exact key
    · exact (not_lt.mp hGpos).trans hB0
  obtain ⟨hxK, htI⟩ : x ∈ K₁ ∧ t ∈ Icc ε T :=
    ⟨mem_closedEBall'.mpr ((mem_closedEBall'.mp hx).trans
      (ENNReal.ofReal_le_ofReal (by linarith))), ⟨ht.1.le, ht.2⟩⟩
  have hφx : φ x = 1 := by
    refine cyCut_eq_one ?_
    have h1 : D x ≤ R / 2 := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (mem_closedEBall'.mp hx)
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    rw [div_le_iff₀ hR]; linarith
  have := (hmax ((hKmem (t, x)).2 ⟨hxK, htI⟩)).trans hGq₀
  simpa [hGdef, hφx, hFdef, liYauF] using this

end RicciGeometry
