module

public import RicciGeometry.Splitting.SpacesToMapsFrame
public import RicciGeometry.Splitting.SplittingMapRank
public import IntermediateCurvature.Splitting.Prop22

/-!
# Harmonic splitting maps from a pointed approximation into `ℝᵏ × Z` (connected case)

Support for Theorem 16.17 (lecture notes, p. 100),
for a complete **connected** Riemannian manifold `M` (the general case is reduced to this one in
`RicciGeometry.Splitting.SpacesToMaps`).

* `exists_splitting_map_of_isPointedApprox`: Proposition 2.2 of the intermediate-curvature source
  (`IntermediateCurvature.harmonicSplittingInput`), with the split ball (proper length `Z` in the
  universe of `M`) replaced by a pointed approximation `B̄_{s⁻¹r}(x) → B̄_{s⁻¹r}((0, z))` into
  `ℝᵏ × Z` for an **arbitrary** metric space `Z`, and any `0 < s ≤ εP22 n k η`. Same proof:
  split frame (`exists_isSplitFrame_of_isPointedApprox`), then the source's
  `exists_splitting_map_of_splitFrame`.
* `false_of_isSplitFrame_succ` (the case `k > n`): an `n`-manifold with
  `Ric ≥ -s/r²` carries no split frame with `n + 1` directions at the parameters of
  `η = 1/2`. Proof: the harmonic replacements of the `n + 1` coordinate functions of the frame have
  small entrywise `L¹` Gram defect on `B_{2r}(x)` (the estimates of the source's
  `exists_splitting_map_of_splitFrame`, repeated here because that theorem carries an (unused)
  premise `k ≤ n`), whereas `n + 1` vectors in an `n`-dimensional space have Gram defect `≥ 1`
  at every point (`one_le_sum_abs_inner_sub_of_finrank_lt`).
* `eq_of_chartedSpace_zero`: a connected manifold modelled on `ℝ⁰` is a point (used for `n = 0`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

universe u v

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- A connected manifold modelled on `ℝ⁰` has a single point. -/
theorem eq_of_chartedSpace_zero {X : Type*} [TopologicalSpace X] [T1Space X]
    [ChartedSpace (𝔼 0) X] [ConnectedSpace X] (x y : X) : y = x := by
  have hsrc : (chartAt (𝔼 0) x).source = {x} := by
    ext w
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · exact (chartAt (𝔼 0) x).injOn hw (mem_chart_source (𝔼 0) x) (Subsingleton.elim _ _)
    · rw [mem_singleton_iff.1 hw]; exact mem_chart_source _ _
  have hopen : IsOpen ({x} : Set X) := hsrc ▸ (chartAt (𝔼 0) x).open_source
  have h := (IsClopen.eq_univ ⟨isClosed_singleton, hopen⟩ (singleton_nonempty x))
  have hy : y ∈ ({x} : Set X) := h ▸ mem_univ y
  exact hy

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **Proposition 2.2 of the source, for a pointed approximation into `ℝᵏ × Z` with `Z` an
arbitrary metric space** (connected `M`, `1 ≤ k ≤ n`, any `0 < s ≤ εP22 n k η`). -/
theorem exists_splitting_map_of_isPointedApprox (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {η : ℝ} (hη : 0 < η) {s r : ℝ} (hs : 0 < s)
    (hsP : s ≤ εP22 n k η) (hr : 0 < r) (hRic : RicciGE n M (-(s / r ^ 2))) {x : M}
    {Z : Type v} [MetricSpace Z] {z : Z} {f : MetricOf M → WithLp 2 ((𝔼 k) × Z)}
    (hf : IsPointedApprox f (toMetricOf x) (WithLp.toLp 2 (0, z)) (s⁻¹ * r) (s * r)) :
    ∃ u : Fin k → M → ℝ,
      (∀ a, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (u a) (eball x (ENNReal.ofReal (4 * r)))) ∧
      (∀ a, ∀ y ∈ eball x (ENNReal.ofReal (4 * r)), rlap (𝔼 n) (u a) y = 0) ∧
      (∀ a, ∀ y ∈ eball x (ENNReal.ofReal (2 * r)), ‖rgrad (E := 𝔼 n) (u a) y‖ ≤ CP22 n) ∧
      SplittingBound (n := n) μ u x r η := by
  have hc := coreEps_pos (n := n) (k := k) hη
  have hcL := coreL_pos n k η
  have hε8 : s ≤ 1 / 10 ^ 8 := hsP.trans (min_le_left _ _)
  have hεc : s ≤ coreEps n k η := hsP.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεs : s ≤ (coreEps n k η / (3 * 10 ^ 4)) ^ 2 :=
    hsP.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεL : s ≤ 1 / coreL n k η ^ 2 :=
    hsP.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨q₁, q₂, p₁, p₂, hF⟩ := exists_isSplitFrame_of_isPointedApprox hs hε8 hr hf
  have hsq : 0 < √s := Real.sqrt_pos.2 hs
  have hΨ : 3 * splitErr s ≤ coreEps n k η := by
    have h1 : √s ≤ coreEps n k η / (3 * 10 ^ 4) := by
      rw [show coreEps n k η / (3 * 10 ^ 4) = √((coreEps n k η / (3 * 10 ^ 4)) ^ 2) by
        rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt hεs
    unfold splitErr
    rw [le_div_iff₀ (by norm_num)] at h1
    linarith
  have hL : coreL n k η ≤ (√s)⁻¹ := by
    have h1 : √s ≤ 1 / coreL n k η := by
      rw [show 1 / coreL n k η = √((1 / coreL n k η) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (by rwa [div_pow, one_pow])
    rw [le_inv_comm₀ hcL hsq, ← one_div]
    exact h1
  have hΨ0 : 0 ≤ 3 * splitErr s := by unfold splitErr; positivity
  obtain ⟨v, h1, h2, h3, h4, -⟩ := exists_splitting_map_of_splitFrame (μ := μ) hn hμ hk hkn hη hr
    hs.le hεc hΨ0 hΨ hL hRic hF
  exact ⟨v, h1, h2, h3, h4⟩

/-- **No split frame with `n + 1` directions** on an `n`-manifold with `Ric ≥ -ε/r²`, at the
parameters of `η = 1/2` (see the module docstring). -/
theorem false_of_isSplitFrame_succ (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {ε Ψ L r : ℝ}
    (hr : 0 < r) (hε0 : 0 ≤ ε) (hε : ε ≤ coreEps n (n + 1) (1 / 2)) (hΨ0 : 0 ≤ Ψ)
    (hΨ : Ψ ≤ coreEps n (n + 1) (1 / 2)) (hL : coreL n (n + 1) (1 / 2) ≤ L)
    (hRic : RicciGE n M (-(ε / r ^ 2))) {x : M} {q₁ q₂ : Fin (n + 1) → M}
    {p₁ p₂ : Fin (n + 1) → Fin (n + 1) → M}
    (hF : IsSplitFrame (n + 1) Ψ L r x q₁ q₂ p₁ p₂) : False := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hη : (0 : ℝ) < 1 / 2 := by norm_num
  -- the parameter `λ` and its consequences (as in `exists_splitting_map_of_splitFrame`)
  set lam := coreLam n (n + 1) (1 / 2) with hlam
  have hlam0 : 0 < lam := coreLam_pos hη
  have hlam1 : lam ≤ 1 := coreLam_le_one n (n + 1) (1 / 2)
  have hlamK : lam ≤ (1 / 2) / ((coreK n (n + 1) + 1) * coreD n) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hεl : ε ≤ lam ^ 4 / (n + 1) := hε.trans (min_le_left _ _)
  have hεκ : 4 * ε ≤ gcKappa n := by have := hε.trans (min_le_right _ _); linarith
  have hl2 : lam ^ 2 ≤ lam := by nlinarith
  have hl4 : lam ^ 4 ≤ lam ^ 2 := by nlinarith [sq_nonneg lam, pow_le_one₀ hlam0.le hlam1 (n := 2)]
  have hεl4 : ε * ((n : ℝ) + 1) ≤ lam ^ 4 := by rwa [le_div_iff₀ (by positivity)] at hεl
  have hΨl : Ψ ≤ lam ^ 2 := by
    have h1 : Ψ * ((n : ℝ) + 1) ≤ lam ^ 4 := by
      rw [← le_div_iff₀ (by positivity)]; exact hΨ.trans (min_le_left _ _)
    nlinarith
  have hL128 : 128 ≤ L := (le_coreL n (n + 1) (1 / 2)).trans hL
  have hτ : splitTau n ε L ≤ 2 * lam ^ 2 := by
    unfold splitTau
    have t1 : 4 * ((n : ℝ) - 1) / L ≤ lam ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have h4 : 4 * (n : ℝ) / lam ^ 2 ≤ L := by
        have := hL; unfold coreL at this; linarith
      have h5 : 4 * (n : ℝ) ≤ lam ^ 2 * L := by
        rw [div_le_iff₀ (by positivity)] at h4; linarith
      linarith
    have t2 : √(((n : ℝ) - 1) * ε) ≤ lam ^ 2 := by
      rw [show lam ^ 2 = √((lam ^ 2) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith
  -- the replacements
  have hfar : ∀ a, 16 * r < distFn x (q₁ a) := fun a ↦ by
    have := (hF.far_q a).1
    change L * r / 2 ≤ distFn x (q₁ a) at this
    nlinarith
  choose β u hR hβ hgrad hT _hsup using fun a : Fin (n + 1) ↦
    exists_good_repl (μ := μ) hn hμ hr hlam0 hlam1 hε0 hεκ hΨ0 hΨl hL128 hτ hRic
      (hF.far_q a).1 (hF.far_q a).2 (hF.excess_q a)
  choose β' u' hR' hβ' hgrad' hT' _hs' using fun (a b : Fin (n + 1)) (hab : a < b) ↦
    exists_good_repl (μ := μ) hn hμ hr hlam0 hlam1 hε0 hεκ hΨ0 hΨl hL128 hτ hRic
      (hF.far_p a b hab).1 (hF.far_p a b hab).2 (hF.excess_p a b hab)
  set U := eball x (ENNReal.ofReal (16 * r)) with hU
  set B8 := eball x (ENNReal.ofReal (8 * r)) with hB8
  set B2 := eball x (ENNReal.ofReal (2 * r)) with hB2
  set μ32 := (μ (eball x (ENNReal.ofReal (32 * r)))).toReal with hμ32
  set μ2 := (μ B2).toReal with hμ2
  have hμ32n : 0 ≤ μ32 := ENNReal.toReal_nonneg
  have hB2B8 : B2 ⊆ B8 := eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith))
  set C := CP22 n with hC
  have hC0 : 0 < C := CP22_pos n
  -- the Gram entries
  set G : Fin (n + 1) → Fin (n + 1) → M → ℝ := fun a b y ↦
    |⟪rgrad (E := 𝔼 n) (u a) y, rgrad (E := 𝔼 n) (u b) y⟫ - if a = b then 1 else 0| with hG
  have hGc : ∀ a b, ContinuousOn (G a b) U := fun a b ↦
    ((continuousOn_inner_rgrad isOpen_eball (hR a).smooth (hR b).smooth).sub
      continuousOn_const).abs
  have hGi : ∀ a b, IntegrableOn (G a b) B8 μ := fun a b ↦
    integrableOn_eball_of_continuousOn hμ (by linarith) (hGc a b)
  have hGb : ∀ a b, ∫ y in B8, G a b y ∂μ ≤ (1723 + 8 * C) * lam * μ32 := by
    intro a b
    have hpol : ∀ a b (hab : a < b), ∀ y ∈ closedEBall x (ENNReal.ofReal (16 * r)),
        |halfDiffFn (p₁ a b) (p₂ a b) x y -
          (halfDiffFn (q₁ a) (q₂ a) x y + halfDiffFn (q₁ b) (q₂ b) x y) / √2| ≤ Ψ * r :=
      fun a b hab y hy ↦ hF.polar a b hab y
        (closedEBall_subset_closedEBall (ENNReal.ofReal_le_ofReal (by linarith)) hy)
    have hoff : ∀ a b (hab : a < b), ∫ y in B8,
        |⟪rgrad (E := 𝔼 n) (u a) y, rgrad (E := 𝔼 n) (u b) y⟫| ∂μ ≤
          (1154 + 8 * C) * lam * μ32 := fun a b hab ↦
      setIntegral_abs_inner_le_of_good hμ hr hlam0 hlam1 hΨ0 hΨl (hfar a) (hR a) (hR b)
        (hR' a b hab) (hβ a) (hβ b) (hβ' a b hab) (hpol a b hab) (hgrad' a b hab) (hT a) (hT b)
        (hT' a b hab)
    have hl : 0 ≤ lam * μ32 := by positivity
    have hl' : 0 ≤ C * lam * μ32 := by positivity
    rcases lt_trichotomy a b with hab | rfl | hab
    · have e : ∀ y, G a b y = |⟪rgrad (E := 𝔼 n) (u a) y, rgrad (E := 𝔼 n) (u b) y⟫| :=
        fun y ↦ by rw [hG]; dsimp only; rw [ite_eq_right hab.ne, sub_zero]
      simp only [e]
      linarith [hoff a b hab]
    · have e : ∀ y, G a a y = |‖rgrad (E := 𝔼 n) (u a) y‖ ^ 2 - 1| :=
        fun y ↦ by rw [hG]; dsimp only; rw [ite_eq_left rfl, real_inner_self_eq_norm_sq]
      simp only [e]
      linarith [hT a]
    · have e : ∀ y, G a b y = |⟪rgrad (E := 𝔼 n) (u b) y, rgrad (E := 𝔼 n) (u a) y⟫| :=
        fun y ↦ by rw [hG]; dsimp only; rw [ite_eq_right hab.ne', sub_zero, real_inner_comm]
      simp only [e]
      linarith [hoff b a hab]
  have hGb2 : ∀ a b, ∫ y in B2, G a b y ∂μ ≤ (1723 + 8 * C) * lam * μ32 := fun a b ↦
    (setIntegral_mono_set (hGi a b) (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall hB2B8)).trans (hGb a b)
  have hGi2 : ∀ a b, IntegrableOn (G a b) B2 μ := fun a b ↦ (hGi a b).mono_set hB2B8
  -- doubling `μ(B_{32r}) ≤ coreD n · μ(B_{2r})`
  have hdbl : μ32 ≤ coreD n * μ2 := by
    have hκ : 0 ≤ ε / r ^ 2 := by positivity
    have hκρ : ε / r ^ 2 * (32 * r) ^ 2 ≤ 1 := by
      have e : ε / r ^ 2 * (32 * r) ^ 2 = 1024 * ε := by field_simp; ring
      rw [e]; exact (eps_bounds_of_gcKappa (n := n) hε0 hεκ).2.1
    have h := measure_eball_le_mul_pow hn hμ hκ hRic x (ρ₁ := 2 * r) (ρ₂ := 32 * r)
      (by positivity) (by linarith) hκρ
    have e16 : 32 * r / (2 * r) = 16 := by field_simp; norm_num
    rw [e16] at h
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_eball_lt_top hμ x _).ne) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (show (0 : ℝ) ≤ bgDoublingConst n * 16 ^ n from (coreD_pos n).le)] at h'
    exact h'
  -- the rank lemma, pointwise
  have hpt : ∀ y, (1 : ℝ) ≤ ∑ a, ∑ b, G a b y := by
    intro y
    have hfr : Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) = n := finrank_euclideanSpace_fin
    exact one_le_sum_abs_inner_sub_of_finrank_lt (V := TangentSpace 𝓘(ℝ, 𝔼 n) y)
      (m := n + 1) (by omega) (fun i ↦ rgrad (E := 𝔼 n) (u i) y)
  -- integrating
  have hsumi : IntegrableOn (fun y ↦ ∑ a, ∑ b, G a b y) B2 μ :=
    integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hGi2 a b
  have hlow : μ2 ≤ ∫ y in B2, ∑ a, ∑ b, G a b y ∂μ := by
    have h1 := setIntegral_mono_on (integrableOn_const (measure_eball_lt_top hμ x _).ne) hsumi
      isOpen_eball.measurableSet (fun y _ ↦ hpt y)
    rwa [setIntegral_const, smul_eq_mul, mul_one, measureReal_def] at h1
  have hsplit : ∫ y in B2, ∑ a, ∑ b, G a b y ∂μ = ∑ a, ∑ b, ∫ y in B2, G a b y ∂μ := by
    rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hGi2 a b]
    exact Finset.sum_congr rfl fun a _ ↦ integral_finsetSum _ fun b _ ↦ hGi2 a b
  have hsum1 : ∑ a, ∑ b, ∫ y in B2, G a b y ∂μ ≤
      ((n : ℝ) + 1) ^ 2 * ((1723 + 8 * C) * lam * μ32) := by
    calc ∑ a, ∑ b, ∫ y in B2, G a b y ∂μ ≤ ∑ _a : Fin (n + 1), ∑ _b : Fin (n + 1),
          (1723 + 8 * C) * lam * μ32 := Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum
            fun b _ ↦ hGb2 a b
      _ = ((n : ℝ) + 1) ^ 2 * ((1723 + 8 * C) * lam * μ32) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  -- the constants
  have hK : ((n : ℝ) + 1) ^ 2 * (1723 + 8 * C) ≤ coreK n (n + 1) := by
    have h0 : 0 ≤ ((n : ℝ) + 1) * (72 * |gcConst n| + C ^ 2) := by positivity
    have h1 : 0 ≤ ((n : ℝ) + 1) ^ 2 * (1723 + 8 * C) := by positivity
    have e : coreK n (n + 1) = (C ^ 2 + 1) * ((1723 + 8 * C) * ((n : ℝ) + 1) ^ 2) +
        ((n : ℝ) + 1) * (72 * |gcConst n| + C ^ 2) := by
      simp only [coreK, hC]; push_cast; ring
    rw [e]; nlinarith [sq_nonneg C]
  have hKl : coreK n (n + 1) * lam * coreD n ≤ 1 / 2 := by
    have hD := coreD_pos n
    have hK0 := coreK_nonneg n (n + 1)
    rw [le_div_iff₀ (by positivity)] at hlamK
    nlinarith [mul_nonneg hlam0.le hD.le]
  have hμ2pos : 0 < μ2 := ENNReal.toReal_pos (measure_eball_pos hμ x (by positivity)).ne'
    (measure_eball_lt_top hμ x _).ne
  have hfin : μ2 ≤ coreK n (n + 1) * lam * coreD n * μ2 := by
    have hcl : 0 ≤ (1723 + 8 * C) * lam := by positivity
    calc μ2 ≤ ((n : ℝ) + 1) ^ 2 * ((1723 + 8 * C) * lam * μ32) := by linarith
      _ = ((n : ℝ) + 1) ^ 2 * (1723 + 8 * C) * lam * μ32 := by ring
      _ ≤ coreK n (n + 1) * lam * μ32 := by gcongr
      _ ≤ coreK n (n + 1) * lam * (coreD n * μ2) := by
          have := coreK_nonneg n (n + 1); gcongr
      _ = coreK n (n + 1) * lam * coreD n * μ2 := by ring
  nlinarith

end RicciGeometry
