module

public import RicciGeometry.Splitting.Lemma172Connected
public import RicciGeometry.Splitting.SplittingMapRank
public import RicciGeometry.Splitting.SpacesToMapsComponent
public import RicciGeometry.Splitting.SpacesToMapsCore
public import RicciGeometry.Analysis.Poincare
public import RicciGeometry.Comparison.ComponentReduction

/-!
# Lemma 17.2 (almost Pythagorean theorem)

Lecture notes, Lemma 17.2 (p. 102): *Assume that `u` is `(k, δ)`-splitting on `B_16(p)` and that
`Ric ≥ -(n - 1)`. Take `x, z, w ∈ B_2(p)` such that (17) `|u(x) - u(z)| ≤ δ` and
(18) `||u(z) - u(w)| - d(z, w)| ≤ δ`. Then `|d²(x, z) + d²(z, w) - d²(x, w)| ≤ Ψ(δ | n)`.*

Formal reading: `Ψ(δ | n)` in `ε`–`δ` form (`∀ η > 0, ∃ δ > 0`), `δ = δ(n, η)` uniform in `k` (every `k ∈ ℕ`,
`k > n` vacuous by the rank lemma), the same `δ` as splitting parameter and tolerance in (17),
(18); `M` complete, not necessarily connected; points in `eball p 2`; distances
`(edist · ·).toReal` (finite on `B_2(p)`); `|·|` on `ℝᵏ` the Euclidean norm of `𝔼 k`; every `n`.

Proof: `pythagoras_of_isSplittingMap_connected` on the component of `p`
(`IsSplittingMap.component`), with `δ, r = 18 / 2^j` chosen from `η`; `n = 0` separately (a
connected `0`-manifold is a point).

* `IsSplittingMap.component` — restriction to the component of the centre;
* **`lemma_17_2`**.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local instance instLocallyConnectedSpaceEuclidean172 (n : ℕ) :
    LocallyConnectedSpace (𝔼 n) := inferInstance

universe u

section Component

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- A splitting map on `B_r(p)` restricts to a splitting map on the ball of the component of
`p` (the same ball, `image_eball_component`). -/
theorem IsSplittingMap.component {μ : Measure M} {k : ℕ} {ε r : ℝ} {p : M}
    {u : Fin k → M → ℝ} (h : IsSplittingMap n μ k ε r p u) :
    IsSplittingMap n (μ.comap Subtype.val) k ε r
      (⟨p, mem_componentOpens _ p⟩ : componentOpens (𝔼 n) p)
      (fun i (y : componentOpens (𝔼 n) p) ↦ u i y) := by
  set C := componentOpens (𝔼 n) p with hC
  set p' : C := ⟨p, mem_componentOpens _ p⟩ with hp'
  have hmem : ∀ yC : C, yC ∈ eball p' (ENNReal.ofReal r) →
      (yC : M) ∈ eball p (ENNReal.ofReal r) := fun yC hy ↦ hy
  have hdiff : ∀ i, ∀ yC : C, yC ∈ eball p' (ENNReal.ofReal r) → MDiffAt (u i) (yC : M) :=
    fun i yC hy ↦ ((h.smooth i).contMDiffAt (isOpen_eball.mem_nhds (hmem yC hy))).mdifferentiableAt
      (by simp)
  have hvol : μ.comap Subtype.val (eball p' (ENNReal.ofReal r)) =
      μ (eball p (ENNReal.ofReal r)) := comap_eball_component (𝔼 n) 𝓘(ℝ, 𝔼 n) μ p _
  refine ⟨fun i ↦ ?_, fun i y hy ↦ ?_, fun i y hy ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
  · exact (h.smooth i).comp (contMDiff_subtype_val.contMDiffOn) fun y hy ↦ hmem y hy
  · rw [rlap_comp_subtypeVal isOpen_eball (h.smooth i) y (hmem y hy)]
    exact h.harmonic i (hmem y hy)
  · rw [norm_rgrad_comp_subtypeVal' y (hdiff i y hy)]
    exact h.norm_rgrad_le i (hmem y hy)
  · rw [hvol]
    have e := setLIntegral_eball_component (n := n) μ p (ENNReal.ofReal r) (fun y ↦
      ENNReal.ofReal |⟪rgrad (E := 𝔼 n) (u i) y, rgrad (E := 𝔼 n) (u j) y⟫ -
        if i = j then 1 else 0|)
    refine le_trans (le_of_eq ?_) (e ▸ h.lintegral_gram_le i j)
    refine setLIntegral_congr_fun isOpen_eball.measurableSet fun yC hy ↦ ?_
    rw [inner_rgrad_comp_subtypeVal yC (hdiff i yC hy) (hdiff j yC hy)]
  · rw [hvol]
    have e := setLIntegral_eball_component (n := n) μ p (ENNReal.ofReal r) (fun y ↦
      ENNReal.ofReal (hsNormSq (rhess (𝔼 n) (u i) y)))
    refine le_trans (le_of_eq ?_) (e ▸ h.lintegral_hess_le i)
    congr 1
    refine setLIntegral_congr_fun isOpen_eball.measurableSet fun yC hy ↦ ?_
    rw [hsNormSq_rhess_comp_subtypeVal isOpen_eball (h.smooth i) yC (hmem yC hy)]

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] in
/-- Points of `B_ρ(p)` are points of the ball of the component of `p`. -/
theorem exists_mem_eball_component {p y : M} {ρ : ℝ≥0∞} (hy : y ∈ eball p ρ) :
    ∃ hyC : y ∈ componentOpens (𝔼 n) p,
      (⟨y, hyC⟩ : componentOpens (𝔼 n) p) ∈
        eball (⟨p, mem_componentOpens _ p⟩ : componentOpens (𝔼 n) p) ρ := by
  rw [← image_eball_component (𝔼 n) 𝓘(ℝ, 𝔼 n) p] at hy
  obtain ⟨yC, hyC, rfl⟩ := hy
  exact ⟨yC.2, hyC⟩

end Component

/-- The choice of the parameters of Lemmas 17.2 and 17.3 (constants `C ≥ 0`, `K > 0`). -/
theorem exists_params_17_2 (m : ℕ) {C K η : ℝ} (hC0 : 0 ≤ C) (hK : 0 < K) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ δ < 1 / ((m + 1 : ℕ) + 1 : ℝ) ^ 2 ∧ ∃ j : ℕ, ∃ r : ℝ,
      0 < r ∧ r ≤ 1 / 4 ∧ 2 ^ j * r = 18 ∧ ∀ k : ℕ, k ≤ m + 1 →
        48 * ((k : ℝ) * ((k : ℝ) * δ) + (k : ℝ) * (√δ / 16)) *
          doublingConst (m + 1) (-1) 32 ^ j < 1 ∧
        pythErrC C m k j δ r ≤ 1 ∧ K * √(pythErrC C m k j δ r) ≤ η := by
  set n : ℝ := ((m + 1 : ℕ) : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set t := min 1 ((η / K) ^ 2) with ht
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htη : t ≤ (η / K) ^ 2 := min_le_right _ _
  set ρt := min (1 / 4) (t / (3 * (1 + 2 * n))) with hρt
  have hρt0 : 0 < ρt := lt_min (by norm_num) (by positivity)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (18 / ρt) (by norm_num : (1 : ℝ) < 2)
  set r : ℝ := 18 / 2 ^ j with hr
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  have hr0 : 0 < r := by positivity
  have hrρ : r < ρt := by
    rw [hr, div_lt_iff₀ h2j]
    rw [div_lt_iff₀ hρt0] at hj
    linarith
  have hr4 : r ≤ 1 / 4 := hrρ.le.trans (min_le_left _ _)
  have hrt : r ≤ t / (3 * (1 + 2 * n)) := hrρ.le.trans (min_le_right _ _)
  have hjr : 2 ^ j * r = 18 := by rw [hr]; field_simp
  set D := doublingConst (m + 1) (-1) 32 with hD
  have hD0 : 0 < D := doublingConst_pos _ _ _
  have hDj : 0 < D ^ j := by positivity
  set B₀ := n ^ 2 + n + 1 with hB₀
  have hB₀pos : 0 < B₀ := by positivity
  set s := min (1 / 2) (min (t / 3) (min (1 / (2 * (n + 1) ^ 2))
    (min (t / (180 * (C + 1) * B₀ * D ^ j)) (1 / (96 * B₀ * D ^ j))))) with hs
  have hs0 : 0 < s := by
    refine lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))
  have hs1 : s ≤ 1 / 2 := min_le_left _ _
  have hs2 : s ≤ t / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hs3 : s ≤ 1 / (2 * (n + 1) ^ 2) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs4 : s ≤ t / (180 * (C + 1) * B₀ * D ^ j) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
  have hs5 : s ≤ 1 / (96 * B₀ * D ^ j) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
  set δ := s ^ 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδs : δ ≤ s := by
    have : s * s ≤ s * 1 := mul_le_mul_of_nonneg_left (by linarith) hs0.le
    rw [hδ, sq]; linarith
  have hsqδ : √δ = s := by rw [hδ]; exact Real.sqrt_sq hs0.le
  refine ⟨δ, hδ0, by linarith, ?_, j, r, hr0, hr4, hjr, fun k hk ↦ ?_⟩
  · have h1 : δ ≤ 1 / (2 * (n + 1) ^ 2) := hδs.trans hs3
    have h2 : 1 / (2 * (n + 1) ^ 2) < 1 / (n + 1) ^ 2 := by
      have : 0 < (n + 1) ^ 2 := by positivity
      apply one_div_lt_one_div_of_lt this; linarith
    exact h1.trans_lt h2
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hkn : (k : ℝ) ≤ n := by rw [hn]; exact_mod_cast hk
  set E := (k : ℝ) * ((k : ℝ) * δ) + (k : ℝ) * (√δ / 16) with hEeq
  have hE : E ≤ B₀ * s := by
    rw [hEeq, hsqδ]
    have h1 : (k : ℝ) * ((k : ℝ) * δ) ≤ n ^ 2 * s := by
      have : (k : ℝ) * k ≤ n ^ 2 := by
        calc (k : ℝ) * k ≤ n * n := mul_le_mul hkn hkn hk0 hn0
          _ = n ^ 2 := by ring
      calc (k : ℝ) * ((k : ℝ) * δ) = ((k : ℝ) * k) * δ := by ring
        _ ≤ n ^ 2 * s := mul_le_mul this hδs hδ0.le (by positivity)
    have h2 : (k : ℝ) * (s / 16) ≤ n * s := by
      have e1 := mul_le_mul_of_nonneg_right hkn hs0.le
      have e2 : (k : ℝ) * (s / 16) ≤ k * s := mul_le_mul_of_nonneg_left (by linarith) hk0
      linarith
    have hB : B₀ * s = n ^ 2 * s + n * s + s := by rw [hB₀]; ring
    linarith
  have hE0 : 0 ≤ E := by positivity
  have hEDj : E * D ^ j ≤ B₀ * s * D ^ j := mul_le_mul_of_nonneg_right hE hDj.le
  refine ⟨?_, ?_, ?_⟩
  · have h1 : B₀ * s * D ^ j ≤ 1 / 96 := by
      have := mul_le_mul_of_nonneg_left hs5 (by positivity : 0 ≤ B₀ * D ^ j)
      calc B₀ * s * D ^ j = B₀ * D ^ j * s := by ring
        _ ≤ B₀ * D ^ j * (1 / (96 * B₀ * D ^ j)) := this
        _ = 1 / 96 := by field_simp
    linarith
  all_goals
    have hP : pythErrC C m k j δ r ≤ t := by
      unfold pythErrC
      rw [← hD, ← hEeq]
      have h1 : 60 * C * E * D ^ j ≤ t / 3 := by
        have h2 : B₀ * s * D ^ j * (180 * (C + 1)) ≤ t := by
          have := mul_le_mul_of_nonneg_left hs4 (by positivity : 0 ≤ 180 * (C + 1) * B₀ * D ^ j)
          calc B₀ * s * D ^ j * (180 * (C + 1)) = 180 * (C + 1) * B₀ * D ^ j * s := by ring
            _ ≤ 180 * (C + 1) * B₀ * D ^ j * (t / (180 * (C + 1) * B₀ * D ^ j)) := this
            _ = t := by field_simp
        have h3 : 60 * C * E * D ^ j ≤ 60 * (C + 1) * (B₀ * s * D ^ j) := by
          have : 60 * C * E * D ^ j = 60 * C * (E * D ^ j) := by ring
          rw [this]
          have hc : 60 * C ≤ 60 * (C + 1) := by linarith
          exact mul_le_mul hc hEDj (by positivity) (by positivity)
        linarith
      have h4 : (1 + (k : ℝ) * (1 + δ)) * r ≤ t / 3 := by
        have h5 : 1 + (k : ℝ) * (1 + δ) ≤ 1 + 2 * n := by
          have e1 : (k : ℝ) * (1 + δ) ≤ n * 2 :=
            mul_le_mul hkn (by linarith) (by positivity) hn0
          linarith
        have h6 : (1 + 2 * n) * r ≤ t / 3 := by
          have := mul_le_mul_of_nonneg_left hrt (by positivity : (0 : ℝ) ≤ 1 + 2 * n)
          calc (1 + 2 * n) * r ≤ (1 + 2 * n) * (t / (3 * (1 + 2 * n))) := this
            _ = t / 3 := by field_simp
        calc (1 + (k : ℝ) * (1 + δ)) * r ≤ (1 + 2 * n) * r :=
              mul_le_mul_of_nonneg_right h5 hr0.le
          _ ≤ t / 3 := h6
      linarith
  · linarith
  · have hsq : √(pythErrC C m k j δ r) ≤ η / K := by
      calc √(pythErrC C m k j δ r) ≤ √((η / K) ^ 2) := Real.sqrt_le_sqrt (hP.trans htη)
        _ = η / K := Real.sqrt_sq (by positivity)
    calc K * √(pythErrC C m k j δ r) ≤ K * (η / K) := by gcongr
      _ = η := by field_simp

/-- **Lemma 17.2** (almost Pythagorean theorem), lecture notes p. 102. For every `n` and `η > 0`
there is `δ > 0` (uniform in `k`) such that, for every complete Riemannian `n`-manifold with
`Ric ≥ -(n - 1)` (not necessarily connected), every `k`, `p` and every `(k, δ)`-splitting map `u`
on `B_16(p)`: if `x, z, w ∈ B_2(p)` satisfy `|u(x) - u(z)| ≤ δ` and
`||u(z) - u(w)| - d(z, w)| ≤ δ`, then `|d(x, z)² + d(z, w)² - d(x, w)²| ≤ η`. -/
theorem lemma_17_2 (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
        [CompleteSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-((n : ℝ) - 1)) →
        ∀ (k : ℕ) (p : M) (u : Fin k → M → ℝ), IsSplittingMap n μ k δ 16 p u →
        ∀ x ∈ eball p (ENNReal.ofReal 2), ∀ z ∈ eball p (ENNReal.ofReal 2),
        ∀ w ∈ eball p (ENNReal.ofReal 2),
          ‖(WithLp.toLp 2 (fun i ↦ u i x) : 𝔼 k) - WithLp.toLp 2 (fun i ↦ u i z)‖ ≤ δ →
          |‖(WithLp.toLp 2 (fun i ↦ u i z) : 𝔼 k) - WithLp.toLp 2 (fun i ↦ u i w)‖ -
            (edist z w).toReal| ≤ δ →
          |(edist x z).toReal ^ 2 + (edist z w).toReal ^ 2 - (edist x w).toReal ^ 2| ≤ η := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `n = 0`: the ball `B_2(p)` is `{p}`
    refine ⟨1, one_pos, fun M _ _ _ _ _ _ _ _ _ μ _ _ k p u _ x hx z hz w hw _ _ ↦ ?_⟩
    have hpt : ∀ y ∈ eball p (ENNReal.ofReal 2), y = p := by
      intro y hy
      obtain ⟨hyC, -⟩ := exists_mem_eball_component (n := 0) hy
      have := eq_of_chartedSpace_zero (⟨p, mem_componentOpens _ p⟩ : componentOpens (𝔼 0) p)
        ⟨y, hyC⟩
      exact congrArg Subtype.val this
    rw [hpt x hx, hpt z hz, hpt w hw]
    simp only [edist_self, ENNReal.toReal_zero]
    norm_num
    exact hη.le
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨δ, hδ0, hδ1, hδn, j, r, hr0, hr4, hjr, hk⟩ :=
    exists_params_17_2 m (pythConst_nonneg m) (by norm_num : (0 : ℝ) < 200) hη
  refine ⟨δ, hδ0, fun M _ _ _ _ _ _ _ _ _ μ hμ hRic k p u hu x hx z hz w hw hxz hzw ↦ ?_⟩
  -- `k ≤ n` (rank lemma)
  have hkn : k ≤ m + 1 := by
    by_contra hcon
    exact not_isSplittingMap_of_lt_of_isRiemannianVolume hμ (by omega) hδn (by norm_num) p u hu
  obtain ⟨hAV, hψ, hη'⟩ := hk k hkn
  -- the component of `p`
  set C := componentOpens (𝔼 (m + 1)) p with hCdef
  set p' : C := ⟨p, mem_componentOpens _ p⟩ with hp'
  have hμC : IsRiemannianVolume (m + 1) C (μ.comap Subtype.val) :=
    isRiemannianVolume_comap C hμ
  have hRicC : RicciGE (m + 1) C (m * (-1)) := by
    have := ricciGE_restrict C hRic
    convert this using 1
    push_cast; ring
  obtain ⟨hxC, hxB⟩ := exists_mem_eball_component (n := m + 1) hx
  obtain ⟨hzC, hzB⟩ := exists_mem_eball_component (n := m + 1) hz
  obtain ⟨hwC, hwB⟩ := exists_mem_eball_component (n := m + 1) hw
  have := pythagoras_of_isSplittingMap_connected hμC hRicC hδ0 hδ1 hu.component hr0 hr4 hjr
    hAV hψ hxB hzB hwB hxz hzw
  exact this.trans hη'

end RicciGeometry
