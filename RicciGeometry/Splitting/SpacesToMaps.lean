module

public import RicciGeometry.Splitting.SpacesToMapsCore
public import RicciGeometry.Splitting.SpacesToMapsComponent
public import RicciGeometry.Splitting.SplittingSpace
public import RicciGeometry.GromovHausdorff.PointedConverse

/-!
# Splitting spaces give splitting maps: Theorem 16.17 without clause (ii) (intermediate)

Lecture notes, Theorem 16.17 (p. 100): *for every `ε > 0` there exists `δ > 0` such that the
following holds. Suppose that `(Mⁿ, g)` satisfies `Ric ≥ -(n-1)δ` and
`d_pGH((B_{δ⁻¹}(p), p), (B_{δ⁻¹}((z, 0ᵏ)), (z, 0ᵏ))) < δ` for some complete length metric
space `Z`. Then there exists a `(k, ε)`-splitting map `u : B_1(p) → ℝᵏ`.*

**This file does not prove Theorem 16.17.** It proves the intermediate
`splitting_map_of_splitting_space_of_gradientBound`, whose hypotheses are exactly the notes'
(readings: `δ = δ(n, ε)`, uniform in `k`; `pghEDist` of the open balls with base points;
ℓ² product `Z × ℝᵏ`, base point `(z, 0)`, hypothesis-side `Z` in any universe;
`M` not necessarily connected; every `k ∈ ℕ`, no `k ≤ n`), and whose conclusion is
Definition 16.14 on `B_1(p)` **with clause (ii) `sup |∇u_i| ≤ 1 + ε` replaced by
the non-sharp bound `sup_{B_1(p)} |∇u_i| ≤ CP22 n`** (the gradient constant of Proposition 2.2 of
the intermediate-curvature source, depending on `n` only). The sharp clause (ii) needs
Remark 16.15 (a mean-value inequality for subsolutions), which is not available.

Proof:
* constants: `η = min(ε², ε/4)`, `s = min_{k ≤ n} εP22 n k η ∧ εP22 n (n+1) (1/2)`,
  `δ = s / (16 (n + 1))`;
* `k = 0`: vacuous;
* the hypothesis is transported to the connected component `C` of `p` and to `MetricOf C`
  (isometries of balls), then turned into a pointed `8δ`-approximation of closed balls of radius
  `s⁻¹/2` (`exists_isPointedApprox_of_pghEDist_lt`; `Z × ℝᵏ` has approximate segments since `Z`
  is a length space), hence a split frame at scale `r = 1/2` (`exists_isSplitFrame_of_isPointedApprox`);
* `n = 0`: a connected `0`-manifold is a point, contradicting the far points of the frame
  (`k ≥ 1`);
* `n < k`: impossible (`false_of_isSplitFrame_succ`, rank lemma);
* `1 ≤ k ≤ n`: Proposition 2.2 (`exists_splitting_map_of_isPointedApprox`) on `C` at `r = 1/2`
  gives harmonic `w` on `B_2(p)`, `|∇w_i| ≤ CP22 n` on `B_1(p)` and `SplittingBound … (1/2) η`;
  clauses (iii), (iv) on `B_1(p)` follow (`lintegral_gram_hess_of_splittingBound`);
  finally `u_i = extendOpens C w_i` transports everything back to `M`
  (`RicciGeometry.Splitting.SpacesToMapsComponent`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

universe u v

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### Constants -/

/-- The accuracy `η = min(ε², ε/4)` asked of Proposition 2.2. -/
def spacesToMapsEta (ε : ℝ) : ℝ := min (ε ^ 2) (ε / 4)

/-- The split parameter `s(n, ε) = min (min_{k ≤ n} εP22 n k η) (εP22 n (n+1) (1/2))`. -/
def spacesToMapsParam (n : ℕ) (ε : ℝ) : ℝ :=
  min ((Finset.range (n + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos n)⟩
    (fun k ↦ εP22 n k (spacesToMapsEta ε))) (εP22 n (n + 1) (1 / 2))

/-- The constant `δ(n, ε) = s(n, ε) / (16 (n + 1))` of Theorem 16.17. -/
def spacesToMapsDelta (n : ℕ) (ε : ℝ) : ℝ := spacesToMapsParam n ε / (16 * ((n : ℝ) + 1))

theorem spacesToMapsEta_pos {ε : ℝ} (hε : 0 < ε) : 0 < spacesToMapsEta ε :=
  lt_min (by positivity) (by positivity)

theorem spacesToMapsParam_pos (n : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 < spacesToMapsParam n ε :=
  lt_min ((Finset.lt_inf'_iff _).2 fun _ _ ↦ εP22_pos (spacesToMapsEta_pos hε))
    (εP22_pos (by norm_num))

theorem spacesToMapsParam_le (n : ℕ) (ε : ℝ) {k : ℕ} (hkn : k ≤ n) :
    spacesToMapsParam n ε ≤ εP22 n k (spacesToMapsEta ε) :=
  (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_range.2 (by omega)))

theorem spacesToMapsParam_le_succ (n : ℕ) (ε : ℝ) :
    spacesToMapsParam n ε ≤ εP22 n (n + 1) (1 / 2) :=
  min_le_right _ _

theorem spacesToMapsDelta_pos (n : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 < spacesToMapsDelta n ε := by
  have := spacesToMapsParam_pos n hε
  unfold spacesToMapsDelta
  positivity

/-- The frame parameters of `s ≤ εP22 n k η` (the arithmetic of the source's
`harmonicSplittingInput`). -/
theorem frameParams_of_le_εP22 {n k : ℕ} {η s : ℝ} (hη : 0 < η) (hs : 0 < s)
    (hsP : s ≤ εP22 n k η) :
    s ≤ 1 / 10 ^ 8 ∧ s ≤ coreEps n k η ∧ 3 * splitErr s ≤ coreEps n k η ∧
      coreL n k η ≤ (√s)⁻¹ := by
  have hc := coreEps_pos (n := n) (k := k) hη
  have hcL := coreL_pos n k η
  have hεs : s ≤ (coreEps n k η / (3 * 10 ^ 4)) ^ 2 :=
    hsP.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεL : s ≤ 1 / coreL n k η ^ 2 :=
    hsP.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsq : 0 < √s := Real.sqrt_pos.2 hs
  refine ⟨hsP.trans (min_le_left _ _), hsP.trans ((min_le_right _ _).trans (min_le_left _ _)),
    ?_, ?_⟩
  · have h1 : √s ≤ coreEps n k η / (3 * 10 ^ 4) := by
      rw [show coreEps n k η / (3 * 10 ^ 4) = √((coreEps n k η / (3 * 10 ^ 4)) ^ 2) by
        rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt hεs
    unfold splitErr
    rw [le_div_iff₀ (by norm_num)] at h1
    linarith
  · have h1 : √s ≤ 1 / coreL n k η := by
      rw [show 1 / coreL n k η = √((1 / coreL n k η) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (by rwa [div_pow, one_pow])
    rw [le_inv_comm₀ hcL hsq, ← one_div]
    exact h1

/-! ### Clauses (iii), (iv) from the source's integral bound -/

section Bound

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] {μ : Measure M} {k : ℕ} {u : Fin k → M → ℝ}

/-- The source's bound `SplittingBound μ u x r η` gives clauses (iii) (with `√η`) and (iv)
(with `4η`) of Definition 16.14 on `B_{2r}(x)` (the computation of bridge B2, which does not use
the gradient bound). -/
theorem lintegral_gram_hess_of_splittingBound {x : M} {r η : ℝ} (hη : 0 < η)
    (hb : SplittingBound (n := n) μ u x r η) :
    (∀ i j, ∫⁻ y in eball x (ENNReal.ofReal (2 * r)),
      ENNReal.ofReal |⟪rgrad (E := 𝔼 n) (u i) y, rgrad (E := 𝔼 n) (u j) y⟫ -
        if i = j then 1 else 0| ∂μ ≤
      ENNReal.ofReal √η * μ (eball x (ENNReal.ofReal (2 * r)))) ∧
    (∀ i, ENNReal.ofReal ((2 * r) ^ 2) * ∫⁻ y in eball x (ENNReal.ofReal (2 * r)),
      ENNReal.ofReal (hsNormSq (rhess (𝔼 n) (u i) y)) ∂μ ≤
      ENNReal.ofReal (4 * η) * μ (eball x (ENNReal.ofReal (2 * r)))) := by
  set B := eball x (ENNReal.ofReal (2 * r)) with hBdef
  set F : M → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (splitExcess (n := n) u r y) with hFdef
  have hb' : ∫⁻ y in B, F y ∂μ ≤ ENNReal.ofReal η * μ B := hb
  set s := √η with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 hη
  have hdef : ∀ y, defectSq (gramField (E := 𝔼 n) u y) ≤ splitExcess (n := n) u r y := by
    intro y
    have : 0 ≤ r ^ 2 * ∑ a, hsNormSq (rhess (𝔼 n) (u a) y) :=
      mul_nonneg (sq_nonneg r) (Finset.sum_nonneg fun a _ ↦ hsNormSq_nonneg _)
    simp only [splitExcess]; linarith
  have hentry : ∀ y i j, (⟪rgrad (E := 𝔼 n) (u i) y, rgrad (E := 𝔼 n) (u j) y⟫ -
      if i = j then 1 else 0) ^ 2 ≤ splitExcess (n := n) u r y := by
    intro y i j
    refine le_trans ?_ (hdef y)
    have hj : ∀ a, ∀ b, 0 ≤ (gramField (E := 𝔼 n) u y a b - if a = b then 1 else 0) ^ 2 :=
      fun _ _ ↦ sq_nonneg _
    calc _ = (gramField (E := 𝔼 n) u y i j - if i = j then 1 else 0) ^ 2 := by
            rw [gramField_apply]
      _ ≤ ∑ b, (gramField (E := 𝔼 n) u y i b - if i = b then 1 else 0) ^ 2 :=
          Finset.single_le_sum (f := fun b ↦ (gramField (E := 𝔼 n) u y i b -
            if i = b then 1 else 0) ^ 2) (fun b _ ↦ hj i b) (Finset.mem_univ j)
      _ ≤ defectSq (gramField (E := 𝔼 n) u y) :=
          Finset.single_le_sum (f := fun a ↦ ∑ b, (gramField (E := 𝔼 n) u y a b -
            if a = b then 1 else 0) ^ 2)
            (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hj a b) (Finset.mem_univ i)
  have hhess : ∀ y i, (2 * r) ^ 2 * hsNormSq (rhess (𝔼 n) (u i) y) ≤
      4 * splitExcess (n := n) u r y := by
    intro y i
    have h1 : hsNormSq (rhess (𝔼 n) (u i) y) ≤ ∑ a, hsNormSq (rhess (𝔼 n) (u a) y) :=
      Finset.single_le_sum (f := fun a ↦ hsNormSq (rhess (𝔼 n) (u a) y))
        (fun a _ ↦ hsNormSq_nonneg _) (Finset.mem_univ i)
    have h2 : 0 ≤ defectSq (gramField (E := 𝔼 n) u y) :=
      Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _
    simp only [splitExcess]
    nlinarith [sq_nonneg r]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · have hpt : ∀ y, ENNReal.ofReal |⟪rgrad (E := 𝔼 n) (u i) y, rgrad (E := 𝔼 n) (u j) y⟫ -
        if i = j then 1 else 0| ≤ ENNReal.ofReal (1 / (2 * s)) * F y + ENNReal.ofReal (s / 2) := by
      intro y
      have h1 := abs_le_sq_div_add (⟪rgrad (E := 𝔼 n) (u i) y, rgrad (E := 𝔼 n) (u j) y⟫ -
        if i = j then 1 else 0) hs
      refine (ENNReal.ofReal_le_ofReal (h1.trans (add_le_add (mul_le_mul_of_nonneg_left
        (hentry y i j) (by positivity : (0 : ℝ) ≤ 1 / (2 * s))) le_rfl))).trans ?_
      exact (ENNReal.ofReal_add_le).trans (le_of_eq (by rw [ENNReal.ofReal_mul (by positivity)]))
    calc _ ≤ ∫⁻ y in B, (ENNReal.ofReal (1 / (2 * s)) * F y + ENNReal.ofReal (s / 2)) ∂μ :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (1 / (2 * s)) * ∫⁻ y in B, F y ∂μ + ENNReal.ofReal (s / 2) * μ B := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            setLIntegral_const]
      _ ≤ ENNReal.ofReal (1 / (2 * s)) * (ENNReal.ofReal η * μ B) +
            ENNReal.ofReal (s / 2) * μ B := by gcongr
      _ = ENNReal.ofReal (1 / (2 * s) * η + s / 2) * μ B := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← add_mul,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ = ENNReal.ofReal √η * μ B := by
          congr 2
          have := amgm_identity hs
          rwa [hsdef, Real.sq_sqrt hη.le] at this
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ∫⁻ y in B, ENNReal.ofReal ((2 * r) ^ 2) *
          ENNReal.ofReal (hsNormSq (rhess (𝔼 n) (u i) y)) ∂μ
        ≤ ∫⁻ y in B, ENNReal.ofReal 4 * F y ∂μ := by
          refine lintegral_mono fun y ↦ ?_
          rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (hhess y i)
      _ = ENNReal.ofReal 4 * ∫⁻ y in B, F y ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal 4 * (ENNReal.ofReal η * μ B) := by gcongr
      _ = ENNReal.ofReal (4 * η) * μ B := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]

end Bound

/-! ### The splitting map at scale `r ∈ [1/2, 1]` -/

/-- **Scale lemma** (the construction behind Theorem 16.17): for `1/2 ≤ r ≤ 1` and
`0 < δ ≤ spacesToMapsDelta n ε`, the hypotheses of Theorem 16.17 give `u` smooth and harmonic on
`B_{4r}(p)` with `|∇u_i| ≤ CP22 n` on `B_{2r}(p)` and clauses (iii), (iv) of Definition 16.14 on
`B_{2r}(p)` with constant `ε`. -/
theorem exists_map_of_pghEDist_lt (n : ℕ) {ε : ℝ} (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ)
    (hδε : δ ≤ spacesToMapsDelta n ε) {r : ℝ} (hr1 : 1 / 2 ≤ r) (hr2 : r ≤ 1)
    (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
    [CompleteSpace M] (μ : Measure M) (hμ : IsRiemannianVolume n M μ)
    (hRic : RicciGE n M (-(((n : ℝ) - 1) * δ))) (k : ℕ) (p : M) (Z : Type v) [MetricSpace Z]
    (hZl : IsLengthSpace Z) (z : Z)
    (h : pghEDist (EBall p δ⁻¹) (EBall (WithLp.toLp 2 (z, (0 : 𝔼 k))) δ⁻¹)
      (EBall.center p (inv_pos.2 hδ)) (EBall.center _ (inv_pos.2 hδ)) < ENNReal.ofReal δ) :
    ∃ u : Fin k → M → ℝ,
      (∀ i, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (u i) (eball p (ENNReal.ofReal (4 * r)))) ∧
      (∀ i, ∀ y ∈ eball p (ENNReal.ofReal (4 * r)), rlap (𝔼 n) (u i) y = 0) ∧
      (∀ i, ∀ y ∈ eball p (ENNReal.ofReal (2 * r)), ‖rgrad (E := 𝔼 n) (u i) y‖ ≤ CP22 n) ∧
      (∀ i j, ∫⁻ y in eball p (ENNReal.ofReal (2 * r)),
          ENNReal.ofReal |⟪rgrad (E := 𝔼 n) (u i) y, rgrad (E := 𝔼 n) (u j) y⟫ -
            if i = j then 1 else 0| ∂μ ≤
          ENNReal.ofReal ε * μ (eball p (ENNReal.ofReal (2 * r)))) ∧
      (∀ i, ENNReal.ofReal ((2 * r) ^ 2) * ∫⁻ y in eball p (ENNReal.ofReal (2 * r)),
          ENNReal.ofReal (hsNormSq (rhess (𝔼 n) (u i) y)) ∂μ ≤
          ENNReal.ofReal ε * μ (eball p (ENNReal.ofReal (2 * r)))) := by
  set η := spacesToMapsEta ε with hηdef
  have hη : 0 < η := spacesToMapsEta_pos hε
  set s := spacesToMapsParam n ε with hsdef
  have hs : 0 < s := spacesToMapsParam_pos n hε
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr0 : 0 < r := by linarith
  have hδs : δ * (16 * ((n : ℝ) + 1)) ≤ s := by
    have h16 : (0 : ℝ) < 16 * ((n : ℝ) + 1) := by positivity
    have := hδε
    rw [spacesToMapsDelta, ← hsdef, le_div_iff₀ h16] at this
    exact this
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨fun _ _ ↦ 0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0⟩
  -- the component of `p`
  set C : Opens M := componentOpens (𝔼 n) p with hCdef
  set p' : C := ⟨p, mem_componentOpens _ p⟩ with hp'
  set μC : Measure C := μ.comap Subtype.val with hμCdef
  have hμC : IsRiemannianVolume n C μC := isRiemannianVolume_comap C hμ
  have hR : 0 < δ⁻¹ := inv_pos.2 hδ
  -- transport of the hypothesis to `MetricOf C` and to `ℝᵏ × Z`
  have h1 : pghEDist (EBall p' δ⁻¹) (EBall (WithLp.toLp 2 (z, (0 : 𝔼 k))) δ⁻¹)
      (EBall.center p' hR) (EBall.center _ hR) < ENNReal.ofReal δ := by
    rw [← pghEDist_congr (componentEBallIsometry (𝔼 n) 𝓘(ℝ, 𝔼 n) p δ⁻¹)
      (IsometryEquiv.refl _)]
    exact h
  have h2 : pghEDist (EBall (toMetricOf p') δ⁻¹) (EBall (WithLp.toLp 2 ((0 : 𝔼 k), z)) δ⁻¹)
      (EBall.center _ hR) (EBall.center _ hR) < ENNReal.ofReal δ := by
    have e := pghEDist_congr (EBall.isometryEquiv (metricOfIsometryEquiv C)
      (a := toMetricOf p') (b := p') rfl δ⁻¹) (EBall.isometryEquiv (prodSwapEuclidean k Z)
      (a := WithLp.toLp 2 ((0 : 𝔼 k), z)) (b := WithLp.toLp 2 (z, (0 : 𝔼 k))) rfl δ⁻¹)
      (EBall.center (toMetricOf p') hR) (EBall.center (WithLp.toLp 2 ((0 : 𝔼 k), z)) hR)
    rw [← e]
    exact h1
  have hY : HasApproxSegments (WithLp 2 ((𝔼 k) × Z)) :=
    hasApproxSegments_of_normedSpace.withLp hZl.hasApproxSegments
  have hSR : s⁻¹ * r < δ⁻¹ := by
    have hδlt : δ < s := by nlinarith
    calc s⁻¹ * r ≤ s⁻¹ * 1 := by gcongr
      _ = s⁻¹ := mul_one _
      _ < δ⁻¹ := (inv_lt_inv₀ hs hδ).2 hδlt
  obtain ⟨f, hf⟩ := exists_isPointedApprox_of_pghEDist_lt hY hR hδ (by positivity) hSR h2
  have h8 : 8 * δ ≤ s * r := by nlinarith [hδ]
  have hf' := hf.mono h8
  -- curvature on `C`
  have hRicM : RicciGE n M (-(s / r ^ 2)) := by
    have hle : -(s / r ^ 2) ≤ -(((n : ℝ) - 1) * δ) := by
      have e4 : s ≤ s / r ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      nlinarith [hδ]
    exact fun x e w ↦ le_trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (hRic x e w)
  have hRicC : RicciGE n C (-(s / r ^ 2)) := ricciGE_restrict C hRicM
  -- the split frame
  obtain ⟨hs8, hsc, hΨ, hL⟩ := frameParams_of_le_εP22 (by norm_num) hs
    (spacesToMapsParam_le_succ n ε)
  obtain ⟨q₁, q₂, p₁, p₂, hF⟩ := exists_isSplitFrame_of_isPointedApprox hs hs8 hr0 hf'
  -- `n = 0`: a connected `0`-manifold is a point
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    have hfar := (hF.far_q ⟨0, hk⟩).1
    rw [eq_of_chartedSpace_zero p' (q₁ ⟨0, hk⟩), edist_self, ENNReal.toReal_zero] at hfar
    have : 0 < (√s)⁻¹ * r / 2 := by positivity
    linarith
  -- `n < k`: no split frame with `n + 1` directions
  by_cases hkn : k ≤ n
  swap
  · exfalso
    have hΨ0 : 0 ≤ 3 * splitErr s := by unfold splitErr; positivity
    exact false_of_isSplitFrame_succ hn hμC hr0 hs.le hsc hΨ0 hΨ hL hRicC
      (RicciGeometry.IsSplitFrame.castLE (m := n + 1) (by omega) hF)
  -- `1 ≤ k ≤ n`: Proposition 2.2 on `C`
  obtain ⟨w, hw1, hw2, hw3, hw4⟩ := exists_splitting_map_of_isPointedApprox hn hμC hk hkn hη hs
    (spacesToMapsParam_le n ε hkn) hr0 hRicC hf'
  obtain ⟨hg, hh⟩ := lintegral_gram_hess_of_splittingBound hη hw4
  -- transport to `M`
  set u : Fin k → M → ℝ := fun a ↦ extendOpens C (w a) with hudef
  have hwu : ∀ a, w a = fun y : C ↦ u a y := fun a ↦ (extendOpens_comp C (w a)).symm
  have hball : ∀ {ρ : ℝ} {y : M}, y ∈ eball p (ENNReal.ofReal ρ) →
      ∃ hyC : y ∈ C, (⟨y, hyC⟩ : C) ∈ eball p' (ENNReal.ofReal ρ) := by
    intro ρ y hy
    rw [← image_eball_component (𝔼 n) 𝓘(ℝ, 𝔼 n) p] at hy
    obtain ⟨yC, hyC, rfl⟩ := hy
    exact ⟨yC.2, hyC⟩
  have hsm4 : ∀ a, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (u a) (eball p (ENNReal.ofReal (4 * r))) := by
    intro a y hy
    obtain ⟨hyC, hyB⟩ := hball hy
    exact (contMDiffAt_extendOpens ((hw1 a).contMDiffAt (isOpen_eball.mem_nhds hyB))
      (x := ⟨y, hyC⟩)).contMDiffWithinAt
  have hB24 : eball p (ENNReal.ofReal (2 * r)) ⊆ eball p (ENNReal.ofReal (4 * r)) :=
    eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith))
  have hB24' : eball p' (ENNReal.ofReal (2 * r)) ⊆ eball p' (ENNReal.ofReal (4 * r)) :=
    eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith))
  have hmem4 : ∀ yC : C, yC ∈ eball p' (ENNReal.ofReal (2 * r)) → (yC : M) ∈ eball p (ENNReal.ofReal (4 * r)) :=
    fun yC hy ↦ hB24 hy
  have hdiff : ∀ a, ∀ yC : C, yC ∈ eball p' (ENNReal.ofReal (2 * r)) → MDiffAt (u a) (yC : M) :=
    fun a yC hy ↦ ((hsm4 a).contMDiffAt (isOpen_eball.mem_nhds (hmem4 yC hy))).mdifferentiableAt
      (by simp)
  have hvol : μC (eball p' (ENNReal.ofReal (2 * r))) = μ (eball p (ENNReal.ofReal (2 * r))) :=
    comap_eball_component (𝔼 n) 𝓘(ℝ, 𝔼 n) μ p _
  refine ⟨u, hsm4, fun a y hy ↦ ?_, fun a y hy ↦ ?_, fun i j ↦ ?_,
    fun i ↦ ?_⟩
  · obtain ⟨hyC, hyB⟩ := hball hy
    have := hw2 a ⟨y, hyC⟩ hyB
    rwa [hwu a, rlap_comp_subtypeVal isOpen_eball (hsm4 a) ⟨y, hyC⟩ hy] at this
  · obtain ⟨hyC, hyB⟩ := hball hy
    have := hw3 a ⟨y, hyC⟩ hyB
    rwa [hwu a, norm_rgrad_comp_subtypeVal' ⟨y, hyC⟩ (hdiff a ⟨y, hyC⟩ hyB)] at this
  · have h := hg i j
    rw [hvol] at h
    have e := setLIntegral_eball_component (n := n) μ p (ENNReal.ofReal (2 * r)) (fun y ↦
      ENNReal.ofReal |⟪rgrad (E := 𝔼 n) (u i) y, rgrad (E := 𝔼 n) (u j) y⟫ -
        if i = j then 1 else 0|)
    rw [← e]
    refine le_trans (le_of_eq ?_) (h.trans ?_)
    · refine setLIntegral_congr_fun isOpen_eball.measurableSet fun yC hy ↦ ?_
      rw [hwu i, hwu j, inner_rgrad_comp_subtypeVal yC (hdiff i yC hy) (hdiff j yC hy)]
    · gcongr
      exact (Real.sqrt_le_sqrt (min_le_left _ _)).trans (Real.sqrt_sq hε.le).le
  · have h := hh i
    rw [hvol] at h
    have e := setLIntegral_eball_component (n := n) μ p (ENNReal.ofReal (2 * r)) (fun y ↦
      ENNReal.ofReal (hsNormSq (rhess (𝔼 n) (u i) y)))
    rw [← e]
    refine le_trans (le_of_eq ?_) (h.trans ?_)
    · congr 1
      refine setLIntegral_congr_fun isOpen_eball.measurableSet fun yC hy ↦ ?_
      rw [hwu i, hsNormSq_rhess_comp_subtypeVal isOpen_eball (hsm4 i) yC (hmem4 yC hy)]
    · gcongr
      have := min_le_right (ε ^ 2) (ε / 4)
      rw [← spacesToMapsEta, ← hηdef] at this
      linarith

/-! ### Theorem 16.17 without clause (ii) -/

/-- **Theorem 16.17, intermediate version** (lecture notes, p. 100): the notes' hypotheses
(`δ = δ(n, ε)` uniform in `k`, `M` complete and not necessarily connected, `Z` a complete length
space in any universe), and the notes' conclusion — a `(k, ε)`-splitting map on `B_1(p)`
(Definition 16.14) — **except clause (ii)**, which is replaced by
`|∇u_i| ≤ CP22 n` on `B_1(p)`. Not the target: see the module docstring. -/
theorem splitting_map_of_splitting_space_of_gradientBound (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, ∃ hδ : 0 < δ,
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
        [CompleteSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-(((n : ℝ) - 1) * δ)) →
        ∀ (k : ℕ) (p : M) (Z : Type v) [MetricSpace Z], CompleteSpace Z → IsLengthSpace Z →
        ∀ z : Z,
          pghEDist (EBall p δ⁻¹) (EBall (WithLp.toLp 2 (z, (0 : 𝔼 k))) δ⁻¹)
            (EBall.center p (inv_pos.2 hδ)) (EBall.center _ (inv_pos.2 hδ)) <
              ENNReal.ofReal δ →
          ∃ u : Fin k → M → ℝ,
            (∀ i, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (u i) (eball p (ENNReal.ofReal 1))) ∧
            (∀ i, ∀ y ∈ eball p (ENNReal.ofReal 1), rlap (𝔼 n) (u i) y = 0) ∧
            (∀ i, ∀ y ∈ eball p (ENNReal.ofReal 1), ‖rgrad (E := 𝔼 n) (u i) y‖ ≤ CP22 n) ∧
            (∀ i j, ∫⁻ y in eball p (ENNReal.ofReal 1),
                ENNReal.ofReal |⟪rgrad (E := 𝔼 n) (u i) y, rgrad (E := 𝔼 n) (u j) y⟫ -
                  if i = j then 1 else 0| ∂μ ≤
                ENNReal.ofReal ε * μ (eball p (ENNReal.ofReal 1))) ∧
            (∀ i, ENNReal.ofReal (1 ^ 2) * ∫⁻ y in eball p (ENNReal.ofReal 1),
                ENNReal.ofReal (hsNormSq (rhess (𝔼 n) (u i) y)) ∂μ ≤
                ENNReal.ofReal ε * μ (eball p (ENNReal.ofReal 1))) := by
  refine ⟨spacesToMapsDelta n ε, spacesToMapsDelta_pos n hε, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ μ hμ hRic k p Z _ _ hZl z h
  obtain ⟨u, h1, h2, h3, h4, h5⟩ := exists_map_of_pghEDist_lt n hε (spacesToMapsDelta_pos n hε)
    le_rfl (r := 1 / 2) le_rfl (by norm_num) M μ hμ hRic k p Z hZl z h
  have e1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  have hB : eball p (ENNReal.ofReal 1) ⊆ eball p (ENNReal.ofReal (4 * (1 / 2))) :=
    eball_subset_eball (ENNReal.ofReal_le_ofReal (by norm_num))
  rw [e1] at h3 h4 h5
  exact ⟨u, fun i ↦ (h1 i).mono hB, fun i y hy ↦ h2 i y (hB hy), h3, h4, h5⟩

end RicciGeometry
