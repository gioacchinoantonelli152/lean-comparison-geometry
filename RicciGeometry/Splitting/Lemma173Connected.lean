module

public import RicciGeometry.Splitting.Lemma172Connected

/-!
# Lemma 17.3 on a connected manifold, with an explicit error

Lecture notes, Lemma 17.3 (p. 108):
instead of Colding's Lemma 17.4 (Liouville measure on the unit tangent bundle), the gradient flow
of `f = a · ũ`, `a = (v - u(x)) / |v - u(x)|`, run for the time `T = |v - u(x)|` from a point
`z'` near `x` chosen by averaging (M-level route):

* along the flow line, `u(Φ_T z') - u(z') ≈ T a = v - u(x)`
  (`IntermediateCurvature.IsGradFlow.lintegral_flowGram_le`, volume preservation);
* the averaged cosine law for the pair `(x', z')` with `x' ∈ B_r(x)` gives
  `d(x', Φ_T z')² ≈ d(x', z')² + T² ≈ T²`, i.e. the flow line is almost a segment;
* the flow lines stay in `B̄_{15/2}(p) ⊆ B_8(p)` (escape bound, every `k`).

* **`exists_point_of_isSplittingMap_connected`**: `y = Φ_T z' ∈ B_8(p)` with
  `||u(x) - u(y)| - d(x, y)| ≤ 7 √ψ` and `|u(y) - v| ≤ 7 √ψ`,
  `ψ = pythErrC (pythConst m + 2 (m + 1)) m k j δ r`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

/-- `‖x‖ ≤ Σᵢ |xᵢ|` on `ℝᵏ`. -/
theorem norm_euclidean_le_sum_abs {k : ℕ} (x : 𝔼 k) : ‖x‖ ≤ ∑ i, |x i| := by
  rw [EuclideanSpace.norm_eq]
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i ↦ |x i|)
    (fun i _ ↦ abs_nonneg _)
  calc √(∑ i, ‖x i‖ ^ 2) ≤ √((∑ i, |x i|) ^ 2) := by
        refine Real.sqrt_le_sqrt (le_trans (le_of_eq ?_) h)
        simp [Real.norm_eq_abs]
    _ = ∑ i, |x i| := Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)

/-- The algebra of Lemma 17.3. -/
theorem lemma173_algebra {P X T τ r L dxy c : ℝ}
    (h1 : |P ^ 2 - X ^ 2 - 2 * T * c - T ^ 2| ≤ τ) (hc : |c| ≤ 2 * (L * r))
    (hX0 : 0 ≤ X) (hX : X ≤ 2 * r) (hP0 : 0 ≤ P) (hT0 : 0 ≤ T) (hT4 : T ≤ 4)
    (hdxy : |dxy - P| ≤ r) (hr4 : r ≤ 1 / 4) :
    |dxy - T| ≤ r + √(τ + r + 16 * (L * r)) := by
  have hPT : |P ^ 2 - T ^ 2| ≤ τ + r + 16 * (L * r) := by
    have e1 : |X ^ 2| ≤ r := by
      rw [abs_of_nonneg (sq_nonneg X)]; nlinarith
    have e2 : |2 * T * c| ≤ 16 * (L * r) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * T)]
      nlinarith [abs_nonneg c]
    calc |P ^ 2 - T ^ 2| = |(P ^ 2 - X ^ 2 - 2 * T * c - T ^ 2) + X ^ 2 + 2 * T * c| := by
          ring_nf
      _ ≤ |P ^ 2 - X ^ 2 - 2 * T * c - T ^ 2| + |X ^ 2| + |2 * T * c| := abs_add_three _ _ _
      _ ≤ τ + r + 16 * (L * r) := by linarith
  have h2 : |P - T| ≤ √(τ + r + 16 * (L * r)) := by
    have := abs_sqrt_sub_sqrt_le (sq_nonneg P) (sq_nonneg T)
    rw [Real.sqrt_sq hP0, Real.sqrt_sq hT0] at this
    exact this.trans (Real.sqrt_le_sqrt hPT)
  calc |dxy - T| = |(dxy - P) + (P - T)| := by ring_nf
    _ ≤ |dxy - P| + |P - T| := abs_add_le _ _
    _ ≤ r + √(τ + r + 16 * (L * r)) := add_le_add hdxy h2

/-- **The end of the proof of Lemma 17.3** (metric bookkeeping). -/
theorem lemma173_final {M : Type*} [EMetricSpace M] [ConnectedSpace M] {k : ℕ}
    {u : Fin k → M → ℝ} {f : M → ℝ} {x x' z' y : M} {v d : 𝔼 k} {T τ ψ L r δ : ℝ}
    (hd : d = v - WithLp.toLp 2 (fun i ↦ u i x)) (hT : T = ‖d‖) (hT4 : T ≤ 4)
    (hcos : |(edist x' y).toReal ^ 2 - (edist x' z').toReal ^ 2 - 2 * T * (f z' - f x') -
      T ^ 2| ≤ τ)
    (hH : ∑ b, |u b y - u b z' - d b| ≤ τ) (hx' : x' ∈ eball x (ENNReal.ofReal r))
    (hz' : z' ∈ eball x (ENNReal.ofReal r)) (hfx' : |f x' - f x| ≤ L * r)
    (hfz' : |f z' - f x| ≤ L * r) (hux : ∀ b, |u b z' - u b x| ≤ (1 + δ) * r)
    (hL : L = k * (1 + δ)) (hL0 : 0 ≤ L) (hτψ : τ + (1 + L) * r ≤ ψ) (hψ : ψ ≤ 1)
    (hτ0 : 0 ≤ τ) (hr : 0 ≤ r) (hr4 : r ≤ 1 / 4) :
    |‖(WithLp.toLp 2 (fun i ↦ u i x) : 𝔼 k) - WithLp.toLp 2 (fun i ↦ u i y)‖ -
        (edist x y).toReal| ≤ 7 * √ψ ∧
      ‖(WithLp.toLp 2 (fun i ↦ u i y) : 𝔼 k) - v‖ ≤ 7 * √ψ := by
  have hLre : (1 + L) * r = r + L * r := by ring
  have hLr0 : 0 ≤ L * r := mul_nonneg hL0 hr
  have hψ0 : 0 ≤ ψ := by linarith
  have hψs : ψ ≤ √ψ := by
    have hs1 : √ψ ≤ 1 := Real.sqrt_le_one.2 hψ
    have h1 := Real.mul_self_sqrt hψ0
    have h2 : √ψ * √ψ ≤ √ψ * 1 := mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg _)
    linarith
  have hT0 : 0 ≤ T := by rw [hT]; exact norm_nonneg _
  set Ux : 𝔼 k := WithLp.toLp 2 (fun i ↦ u i x) with hUx
  set Uy : 𝔼 k := WithLp.toLp 2 (fun i ↦ u i y) with hUy
  set Uz : 𝔼 k := WithLp.toLp 2 (fun i ↦ u i z') with hUz
  have e1 : ‖Uy - Uz - d‖ ≤ τ := (norm_euclidean_le_sum_abs _).trans hH
  have e2 : ‖Uz - Ux‖ ≤ L * r := by
    refine (norm_euclidean_le_sum_abs _).trans ?_
    calc ∑ b, |(Uz - Ux) b| = ∑ b, |u b z' - u b x| := rfl
      _ ≤ ∑ _b : Fin k, (1 + δ) * r := Finset.sum_le_sum fun b _ ↦ hux b
      _ = L * r := by simp [hL]; ring
  have hyv : ‖Uy - v‖ ≤ τ + L * r := by
    have : Uy - v = (Uy - Uz - d) + (Uz - Ux) := by rw [hd]; abel
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add e1 e2)
  have hxx' := toReal_edist_lt_of_mem_eball hx'
  have hxz' := toReal_edist_lt_of_mem_eball hz'
  have hX : (edist x' z').toReal ≤ 2 * r := by
    have t := toReal_edist_triangle x' x z'
    rw [edist_comm x' x] at t
    linarith
  have hc : |f z' - f x'| ≤ 2 * (L * r) := by
    have : f z' - f x' = (f z' - f x) - (f x' - f x) := by ring
    rw [this]
    exact (abs_sub _ _).trans (by linarith)
  have hdxy : |(edist x y).toReal - (edist x' y).toReal| ≤ r := by
    have h := abs_toReal_edist_sub_le x y x' y
    rw [edist_self, ENNReal.toReal_zero, add_zero, abs_sub_comm] at h
    exact h.trans hxx'.le
  have halg := lemma173_algebra (c := f z' - f x') hcos hc ENNReal.toReal_nonneg hX
    ENNReal.toReal_nonneg hT0 hT4 hdxy hr4
  have hsq : √(τ + r + 16 * (L * r)) ≤ 4 * √ψ := by
    have h1 : τ + r + 16 * (L * r) ≤ 4 ^ 2 * ψ := by linarith
    calc √(τ + r + 16 * (L * r)) ≤ √(4 ^ 2 * ψ) := Real.sqrt_le_sqrt h1
      _ = 4 * √ψ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hLr : τ + L * r + r ≤ ψ := by linarith
  refine ⟨?_, by linarith [hyv]⟩
  have hn1 : |‖Ux - Uy‖ - T| ≤ ‖Uy - v‖ := by
    rw [norm_sub_rev, hT]
    refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
    congr 1; rw [hd]; abel
  have t1 : |‖Ux - Uy‖ - (edist x y).toReal| ≤
      |‖Ux - Uy‖ - T| + |(edist x y).toReal - T| := by
    have := abs_sub (‖Ux - Uy‖ - T) ((edist x y).toReal - T)
    have e : ‖Ux - Uy‖ - T - ((edist x y).toReal - T) = ‖Ux - Uy‖ - (edist x y).toReal := by ring
    rwa [e] at this
  linarith [Real.sqrt_nonneg ψ, hn1.trans hyv]

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M] {μ : Measure M}

/-- **Lemma 17.3 on a connected manifold, explicit form** (the case `v ≠ u(x)`). -/
theorem exists_point_of_isSplittingMap_connected
    (hμ : IsRiemannianVolume (m + 1) M μ) (hRic : RicciGE (m + 1) M (m * (-1))) {k : ℕ}
    (hkn : k ≤ m + 1) {δ : ℝ} (hδ0 : 0 < δ) {p : M} {u : Fin k → M → ℝ}
    (hu : IsSplittingMap (m + 1) μ k δ 16 p u) {j : ℕ} {r : ℝ} (hr : 0 < r) (hr4 : r ≤ 1 / 4)
    (hjr : 2 ^ j * r = 18)
    (hAV : 48 * ((k : ℝ) * ((k : ℝ) * δ) + (k : ℝ) * (√δ / 16)) *
      doublingConst (m + 1) (-1) 32 ^ j < 1)
    (hψ : pythErrC (pythConst m + 2 * (m + 1)) m k j δ r ≤ 1)
    {x : M} (hx : x ∈ eball p (ENNReal.ofReal 2)) {v : 𝔼 k}
    (hv0 : v ≠ WithLp.toLp 2 (fun i ↦ u i x))
    (hv : ‖v - WithLp.toLp 2 (fun i ↦ u i x)‖ ≤ 4) :
    ∃ y ∈ eball p (ENNReal.ofReal 8),
      |‖(WithLp.toLp 2 (fun i ↦ u i x) : 𝔼 k) - WithLp.toLp 2 (fun i ↦ u i y)‖ -
        (edist x y).toReal| ≤ 7 * √(pythErrC (pythConst m + 2 * (m + 1)) m k j δ r) ∧
      ‖(WithLp.toLp 2 (fun i ↦ u i y) : 𝔼 k) - v‖ ≤
        7 * √(pythErrC (pythConst m + 2 * (m + 1)) m k j δ r) := by
  have := ChartedSpace.locallyCompactSpace (𝔼 (m + 1)) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set D := doublingConst (m + 1) (-1) 32 with hDdef
  have hD0 : 0 < D := doublingConst_pos _ _ _
  set E := (k : ℝ) * ((k : ℝ) * δ) + (k : ℝ) * (√δ / 16) with hEdef
  have hE0 : 0 ≤ E := by positivity
  set C := pythConst m with hCdef
  have hC0 : 0 ≤ C := pythConst_nonneg m
  set ψ := pythErrC (C + 2 * (m + 1)) m k j δ r with hψdef
  set L := (k : ℝ) * (1 + δ) with hLdef
  have hL : 0 ≤ L := by positivity
  -- volumes
  set B16 := eball p (ENNReal.ofReal 16) with hB16
  have hW0 : 0 < μ B16 := measure_eball_pos hμ p (by norm_num)
  have hWt : μ B16 ≠ ⊤ := ((measure_mono eball_subset_closedEBall).trans_lt
    (isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) p
      ENNReal.ofReal_ne_top).measure_lt_top).ne
  set W := (μ B16).toReal with hWdef
  have hW : 0 < W := ENNReal.toReal_pos hW0.ne' hWt
  have hWe : ENNReal.ofReal W = μ B16 := ENNReal.ofReal_toReal hWt
  set V := W / D ^ j with hVdef
  have hV : 0 < V := by positivity
  have hVball : ENNReal.ofReal V ≤ μ (eball x (ENNReal.ofReal r)) := by
    have hdbl := measure_eball_two_pow_mul_le μ x hD0.le (R := 32)
      (fun ρ hρ hρR ↦ measure_eball_two_mul_le_of_connected (by omega) (k := -1)
        (by norm_num) (by convert hRic using 1; push_cast; ring) hμ x hρ hρR) hr j
      (by rw [hjr]; norm_num)
    rw [hjr] at hdbl
    have hsub : B16 ⊆ eball x (ENNReal.ofReal 18) := by
      intro q hq
      have h1 := toReal_edist_lt_of_mem_eball hx
      have h2 := toReal_edist_lt_of_mem_eball hq
      have t := toReal_edist_triangle x p q
      rw [edist_comm x p] at t
      rw [mem_eball, edist_comm, ← ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace x q)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)
    have h1 : ENNReal.ofReal W ≤ ENNReal.ofReal (D ^ j) * μ (eball x (ENNReal.ofReal r)) := by
      rw [hWe]; exact (measure_mono hsub).trans hdbl
    have hDj : 0 < D ^ j := by positivity
    rw [hVdef, ENNReal.ofReal_div_of_pos hDj, ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hDj).ne'
      ENNReal.ofReal_ne_top, mul_comm]
    exact h1
  -- the direction and the cut-off
  set d : 𝔼 k := v - WithLp.toLp 2 (fun i ↦ u i x) with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 hv0
  set T := ‖d‖ with hTdef
  have hTpos : 0 < T := norm_pos_iff.2 hd0
  obtain ⟨ũ, hset⟩ := exists_qsSetup_of_lt (n := m + 1) (q := p) (K := 1 + δ)
    (by norm_num : (0 : ℝ) ≤ 31 / 2) (by norm_num : (31 / 2 : ℝ) < 16)
    (fun a ↦ (hu.smooth a)) (fun a y hy ↦ hu.harmonic a
      (eball_subset_eball (ENNReal.ofReal_le_ofReal (by norm_num)) hy))
    (fun a y hy ↦ hu.norm_rgrad_le a
      (eball_subset_eball (ENNReal.ofReal_le_ofReal (by norm_num)) hy))
  set f := qsPot ũ d with hfdef
  have hfsm : CMDiff ∞ f := contMDiff_qsPot hset.smooth d
  obtain ⟨Φ, hΦ⟩ := exists_isGradFlow (n := m + 1) hfsm (hasCompactSupport_qsPot hset.supp d)
  set U := eball p (ENNReal.ofReal (31 / 2)) with hUdef
  have hU : IsOpen U := isOpen_eball
  have harm : ∀ y ∈ U, rlap (𝔼 (m + 1)) f y = 0 := fun y hy ↦ hset.rlap_qsPot d hy
  have hũ : ∀ a, ∀ y ∈ U, ũ a y = u a y := fun a y hy ↦ (hset.eq a y hy).eq_of_nhds
  -- integral bounds
  have hsd := hu.lintegral_splitDefect1_le hδ0 (by norm_num : (0 : ℝ) < 16) zero_le_one
  have hU16 : U ⊆ B16 := eball_subset_eball (ENNReal.ofReal_le_ofReal (by norm_num))
  have h3 : ∫⁻ y in U, ENNReal.ofReal (splitDefect1 (n := m + 1) u 1 y) ∂μ ≤
      ENNReal.ofReal (E * W) := by
    refine (lintegral_mono_set hU16).trans (hsd.trans (le_of_eq ?_))
    rw [← hWe, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hEdef]; ring
  have hHm : Measurable (hessNormE (𝔼 (m + 1)) f) :=
    (continuous_hessNormE (hfsm.of_le (by simp))).measurable
  set A := 2 * E * W with hAdef
  have hA0 : 0 ≤ A := by positivity
  have hA : ∫⁻ y in U, (hessNormE (𝔼 (m + 1)) f y +
      ENNReal.ofReal |‖rgrad (E := 𝔼 (m + 1)) f y‖ ^ 2 - 1|) ∂μ ≤ ENNReal.ofReal A := by
    rw [lintegral_add_left hHm]
    have h1 := hset.lintegral_hessNormE_le (μ := μ) d one_pos isOpen_eball.measurableSet
      subset_rfl
    have h2 := hset.lintegral_gradDefect_le (μ := μ) hd0 zero_le_one isOpen_eball.measurableSet
      subset_rfl
    rw [inv_one, ENNReal.ofReal_one, one_mul] at h1
    calc _ ≤ ENNReal.ofReal (E * W) + ENNReal.ofReal (E * W) :=
          add_le_add (h1.trans h3) (h2.trans h3)
      _ = ENNReal.ofReal A := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), hAdef]; ring_nf
  have hAV' : 24 * A < V := by
    rw [hAdef, hVdef, lt_div_iff₀ (by positivity)]
    have : 48 * E * D ^ j * W < 1 * W := mul_lt_mul_of_pos_right hAV hW
    nlinarith
  -- the good part of `B_r(x)`
  have hT4 : T ≤ 4 := hv
  set K := closedEBall p (ENNReal.ofReal (15 / 2)) with hKdef
  have hKU : K ⊆ U := closedEBall_subset_eball_of_lt (by
    rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; norm_num)
  set G := flowStay Φ K T with hGdef
  have hGc : IsClosed G := isClosed_flowStay hΦ isClosed_closedEBall T
  set S₁ := eball x (ENNReal.ofReal r) with hS₁
  set S₂ := eball x (ENNReal.ofReal r) ∩ G with hS₂
  have hball : eball x (ENNReal.ofReal r) ⊆ eball p (ENNReal.ofReal (9 / 4)) := by
    intro y' hy'
    have : (edist x y').toReal ≤ r := (toReal_edist_lt_of_mem_eball hy').le
    exact mem_eball_of_mem_eball_of_toReal hx this (by linarith)
  have hgA : ∫⁻ y in K, ENNReal.ofReal |‖rgrad (E := 𝔼 (m + 1)) f y‖ ^ 2 - 1| ∂μ ≤
      ENNReal.ofReal A :=
    (lintegral_mono_set hKU).trans ((lintegral_mono fun y ↦ le_add_self).trans hA)
  have hVesc : T * A < (15 / 2 - 9 / 4 - T) / 2 * (V / 2) := by
    have e1 := mul_nonneg (sub_nonneg.2 hT4) hA0
    have e2 := mul_nonneg (sub_nonneg.2 hT4) hV.le
    nlinarith
  have hesc := measure_diff_flowStay_lt (n := m + 1) hμ hΦ hfsm hU harm hKU hTpos.le
    (by norm_num : (0 : ℝ) ≤ 9 / 4) (by linarith) isOpen_eball.measurableSet hball hgA hA0
    hVesc
  have hfin : μ (eball x (ENNReal.ofReal r)) ≠ ⊤ :=
    ((measure_mono eball_subset_closedEBall).trans_lt
      (isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) x
        ENNReal.ofReal_ne_top).measure_lt_top).ne
  have hS₂V : ENNReal.ofReal (V / 2) ≤ μ S₂ := by
    by_contra hcon
    push Not at hcon
    have h1 : μ (eball x (ENNReal.ofReal r)) ≤ μ S₂ + μ (eball x (ENNReal.ofReal r) \ G) :=
      measure_le_inter_add_sdiff _ _ _
    have h2 : μ S₂ + μ (eball x (ENNReal.ofReal r) \ G) <
        ENNReal.ofReal (V / 2) + ENNReal.ofReal (V / 2) := ENNReal.add_lt_add hcon hesc
    rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves] at h2
    exact absurd (hVball.trans h1) (not_le.2 h2)
  have hS₂m : MeasurableSet S₂ := isOpen_eball.measurableSet.inter hGc.measurableSet
  have hKR : K ⊆ eball p (ENNReal.ofReal (31 / 4)) := closedEBall_subset_eball_of_lt (by
    rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; norm_num)
  have hS₁R : S₁ ⊆ eball p (ENNReal.ofReal (31 / 4)) := hball.trans
    (eball_subset_eball (ENNReal.ofReal_le_ofReal (by norm_num)))
  have hS₂R : ∀ s ∈ Icc 0 T, Φ s '' S₂ ⊆ eball p (ENNReal.ofReal (31 / 4)) := by
    rintro s hs _ ⟨y, hy, rfl⟩
    exact hKR (hy.2 s hs)
  have hRU : eball p (ENNReal.ofReal (31 / 4)) ⊆ U :=
    eball_subset_eball (ENNReal.ofReal_le_ofReal (by norm_num))
  -- the combined error
  set H : M → ℝ≥0∞ := fun z ↦ ∑ b, ENNReal.ofReal |ũ b (Φ T z) - ũ b z - T * qsCoef d b|
    with hHdef
  set F : M → M → ℝ≥0∞ := fun x' z' ↦ cosLawErr f Φ T x' z' + H z' with hFdef
  have hHmeas : Measurable H := by
    refine Finset.measurable_sum _ fun b _ ↦ ENNReal.measurable_ofReal.comp ?_
    exact ((((hset.smooth b).continuous.comp (hΦ.contMDiff_apply T).continuous).sub
      (hset.smooth b).continuous).sub continuous_const).abs.measurable
  have hmeas : Measurable (uncurry F) := by
    have hd1 : Measurable fun q : M × M ↦ (edist q.1 (Φ T q.2)).toReal :=
      (measurable_edist.comp (measurable_fst.prodMk
        ((hΦ.contMDiff_apply T).continuous.measurable.comp measurable_snd))).ennreal_toReal
    have hd2 : Measurable fun q : M × M ↦ (edist q.1 q.2).toReal :=
      measurable_edist.ennreal_toReal
    have hf1 : Measurable fun q : M × M ↦ f q.2 := hfsm.continuous.measurable.comp measurable_snd
    have hf2 : Measurable fun q : M × M ↦ f q.1 := hfsm.continuous.measurable.comp measurable_fst
    have hc : Measurable fun q : M × M ↦ cosLawErr f Φ T q.1 q.2 := by
      unfold cosLawErr
      exact ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp ((((hd1.pow_const 2).sub (hd2.pow_const 2)).sub
          (measurable_const.mul (hf1.sub hf2))).sub measurable_const))
    exact hc.add (hHmeas.comp measurable_snd)
  have hcoef : ∀ a, |qsCoef d a| ≤ 1 := abs_qsCoef_le_one d
  have hH : ∫⁻ z in S₂, H z ∂μ ≤ ENNReal.ofReal (k * T * (E * W)) := by
    have hb : ∀ b : Fin k, ∫⁻ z in S₂, ENNReal.ofReal |ũ b (Φ T z) - ũ b z - T * qsCoef d b| ∂μ ≤
        ENNReal.ofReal (T * (E * W)) := by
      intro b
      refine (hΦ.lintegral_flowGram_le hμ hset.smooth rfl hcoef hU harm b hS₂m hKU hTpos.le
        fun τ hτ ↦ ?_).trans ?_
      · rintro _ ⟨y, hy, rfl⟩; exact hy.2 τ hτ
      · rw [ENNReal.ofReal_mul hTpos.le]
        gcongr
        exact (lintegral_mono_set hKU).trans
          ((hset.lintegral_gramColDefect_le b zero_le_one isOpen_eball.measurableSet
            subset_rfl).trans h3)
    calc ∫⁻ z in S₂, H z ∂μ = ∑ b, ∫⁻ z in S₂,
          ENNReal.ofReal |ũ b (Φ T z) - ũ b z - T * qsCoef d b| ∂μ := by
          rw [hHdef, lintegral_finsetSum]
          intro b _
          exact ENNReal.measurable_ofReal.comp ((((hset.smooth b).continuous.comp
            (hΦ.contMDiff_apply T).continuous).sub (hset.smooth b).continuous).sub
            continuous_const).abs.measurable
      _ ≤ ∑ _b : Fin k, ENNReal.ofReal (T * (E * W)) := Finset.sum_le_sum fun b _ ↦ hb b
      _ = ENNReal.ofReal (k * T * (E * W)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          ring_nf
  have hCS : ENNReal.ofReal (cosAvgConst m (-1) (31 / 4) T) ≤ ENNReal.ofReal C :=
    ENNReal.ofReal_le_ofReal (cosAvgConst_le_pythConst m hTpos.le (by linarith))
  set c₁ := C * A + k * T * (E * W) with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hFint : ∫⁻ q in S₁ ×ˢ S₂, F q.1 q.2 ∂(μ.prod μ) ≤ ENNReal.ofReal c₁ * (μ S₁ + μ S₂) := by
    have hcos := lintegral_cosLawErr_le_all hμ (κ := -1) (by norm_num) hRic hfsm hΦ hU harm
      (by norm_num) hTpos.le hRU isOpen_eball.measurableSet hS₂m hS₁R hS₂R
    have hJ : ∫⁻ y in eball p (ENNReal.ofReal (2 * (31 / 4))), (hessNormE (𝔼 (m + 1)) f y +
        ENNReal.ofReal |‖rgrad (E := 𝔼 (m + 1)) f y‖ ^ 2 - 1|) ∂μ ≤ ENNReal.ofReal A := by
      rw [show (2 : ℝ) * (31 / 4) = 31 / 2 by norm_num]; exact hA
    have hsplit : ∫⁻ q in S₁ ×ˢ S₂, F q.1 q.2 ∂(μ.prod μ) =
        ∫⁻ q in S₁ ×ˢ S₂, cosLawErr f Φ T q.1 q.2 ∂(μ.prod μ) +
          μ S₁ * ∫⁻ z in S₂, H z ∂μ := by
      rw [hFdef]
      simp only
      rw [lintegral_add_right (fun q : M × M ↦ cosLawErr f Φ T q.1 q.2)
          (g := fun q : M × M ↦ H q.2) (hHmeas.comp measurable_snd), ← Measure.prod_restrict,
        lintegral_prod (fun q : M × M ↦ H q.2) (hHmeas.comp measurable_snd).aemeasurable,
        Measure.prod_restrict]
      simp only [setLIntegral_const]
      rw [mul_comm]
    rw [hsplit]
    have hcos' : ∫⁻ q in S₁ ×ˢ S₂, cosLawErr f Φ T q.1 q.2 ∂(μ.prod μ) ≤
        ENNReal.ofReal (C * A) * (μ S₁ + μ S₂) := by
      refine hcos.trans ?_
      calc ENNReal.ofReal (cosAvgConst m (-1) (31 / 4) T) * (μ S₁ + μ S₂) *
            ∫⁻ y in eball p (ENNReal.ofReal (2 * (31 / 4))), (hessNormE (𝔼 (m + 1)) f y +
              ENNReal.ofReal |‖rgrad (E := 𝔼 (m + 1)) f y‖ ^ 2 - 1|) ∂μ
          ≤ ENNReal.ofReal (cosAvgConst m (-1) (31 / 4) T) * (μ S₁ + μ S₂) *
              ENNReal.ofReal A := by gcongr
        _ ≤ ENNReal.ofReal C * (μ S₁ + μ S₂) * ENNReal.ofReal A := by gcongr
        _ = ENNReal.ofReal (C * A) * (μ S₁ + μ S₂) := by rw [ENNReal.ofReal_mul hC0]; ring
    have hH' : μ S₁ * ∫⁻ z in S₂, H z ∂μ ≤ ENNReal.ofReal (k * T * (E * W)) * (μ S₁ + μ S₂) := by
      rw [mul_comm]
      exact mul_le_mul' hH le_self_add
    calc _ ≤ ENNReal.ofReal (C * A) * (μ S₁ + μ S₂) +
          ENNReal.ofReal (k * T * (E * W)) * (μ S₁ + μ S₂) := add_le_add hcos' hH'
      _ = ENNReal.ofReal c₁ * (μ S₁ + μ S₂) := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hfin₂ : μ S₂ ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
  obtain ⟨x', hx', z', hz', -, -, hE1, -⟩ := exists_good_triple_of_lintegral μ
    isOpen_eball.measurableSet hS₂m isOpen_eball.measurableSet hV (by linarith : 0 < V / 2) hV
    hVball hS₂V hVball hfin hfin₂ hfin hmeas hmeas hFint hFint
  set τ := 30 * c₁ / V with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hτe : 10 * ENNReal.ofReal c₁ * ENNReal.ofReal (1 / V + 1 / (V / 2)) =
      ENNReal.ofReal τ := by
    rw [show (10 : ℝ≥0∞) = ENNReal.ofReal 10 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hτ]; field_simp; ring
  rw [hτe] at hE1
  have hcosE : cosLawErr f Φ T x' z' ≤ ENNReal.ofReal τ := le_self_add.trans hE1
  have hHE : H z' ≤ ENNReal.ofReal τ := le_add_self.trans hE1
  unfold cosLawErr at hcosE
  have hcosE' := (ENNReal.ofReal_le_ofReal_iff hτ0).1 hcosE
  have hHE' : ∑ b, |ũ b (Φ T z') - ũ b z' - T * qsCoef d b| ≤ τ := by
    rw [hHdef] at hHE
    simp only at hHE
    rw [← ENNReal.ofReal_sum_of_nonneg fun b _ ↦ abs_nonneg _] at hHE
    exact (ENNReal.ofReal_le_ofReal_iff hτ0).1 hHE
  -- the error `τ` against `ψ`
  have hτψ : τ + (1 + L) * r ≤ ψ := by
    have hτ' : τ = 30 * (2 * C + k * T) * E * D ^ j := by
      rw [hτ, hc₁, hAdef, hVdef]; field_simp
    have hkT : (k : ℝ) * T ≤ (m + 1) * 4 := by
      have : (k : ℝ) ≤ m + 1 := by exact_mod_cast hkn
      exact mul_le_mul this hT4 hTpos.le (by positivity)
    have hDE : 0 ≤ E * D ^ j := by positivity
    have h30 : 30 * (2 * C + k * T) ≤ 60 * (C + 2 * (m + 1)) := by linarith
    have h31 := mul_le_mul_of_nonneg_right h30 hDE
    have : τ ≤ 60 * (C + 2 * (m + 1)) * E * D ^ j := by
      calc τ = 30 * (2 * C + k * T) * (E * D ^ j) := by rw [hτ']; ring
        _ ≤ 60 * (C + 2 * (m + 1)) * (E * D ^ j) := h31
        _ = 60 * (C + 2 * (m + 1)) * E * D ^ j := by ring
    rw [hψdef]; unfold pythErrC
    rw [← hDdef, ← hEdef, ← hLdef]
    linarith
  have hLre : (1 + L) * r = r + L * r := by ring
  have hψ0 : 0 ≤ ψ := le_trans (by positivity) hτψ
  have hψs : ψ ≤ √ψ := by
    have hs1 : √ψ ≤ 1 := Real.sqrt_le_one.2 hψ
    have h1 := Real.mul_self_sqrt hψ0
    have h2 : √ψ * √ψ ≤ √ψ * 1 := mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg _)
    linarith
  -- the end point
  set y := Φ T z' with hy
  have hyK : y ∈ K := hz'.2 T ⟨hTpos.le, le_rfl⟩
  have hyU : y ∈ U := hKU hyK
  have hy8 : y ∈ eball p (ENNReal.ofReal 8) := closedEBall_subset_eball_of_lt (by
    rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; norm_num) hyK
  have hz'U : z' ∈ U := hRU (hS₁R hz'.1)
  have hxU : x ∈ U := hRU (hS₁R (mem_eball_self (ENNReal.ofReal_pos.2 hr)))
  refine ⟨y, hy8, ?_⟩
  -- the values of `u`
  have hlip : ∀ (g : M → ℝ) (B : ℝ), 0 ≤ B →
      (∀ q ∈ U, MDiffAt g q ∧ ‖rgrad (E := 𝔼 (m + 1)) g q‖ ≤ B) →
      ∀ y' ∈ eball x (ENNReal.ofReal r), |g y' - g x| ≤ B * r := by
    intro g B hB hg y' hy'
    have hd := toReal_edist_lt_of_mem_eball hy'
    refine (abs_sub_le_of_norm_rgrad_le (n := m + 1) fun q hq ↦ ?_).trans
      (mul_le_mul_of_nonneg_left hd.le hB)
    have hq' : (edist x q).toReal ≤ r := by
      have : edist x q ≤ edist x y' := by rw [edist_comm]; exact hq
      exact (ENNReal.toReal_mono (edist_ne_top_of_connectedSpace x y') this).trans hd.le
    exact hg q (mem_eball_of_mem_eball_of_toReal hx hq' (by linarith))
  have h16 : U ⊆ eball p (ENNReal.ofReal 16) := hU16
  have hgu : ∀ b, ∀ q ∈ U, MDiffAt (u b) q ∧ ‖rgrad (E := 𝔼 (m + 1)) (u b) q‖ ≤ 1 + δ :=
    fun b q hq ↦ ⟨((hu.smooth b).contMDiffAt (isOpen_eball.mem_nhds (h16 hq))).mdifferentiableAt
      (by simp), hu.norm_rgrad_le b (h16 hq)⟩
  have hgf : ∀ q ∈ U, MDiffAt f q ∧ ‖rgrad (E := 𝔼 (m + 1)) f q‖ ≤ L :=
    fun q hq ↦ ⟨(hfsm q).mdifferentiableAt (by simp), hset.norm_rgrad_qsPot_le_of_mem d hq⟩
  have hux : ∀ b, |u b z' - u b x| ≤ (1 + δ) * r := fun b ↦
    hlip (u b) (1 + δ) (by linarith) (hgu b) z' hz'.1
  have hfx' := hlip f L hL hgf x' hx'
  have hfz' := hlip f L hL hgf z' hz'.1
  have hH2 : ∑ b, |u b y - u b z' - d b| ≤ τ := by
    refine le_trans (le_of_eq ?_) hHE'
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hdb : T * qsCoef d b = d b := by
      have hT0 : T ≠ 0 := hTpos.ne'
      rw [qsCoef, ← hTdef]; field_simp
    rw [hũ b y hyU, hũ b z' hz'U, hdb]
  exact lemma173_final hd rfl hT4 hcosE' hH2 hx' hz'.1 hfx' hfz' hux hLdef hL hτψ hψ hτ0
    hr.le hr4

end RicciGeometry
