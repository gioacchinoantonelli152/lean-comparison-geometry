module

public import RicciGeometry.Splitting.Lemma172Flow
public import RicciGeometry.Splitting.SplittingMapBridge
public import RicciGeometry.Comparison.DoublingManifold

/-!
# Lemma 17.2 on a connected manifold, with an explicit error

Lecture notes, Lemma 17.2 (p. 102), every `k` (by the escape bound; no pointwise
bound `|∇(a·u)| ≤ 1 + δ` is needed). For a `(k, δ)`-splitting map `u` on `B_16(p)` of a complete
connected Riemannian manifold of dimension `m + 1 ≥ 1` with `Ric ≥ -m` (`= -(n - 1)`), the
direction `a = (u(w) - u(z)) / |u(w) - u(z)|` gives the function `f = a · ũ` (cut-off `ũ = u` on
`B_{31/2}(p)`, `exists_qsSetup_of_lt`), to which `pythagoras_of_flow` applies with
`L = k(1 + δ)`, `A = 2(k²δ + k√δ/16) Vol(B_16(p))` and `V = Vol(B_16(p)) / D^j`
(doubling, `r = 18 / 2^j`).

* `measure_eball_two_pow_mul_le` — iterated doubling;
* `pythErr` — the explicit error;
* **`pythagoras_of_isSplittingMap_connected`**.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

/-- Iterated doubling: `μ(B_{2^j r}(y)) ≤ D^j μ(B_r(y))` if doubling holds at all radii `≤ R` and
`2^j r ≤ 2R`. -/
theorem measure_eball_two_pow_mul_le {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (y : X) {D R : ℝ} (hD : 0 ≤ D)
    (h : ∀ ρ : ℝ, 0 < ρ → ρ ≤ R →
      μ (eball y (ENNReal.ofReal (2 * ρ))) ≤ ENNReal.ofReal D * μ (eball y (ENNReal.ofReal ρ)))
    {r : ℝ} (hr : 0 < r) :
    ∀ j : ℕ, 2 ^ j * r ≤ 2 * R →
      μ (eball y (ENNReal.ofReal (2 ^ j * r))) ≤ ENNReal.ofReal (D ^ j) *
        μ (eball y (ENNReal.ofReal r)) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hj' : 2 ^ j * r ≤ R := by rw [pow_succ] at hj; linarith
    have hj'' : 2 ^ j * r ≤ 2 * R := by
      have : 0 ≤ 2 ^ j * r := by positivity
      linarith
    calc μ (eball y (ENNReal.ofReal (2 ^ (j + 1) * r)))
        = μ (eball y (ENNReal.ofReal (2 * (2 ^ j * r)))) := by rw [pow_succ]; ring_nf
      _ ≤ ENNReal.ofReal D * μ (eball y (ENNReal.ofReal (2 ^ j * r))) :=
          h _ (by positivity) hj'
      _ ≤ ENNReal.ofReal D * (ENNReal.ofReal (D ^ j) * μ (eball y (ENNReal.ofReal r))) := by
          gcongr; exact ih hj''
      _ = ENNReal.ofReal (D ^ (j + 1)) * μ (eball y (ENNReal.ofReal r)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hD, pow_succ, mul_comm D]

/-- The explicit error of Lemmas 17.2 and 17.3 with a constant `C` (radius `r = 18 / 2^j` of the
averaging balls). -/
def pythErrC (C : ℝ) (m k j : ℕ) (δ r : ℝ) : ℝ :=
  60 * C * ((k : ℝ) * ((k : ℝ) * δ) + (k : ℝ) * (√δ / 16)) *
      doublingConst (m + 1) (-1) 32 ^ j + δ + (1 + (k : ℝ) * (1 + δ)) * r

/-- The explicit error of Lemma 17.2. -/
def pythErr (m k j : ℕ) (δ r : ℝ) : ℝ := pythErrC (pythConst m) m k j δ r

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M] {μ : Measure M}

/-- **Lemma 17.2 on a connected manifold, explicit form.** -/
theorem pythagoras_of_isSplittingMap_connected
    (hμ : IsRiemannianVolume (m + 1) M μ) (hRic : RicciGE (m + 1) M (m * (-1))) {k : ℕ}
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) {p : M} {u : Fin k → M → ℝ}
    (hu : IsSplittingMap (m + 1) μ k δ 16 p u) {j : ℕ} {r : ℝ} (hr : 0 < r) (hr4 : r ≤ 1 / 4)
    (hjr : 2 ^ j * r = 18)
    (hAV : 48 * ((k : ℝ) * ((k : ℝ) * δ) + (k : ℝ) * (√δ / 16)) *
      doublingConst (m + 1) (-1) 32 ^ j < 1)
    (hψ : pythErr m k j δ r ≤ 1)
    {x z w : M} (hx : x ∈ eball p (ENNReal.ofReal 2)) (hz : z ∈ eball p (ENNReal.ofReal 2))
    (hw : w ∈ eball p (ENNReal.ofReal 2))
    (hxz : ‖(WithLp.toLp 2 (fun i ↦ u i x) : 𝔼 k) - WithLp.toLp 2 (fun i ↦ u i z)‖ ≤ δ)
    (hzw : |‖(WithLp.toLp 2 (fun i ↦ u i z) : 𝔼 k) - WithLp.toLp 2 (fun i ↦ u i w)‖ -
      (edist z w).toReal| ≤ δ) :
    |(edist x z).toReal ^ 2 + (edist z w).toReal ^ 2 - (edist x w).toReal ^ 2| ≤
      200 * √(pythErr m k j δ r) := by
  have := ChartedSpace.locallyCompactSpace (𝔼 (m + 1)) M
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set D := doublingConst (m + 1) (-1) 32 with hDdef
  have hD0 : 0 < D := doublingConst_pos _ _ _
  set E := (k : ℝ) * ((k : ℝ) * δ) + (k : ℝ) * (√δ / 16) with hEdef
  have hE0 : 0 ≤ E := by positivity
  set C := pythConst m with hCdef
  have hC0 : 0 ≤ C := pythConst_nonneg m
  have hψ0 : δ ≤ pythErr m k j δ r := by
    unfold pythErr pythErrC
    rw [← hCdef, ← hEdef, ← hDdef]
    have : 0 ≤ 60 * C * E * D ^ j := by positivity
    have : 0 ≤ (1 + (k : ℝ) * (1 + δ)) * r := by positivity
    linarith
  -- the volume of `B_16(p)`
  set B16 := eball p (ENNReal.ofReal 16) with hB16
  have hW0 : 0 < μ B16 := measure_eball_pos hμ p (by norm_num)
  have hWt : μ B16 ≠ ⊤ := ((measure_mono eball_subset_closedEBall).trans_lt
    (isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) p
      ENNReal.ofReal_ne_top).measure_lt_top).ne
  set W := (μ B16).toReal with hWdef
  have hW : 0 < W := ENNReal.toReal_pos hW0.ne' hWt
  have hWe : ENNReal.ofReal W = μ B16 := ENNReal.ofReal_toReal hWt
  -- the trivial case `u(w) = u(z)`
  set d : 𝔼 k := WithLp.toLp 2 (fun i ↦ u i w) - WithLp.toLp 2 (fun i ↦ u i z) with hd
  have hxz4 := toReal_edist_lt_of_mem_eball₂ hx hz
  have hxw4 := toReal_edist_lt_of_mem_eball₂ hx hw
  have hzw4 := toReal_edist_lt_of_mem_eball₂ hz hw
  by_cases hd0 : d = 0
  · have hS : (edist z w).toReal ≤ δ := by
      have e : (WithLp.toLp 2 (fun i ↦ u i z) : 𝔼 k) - WithLp.toLp 2 (fun i ↦ u i w) = 0 := by
        rw [← neg_sub, ← hd, hd0, neg_zero]
      rw [e, norm_zero, zero_sub, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg] at hzw
      exact hzw
    have hX := abs_toReal_edist_sub_le x z x w
    rw [edist_self, ENNReal.toReal_zero, zero_add] at hX
    have h1 : |(edist x z).toReal ^ 2 - (edist x w).toReal ^ 2| ≤ 8 * δ := by
      have e : (edist x z).toReal ^ 2 - (edist x w).toReal ^ 2 =
          ((edist x z).toReal + (edist x w).toReal) * ((edist x z).toReal - (edist x w).toReal) :=
        by ring
      rw [e, abs_mul, abs_of_nonneg (by positivity), abs_sub_comm]
      have : (edist x z).toReal + (edist x w).toReal ≤ 8 := by linarith
      have hXS : |(edist x w).toReal - (edist x z).toReal| ≤ δ := by
        exact hX.trans hS
      have := mul_le_mul this hXS (abs_nonneg _) (by norm_num)
      linarith
    have h2 : (edist z w).toReal ^ 2 ≤ δ := by nlinarith [ENNReal.toReal_nonneg (a := edist z w)]
    have hsq : δ ≤ Real.sqrt δ := by
      rw [Real.le_sqrt hδ0.le hδ0.le]; nlinarith
    have t1 := abs_add_le ((edist x z).toReal ^ 2 - (edist x w).toReal ^ 2)
      ((edist z w).toReal ^ 2)
    have e3 : (edist x z).toReal ^ 2 - (edist x w).toReal ^ 2 + (edist z w).toReal ^ 2 =
        (edist x z).toReal ^ 2 + (edist z w).toReal ^ 2 - (edist x w).toReal ^ 2 := by ring
    rw [e3, abs_of_nonneg (sq_nonneg ((edist z w).toReal))] at t1
    have hmono : Real.sqrt δ ≤ Real.sqrt (pythErr m k j δ r) := Real.sqrt_le_sqrt hψ0
    linarith
  -- the cut-off and the direction
  obtain ⟨ũ, hset⟩ := exists_qsSetup_of_lt (n := m + 1) (q := p) (K := 1 + δ)
    (by norm_num : (0 : ℝ) ≤ 31 / 2) (by norm_num : (31 / 2 : ℝ) < 16)
    (fun a ↦ (hu.smooth a)) (fun a y hy ↦ hu.harmonic a
      (eball_subset_eball (ENNReal.ofReal_le_ofReal (by norm_num)) hy))
    (fun a y hy ↦ hu.norm_rgrad_le a
      (eball_subset_eball (ENNReal.ofReal_le_ofReal (by norm_num)) hy))
  set f := qsPot ũ d with hfdef
  set S := ‖d‖ with hSdef
  have hSpos : 0 < S := norm_pos_iff.2 hd0
  have hũ : ∀ a, ∀ y ∈ eball p (ENNReal.ofReal (31 / 2)), ũ a y = u a y := fun a y hy ↦
    (hset.eq a y hy).eq_of_nhds
  have hvec : ∀ y ∈ eball p (ENNReal.ofReal (31 / 2)), qsVec ũ y = qsVec u y := by
    intro y hy
    simp only [qsVec]
    congr 1
    funext a
    exact hũ a y hy
  have h2U : eball p (ENNReal.ofReal 2) ⊆ eball p (ENNReal.ofReal (31 / 2)) :=
    eball_subset_eball (ENNReal.ofReal_le_ofReal (by norm_num))
  have hfS : f w - f z = S := by
    have e := mul_qsPot_sub ũ d z w
    rw [hvec w (h2U hw), hvec z (h2U hz)] at e
    have e' : qsVec u w - qsVec u z = d := rfl
    rw [e', real_inner_self_eq_norm_sq] at e
    have : S * (f w - f z) = S * S := by rw [e]; ring
    exact mul_left_cancel₀ hSpos.ne' this
  have hfδ : |f z - f x| ≤ δ := by
    have e := mul_qsPot_sub ũ d x z
    rw [hvec z (h2U hz), hvec x (h2U hx)] at e
    have h1 := abs_real_inner_le_norm d (qsVec u z - qsVec u x)
    rw [← e, abs_mul, abs_of_nonneg (norm_nonneg _)] at h1
    have h2 : ‖qsVec u z - qsVec u x‖ ≤ δ := by
      rw [norm_sub_rev]; exact hxz
    have h3 : |f z - f x| ≤ ‖qsVec u z - qsVec u x‖ :=
      le_of_mul_le_mul_left h1 hSpos
    exact h3.trans h2
  have hdS : |(edist z w).toReal - S| ≤ δ := by
    rw [abs_sub_comm, hSdef, hd, norm_sub_rev]; exact hzw
  -- the integral bound
  have hsd := hu.lintegral_splitDefect1_le hδ0 (by norm_num : (0 : ℝ) < 16) zero_le_one
  have hU16 : eball p (ENNReal.ofReal (31 / 2)) ⊆ B16 :=
    eball_subset_eball (ENNReal.ofReal_le_ofReal (by norm_num))
  have hfsm : CMDiff ∞ f := contMDiff_qsPot hset.smooth d
  have hHm : Measurable (hessNormE (𝔼 (m + 1)) f) :=
    (continuous_hessNormE (hfsm.of_le (by simp))).measurable
  set A := 2 * E * W with hAdef
  have hA : ∫⁻ y in eball p (ENNReal.ofReal (31 / 2)), (hessNormE (𝔼 (m + 1)) f y +
      ENNReal.ofReal |‖rgrad (E := 𝔼 (m + 1)) f y‖ ^ 2 - 1|) ∂μ ≤ ENNReal.ofReal A := by
    rw [lintegral_add_left hHm]
    have h1 := hset.lintegral_hessNormE_le (μ := μ) d one_pos isOpen_eball.measurableSet
      subset_rfl
    have h2 := hset.lintegral_gradDefect_le (μ := μ) hd0 zero_le_one isOpen_eball.measurableSet
      subset_rfl
    have h3 : ∫⁻ y in eball p (ENNReal.ofReal (31 / 2)),
        ENNReal.ofReal (splitDefect1 (n := m + 1) u 1 y) ∂μ ≤ ENNReal.ofReal E * μ B16 := by
      refine (lintegral_mono_set hU16).trans (hsd.trans (le_of_eq ?_))
      congr 2
      rw [hEdef]; ring
    have h2' : ∫⁻ y in eball p (ENNReal.ofReal (31 / 2)),
        ENNReal.ofReal |‖rgrad (E := 𝔼 (m + 1)) f y‖ ^ 2 - 1| ∂μ ≤
        ∫⁻ y in eball p (ENNReal.ofReal (31 / 2)),
          ENNReal.ofReal (splitDefect1 (n := m + 1) u 1 y) ∂μ := by
      refine le_trans (le_of_eq ?_) h2
      rfl
    rw [inv_one, ENNReal.ofReal_one, one_mul] at h1
    calc _ ≤ ENNReal.ofReal E * μ B16 + ENNReal.ofReal E * μ B16 :=
          add_le_add (h1.trans h3) (h2'.trans h3)
      _ = ENNReal.ofReal A := by
          rw [← hWe, ← ENNReal.ofReal_mul hE0, ← ENNReal.ofReal_add (by positivity)
            (by positivity), hAdef]
          ring_nf
  -- the volume bound
  set V := W / D ^ j with hVdef
  have hV : 0 < V := by positivity
  have hVball : ∀ y ∈ eball p (ENNReal.ofReal 2),
      ENNReal.ofReal V ≤ μ (eball y (ENNReal.ofReal r)) := by
    intro y hy
    have hdbl := measure_eball_two_pow_mul_le μ y hD0.le (R := 32)
      (fun ρ hρ hρR ↦ measure_eball_two_mul_le_of_connected (by omega) (k := -1)
        (by norm_num) (by convert hRic using 1; push_cast; ring) hμ y hρ hρR) hr j
      (by rw [hjr]; norm_num)
    rw [hjr] at hdbl
    have hsub : B16 ⊆ eball y (ENNReal.ofReal 18) := by
      intro q hq
      have h1 := toReal_edist_lt_of_mem_eball hy
      have h2 := toReal_edist_lt_of_mem_eball hq
      have t := toReal_edist_triangle y p q
      rw [edist_comm y p] at t
      rw [mem_eball, edist_comm, ← ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace y q)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)
    have h1 : ENNReal.ofReal W ≤ ENNReal.ofReal (D ^ j) * μ (eball y (ENNReal.ofReal r)) := by
      rw [hWe]; exact (measure_mono hsub).trans hdbl
    have hDj : 0 < D ^ j := by positivity
    rw [hVdef, ENNReal.ofReal_div_of_pos hDj, ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hDj).ne'
      ENNReal.ofReal_ne_top, mul_comm]
    exact h1
  have hAV' : 24 * A < V := by
    rw [hAdef, hVdef, lt_div_iff₀ (by positivity)]
    have : 48 * E * D ^ j * W < 1 * W := mul_lt_mul_of_pos_right hAV hW
    nlinarith
  have hτ : 30 * pythConst m * A / V = 60 * C * E * D ^ j := by
    rw [hAdef, hVdef, ← hCdef]; field_simp; ring
  have hψ' : 30 * pythConst m * A / V + δ + (1 + (k : ℝ) * (1 + δ)) * r = pythErr m k j δ r := by
    rw [hτ]; unfold pythErr pythErrC; rw [← hCdef, ← hEdef]
  have hmain := pythagoras_of_flow hμ hRic hfsm (hasCompactSupport_qsPot hset.supp d)
    (fun y hy ↦ hset.rlap_qsPot d hy) (L := k * (1 + δ)) (by positivity)
    (fun y hy ↦ hset.norm_rgrad_qsPot_le_of_mem d hy) (by positivity) hA hx hz hw hr hr4 hV
    (hVball x hx) (hVball z hz) (hVball w hw) hAV' hSpos.le hfS hfδ hdS hδ0.le hδ1
    (by rw [hψ']; exact hψ)
  rwa [hψ'] at hmain

end RicciGeometry
