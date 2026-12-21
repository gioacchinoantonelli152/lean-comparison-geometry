module

public import RicciGeometry.Splitting.Lemma172Core
public import RicciGeometry.Splitting.Lemma172CosLaw
public import RicciGeometry.Analysis.Harnack

/-!
# Lemma 17.2: the almost Pythagorean bound from one gradient flow

Lecture notes, Lemma 17.2 (p. 102).

**`pythagoras_of_flow`**: on a complete connected Riemannian manifold of dimension `m + 1 ≥ 1`
with `Ric ≥ -m`, let `f` be smooth with compact support, harmonic with `|∇f| ≤ L` on
`B_{31/2}(p)` and `∫_{B_{31/2}(p)} (|∇²f| + ||∇f|² - 1|) ≤ A`. For `x, z, w ∈ B_2(p)` with
`f(w) - f(z) = S ≥ 0`, `|f(z) - f(x)| ≤ δ ≤ 1/2`, `|d(z, w) - S| ≤ δ`, and `r ∈ (0, 1/4]` such that
the three balls `B_r(x), B_r(z), B_r(w)` have volume `≥ V > 24 A`:

`|d(x,z)² + d(z,w)² - d(x,w)²| ≤ 200 √(30 C A / V + δ + (1 + L) r)`,
`C = cosAvgConst m (-1) (31/4) (9/2)`.

Proof: the flow lines of `f` from `B_r(z)` stay in `B̄_{15/2}(p)` up to time `S` except on a set
of measure `< V/2` (`measure_diff_flowStay_lt`); the averaged cosine law
(`lintegral_cosLawErr_le_all`, `R = 31/4`, integrals over `B_{31/2}(p)`) for
the pairs `(B_r(x), good part of B_r(z))` and `(B_r(w), good part of B_r(z))` and the selection
`exists_good_triple_of_lintegral` give `x', z', w'`; then `pythagoras_algebra`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

/-- The constant of the averaged cosine law at `R = 31/4`, `S = 9/2`, `κ = -1`. -/
def pythConst (m : ℕ) : ℝ := cosAvgConst m (-1) (31 / 4) (9 / 2)

theorem pythConst_nonneg (m : ℕ) : 0 ≤ pythConst m := by
  have := (segConst_pos m ((-1) * (31 / 4 : ℝ) ^ 2)).le
  unfold pythConst cosAvgConst
  positivity

theorem cosAvgConst_le_pythConst (m : ℕ) {S : ℝ} (hS : 0 ≤ S) (hS5 : S ≤ 9 / 2) :
    cosAvgConst m (-1) (31 / 4) S ≤ pythConst m := by
  have hc := (segConst_pos m ((-1) * (31 / 4 : ℝ) ^ 2)).le
  unfold pythConst cosAvgConst
  have h1 : 2 * (31 / 4 : ℝ) * S * (segConst m (-1 * (31 / 4) ^ 2) * (31 / 4)) ≤
      2 * (31 / 4) * (9 / 2) * (segConst m (-1 * (31 / 4) ^ 2) * (31 / 4)) := by
    gcongr
  nlinarith

section Metric

variable {M : Type u} [EMetricSpace M] [ConnectedSpace M]

omit [ConnectedSpace M] in
/-- A closed ball inside a larger open ball. -/
theorem closedEBall_subset_eball_of_lt {x : M} {a b : ℝ≥0∞} (h : a < b) :
    closedEBall x a ⊆ eball x b := fun y hy ↦ (show edist y x ≤ a from hy).trans_lt h

omit [ConnectedSpace M] in
theorem toReal_edist_lt_of_mem_eball {x y : M} {r : ℝ} (h : y ∈ eball x (ENNReal.ofReal r)) :
    (edist x y).toReal < r := by
  rw [edist_comm]; exact ENNReal.toReal_lt_of_lt_ofReal (mem_eball.1 h)

theorem abs_toReal_edist_sub_le (a b a' b' : M) :
    |(edist a' b').toReal - (edist a b).toReal| ≤
      (edist a a').toReal + (edist b b').toReal := by
  have t1 := toReal_edist_triangle a' a b'
  have t2 := toReal_edist_triangle a b b'
  have t3 := toReal_edist_triangle a a' b
  have t4 := toReal_edist_triangle a' b' b
  rw [edist_comm a' a] at t1
  rw [edist_comm b' b] at t4
  rw [abs_le]; constructor <;> linarith

theorem toReal_edist_lt_of_mem_eball₂ {p x z : M} {a b : ℝ}
    (hx : x ∈ eball p (ENNReal.ofReal a)) (hz : z ∈ eball p (ENNReal.ofReal b)) :
    (edist x z).toReal < a + b := by
  have t := toReal_edist_triangle x p z
  have h1 := toReal_edist_lt_of_mem_eball hx
  have h2 := toReal_edist_lt_of_mem_eball hz
  rw [edist_comm x p] at t
  linarith

theorem mem_eball_of_mem_eball_of_toReal {p x y : M} {a b c : ℝ}
    (hx : x ∈ eball p (ENNReal.ofReal a)) (hy : (edist x y).toReal ≤ b) (hc : a + b ≤ c) :
    y ∈ eball p (ENNReal.ofReal c) := by
  have t := toReal_edist_triangle p x y
  have h1 := toReal_edist_lt_of_mem_eball hx
  have h2 := ENNReal.toReal_nonneg (a := edist x y)
  have h3 := ENNReal.toReal_nonneg (a := edist p x)
  rw [mem_eball, edist_comm, ← ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace p y)]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)

end Metric

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M] {μ : Measure M}

/-- **The almost Pythagorean bound along one gradient flow** (core of Lemma 17.2). -/
theorem pythagoras_of_flow (hμ : IsRiemannianVolume (m + 1) M μ)
    (hRic : RicciGE (m + 1) M (m * (-1))) {f : M → ℝ} (hf : CMDiff ∞ f)
    (hfc : HasCompactSupport f) {p : M}
    (harm : ∀ y ∈ eball p (ENNReal.ofReal (31 / 2)), rlap (𝔼 (m + 1)) f y = 0) {L : ℝ}
    (hL : 0 ≤ L)
    (hgrad : ∀ y ∈ eball p (ENNReal.ofReal (31 / 2)), ‖rgrad (E := 𝔼 (m + 1)) f y‖ ≤ L)
    {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∫⁻ y in eball p (ENNReal.ofReal (31 / 2)), (hessNormE (𝔼 (m + 1)) f y +
        ENNReal.ofReal |‖rgrad (E := 𝔼 (m + 1)) f y‖ ^ 2 - 1|) ∂μ ≤ ENNReal.ofReal A)
    {x z w : M} (hx : x ∈ eball p (ENNReal.ofReal 2)) (hz : z ∈ eball p (ENNReal.ofReal 2))
    (hw : w ∈ eball p (ENNReal.ofReal 2)) {r V S δ : ℝ} (hr : 0 < r) (hr4 : r ≤ 1 / 4)
    (hV : 0 < V) (hVx : ENNReal.ofReal V ≤ μ (eball x (ENNReal.ofReal r)))
    (hVz : ENNReal.ofReal V ≤ μ (eball z (ENNReal.ofReal r)))
    (hVw : ENNReal.ofReal V ≤ μ (eball w (ENNReal.ofReal r))) (hAV : 24 * A < V)
    (hS0 : 0 ≤ S) (hfS : f w - f z = S) (hfδ : |f z - f x| ≤ δ)
    (hdS : |(edist z w).toReal - S| ≤ δ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hψ : 30 * pythConst m * A / V + δ + (1 + L) * r ≤ 1) :
    |(edist x z).toReal ^ 2 + (edist z w).toReal ^ 2 - (edist x w).toReal ^ 2| ≤
      200 * √(30 * pythConst m * A / V + δ + (1 + L) * r) := by
  have := ChartedSpace.locallyCompactSpace (𝔼 (m + 1)) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  obtain ⟨Φ, hΦ⟩ := exists_isGradFlow (n := m + 1) hf hfc
  set U := eball p (ENNReal.ofReal (31 / 2)) with hUdef
  have hU : IsOpen U := isOpen_eball
  -- distances
  have hzw4 : (edist z w).toReal < 4 := by
    have := toReal_edist_lt_of_mem_eball₂ hz hw; linarith
  have hS5 : S ≤ 9 / 2 := by linarith [(abs_le.1 hdS).1]
  set C := pythConst m with hCdef
  have hC0 : 0 ≤ C := pythConst_nonneg m
  -- the good part of `B_r(z)`
  set K := closedEBall p (ENNReal.ofReal (15 / 2)) with hKdef
  have hKU : K ⊆ U := closedEBall_subset_eball_of_lt (by
    rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; norm_num)
  set G := flowStay Φ K S with hGdef
  have hGc : IsClosed G := isClosed_flowStay hΦ isClosed_closedEBall S
  set S₁ := eball x (ENNReal.ofReal r) with hS₁
  set S₂ := eball z (ENNReal.ofReal r) ∩ G with hS₂
  set S₃ := eball w (ENNReal.ofReal r) with hS₃
  have hball : ∀ {y : M}, y ∈ eball p (ENNReal.ofReal 2) →
      eball y (ENNReal.ofReal r) ⊆ eball p (ENNReal.ofReal (9 / 4)) := by
    intro y hy y' hy'
    have : (edist y y').toReal ≤ r := (toReal_edist_lt_of_mem_eball hy').le
    exact mem_eball_of_mem_eball_of_toReal hy this (by linarith)
  have hgA : ∫⁻ y in K, ENNReal.ofReal |‖rgrad (E := 𝔼 (m + 1)) f y‖ ^ 2 - 1| ∂μ ≤
      ENNReal.ofReal A :=
    (lintegral_mono_set hKU).trans ((lintegral_mono fun y ↦ le_add_self).trans hA)
  have hVesc : S * A < (15 / 2 - 9 / 4 - S) / 2 * (V / 2) := by
    have e1 := mul_nonneg (sub_nonneg.2 hS5) hA0
    have e2 := mul_nonneg (sub_nonneg.2 hS5) hV.le
    nlinarith
  have hesc := measure_diff_flowStay_lt (n := m + 1) hμ hΦ hf hU harm hKU hS0
    (by norm_num : (0 : ℝ) ≤ 9 / 4) (by linarith) isOpen_eball.measurableSet (hball hz) hgA hA0
    hVesc
  have hfin : ∀ y : M, μ (eball y (ENNReal.ofReal r)) ≠ ⊤ := fun y ↦
    ((measure_mono eball_subset_closedEBall).trans_lt
      (isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) y
        ENNReal.ofReal_ne_top).measure_lt_top).ne
  have hS₂V : ENNReal.ofReal (V / 2) ≤ μ S₂ := by
    by_contra hcon
    push Not at hcon
    have h1 : μ (eball z (ENNReal.ofReal r)) ≤ μ S₂ + μ (eball z (ENNReal.ofReal r) \ G) :=
      measure_le_inter_add_sdiff _ _ _
    have h2 : μ S₂ + μ (eball z (ENNReal.ofReal r) \ G) <
        ENNReal.ofReal (V / 2) + ENNReal.ofReal (V / 2) := ENNReal.add_lt_add hcon hesc
    rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves] at h2
    exact absurd (hVz.trans h1) (not_le.2 h2)
  -- the averaged cosine laws
  have hRU : eball p (ENNReal.ofReal (31 / 4)) ⊆ U :=
    eball_subset_eball (ENNReal.ofReal_le_ofReal (by norm_num))
  have hS₁R : S₁ ⊆ eball p (ENNReal.ofReal (31 / 4)) := (hball hx).trans
    (eball_subset_eball (ENNReal.ofReal_le_ofReal (by norm_num)))
  have hS₃R : S₃ ⊆ eball p (ENNReal.ofReal (31 / 4)) := (hball hw).trans
    (eball_subset_eball (ENNReal.ofReal_le_ofReal (by norm_num)))
  have hKR : K ⊆ eball p (ENNReal.ofReal (31 / 4)) := closedEBall_subset_eball_of_lt (by
    rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; norm_num)
  have hS₂R : ∀ s ∈ Icc 0 S, Φ s '' S₂ ⊆ eball p (ENNReal.ofReal (31 / 4)) := by
    rintro s hs _ ⟨y, hy, rfl⟩
    exact hKR (hy.2 s hs)
  have hS₂m : MeasurableSet S₂ := isOpen_eball.measurableSet.inter hGc.measurableSet
  have hJ : ∫⁻ y in eball p (ENNReal.ofReal (2 * (31 / 4))), (hessNormE (𝔼 (m + 1)) f y +
      ENNReal.ofReal |‖rgrad (E := 𝔼 (m + 1)) f y‖ ^ 2 - 1|) ∂μ ≤ ENNReal.ofReal A := by
    rw [show (2 : ℝ) * (31 / 4) = 31 / 2 by norm_num]; exact hA
  have hCS : ENNReal.ofReal (cosAvgConst m (-1) (31 / 4) S) ≤ ENNReal.ofReal C :=
    ENNReal.ofReal_le_ofReal (cosAvgConst_le_pythConst m hS0 hS5)
  have hlaw : ∀ {T : Set M}, MeasurableSet T → T ⊆ eball p (ENNReal.ofReal (31 / 4)) →
      ∫⁻ q in T ×ˢ S₂, cosLawErr f Φ S q.1 q.2 ∂(μ.prod μ) ≤
        ENNReal.ofReal (C * A) * (μ T + μ S₂) := by
    intro T hT hTR
    refine (lintegral_cosLawErr_le_all hμ (κ := -1) (by norm_num) hRic hf hΦ hU harm
      (by norm_num) hS0 hRU hT hS₂m hTR hS₂R).trans ?_
    calc ENNReal.ofReal (cosAvgConst m (-1) (31 / 4) S) * (μ T + μ S₂) *
          ∫⁻ y in eball p (ENNReal.ofReal (2 * (31 / 4))), (hessNormE (𝔼 (m + 1)) f y +
            ENNReal.ofReal |‖rgrad (E := 𝔼 (m + 1)) f y‖ ^ 2 - 1|) ∂μ
        ≤ ENNReal.ofReal (cosAvgConst m (-1) (31 / 4) S) * (μ T + μ S₂) * ENNReal.ofReal A := by
          gcongr
      _ ≤ ENNReal.ofReal C * (μ T + μ S₂) * ENNReal.ofReal A := by gcongr
      _ = ENNReal.ofReal (C * A) * (μ T + μ S₂) := by rw [ENNReal.ofReal_mul hC0]; ring
  -- measurability of the error
  have hmeas : Measurable (uncurry (cosLawErr f Φ S)) := by
    have hd1 : Measurable fun q : M × M ↦ (edist q.1 (Φ S q.2)).toReal :=
      (measurable_edist.comp (measurable_fst.prodMk
        ((hΦ.contMDiff_apply S).continuous.measurable.comp measurable_snd))).ennreal_toReal
    have hd2 : Measurable fun q : M × M ↦ (edist q.1 q.2).toReal :=
      measurable_edist.ennreal_toReal
    have hf1 : Measurable fun q : M × M ↦ f q.2 := hf.continuous.measurable.comp measurable_snd
    have hf2 : Measurable fun q : M × M ↦ f q.1 := hf.continuous.measurable.comp measurable_fst
    unfold cosLawErr
    exact ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp ((((hd1.pow_const 2).sub (hd2.pow_const 2)).sub
        (measurable_const.mul (hf1.sub hf2))).sub measurable_const))
  obtain ⟨x', hx', z', hz', w', hw', hE1, hE2⟩ := exists_good_triple_of_lintegral μ
    isOpen_eball.measurableSet hS₂m isOpen_eball.measurableSet hV (by linarith : 0 < V / 2) hV
    hVx hS₂V hVw (hfin x) (ne_top_of_le_ne_top (hfin z) (measure_mono inter_subset_left))
    (hfin w) hmeas hmeas (hlaw isOpen_eball.measurableSet hS₁R)
    (hlaw isOpen_eball.measurableSet hS₃R)
  -- the error bound `τ`
  set τ := 30 * C * A / V with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hτe : 10 * ENNReal.ofReal (C * A) * ENNReal.ofReal (1 / V + 1 / (V / 2)) =
      ENNReal.ofReal τ := by
    rw [show (10 : ℝ≥0∞) = ENNReal.ofReal 10 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hτ]; field_simp; ring
  rw [hτe] at hE1 hE2
  unfold cosLawErr at hE1 hE2
  have hE1' := (ENNReal.ofReal_le_ofReal_iff hτ0).1 hE1
  have hE2' := (ENNReal.ofReal_le_ofReal_iff hτ0).1 hE2
  -- the values of `f`
  have hlip : ∀ {y y' : M}, y ∈ eball p (ENNReal.ofReal 2) → y' ∈ eball y (ENNReal.ofReal r) →
      |f y' - f y| ≤ L * r := by
    intro y y' hy hy'
    have hd := toReal_edist_lt_of_mem_eball hy'
    refine (abs_sub_le_of_norm_rgrad_le (n := m + 1) fun q hq ↦ ?_).trans
      (mul_le_mul_of_nonneg_left hd.le hL)
    have hq' : (edist y q).toReal ≤ r := by
      have : edist y q ≤ edist y y' := by rw [edist_comm]; exact hq
      exact (ENNReal.toReal_mono (edist_ne_top_of_connectedSpace y y') this).trans hd.le
    have hqU : q ∈ U := mem_eball_of_mem_eball_of_toReal hy hq' (by linarith)
    exact ⟨(hf q).mdifferentiableAt (by simp), hgrad q hqU⟩
  have ha := hlip hx hx'
  have hb := hlip hz hz'.1
  have hc := hlip hw hw'
  -- the distances
  have hxx' := toReal_edist_lt_of_mem_eball hx'
  have hzz' := toReal_edist_lt_of_mem_eball hz'.1
  have hww' := toReal_edist_lt_of_mem_eball hw'
  have hX := abs_toReal_edist_sub_le x z x' z'
  have hY := abs_toReal_edist_sub_le w z w' z'
  have hP : |(edist x' (Φ S z')).toReal - (edist x w).toReal| ≤
      2 * r + (edist w' (Φ S z')).toReal := by
    have t1 := toReal_edist_triangle x' w' (Φ S z')
    have t2 := toReal_edist_triangle x' (Φ S z') w'
    rw [edist_comm (Φ S z') w'] at t2
    have h3 := abs_toReal_edist_sub_le x w x' w'
    rw [abs_le] at h3 ⊢
    constructor <;> linarith [h3.1, h3.2]
  have hxz4 := toReal_edist_lt_of_mem_eball₂ hx hz
  have hxw4 := toReal_edist_lt_of_mem_eball₂ hx hw
  rw [edist_comm z w] at hdS hzw4 ⊢
  refine pythagoras_algebra (a := f x) (b := f z) (c := f w) (a' := f x') (b' := f z')
    (c' := f w') hE1' hE2' ha hb hc hfS hfδ hdS ?_ ?_ hP ENNReal.toReal_nonneg (by linarith)
    ENNReal.toReal_nonneg (by linarith) ENNReal.toReal_nonneg (by linarith)
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg hS0
    hS5 hr.le hr4 hL hδ hτ0 hψ
  · exact hX.trans (by linarith)
  · exact hY.trans (by linarith)

end RicciGeometry
