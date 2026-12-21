module

public import RicciGeometry.BV.PerimeterBallCalibration
public import RicciGeometry.BV.Invariance
public import RicciGeometry.BV.Lsc
public import RicciGeometry.BV.CoareaLipschitz
public import RicciGeometry.Comparison.PolarPerimeterPushforward

/-!
# Good radii and lower semicontinuity for perimeters of balls

Lecture notes, Theorem 8.5 (pp. 45--49).  For `M` modelled on `𝔼 (m + 1)`, complete and connected,
`μ` the Riemannian volume and `p ∈ M` with an orthonormal coordinate `L`:

* `measure_eball_sub_eq_lintegral_Ioc`: `μ(B_b) - μ(B_a) = ∫_{(a,b]} P_pol`;
* `exists_perimeter_eball_le_polar`: **good radii**.  If `P_pol ≤ K` on `(a, b)` then some
  `t ∈ (a, b)` has `P(B_t) ≤ K + ε` (Lipschitz coarea for the clamp of the distance function, no
  measurability of `t ↦ P(B_t)` is used);
* `perimeter_eball_le_liminf_of_tendsto`: lower semicontinuity (Definition 6.8, property (2)) for
  `B_{t_j} ↑ B_R`;
* `perimeter_eball_le_of_polar_le`: if `P_pol τ ≤ c g(τ)` for `τ ∈ (r, R)`, `g` continuous and
  `c < ∞`, then `P(B_R) ≤ c g(R)`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology Real

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace RicciGeometry

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M] {μ : Measure M}
  {p : M} {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))}

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] in
theorem distFn_lt_of_mem_eball_aux {x : M} {r : ℝ} {y : M}
    (hy : y ∈ eball x (ENNReal.ofReal r)) : distFn x y < r := by
  rw [mem_eball', ENNReal.lt_ofReal_iff_toReal_lt (edist_ne_top_of_connectedSpace x y)] at hy
  exact hy

/-- `μ(B_b) - μ(B_a) = ∫_{(a,b]} P_pol` for `0 ≤ a ≤ b` (truncated difference in `ℝ≥0∞`). -/
theorem measure_eball_sub_eq_lintegral_Ioc (hμ : IsRiemannianVolume (m + 1) M μ)
    (hL : IsOrthonormalCoord p L) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    μ (eball p (ENNReal.ofReal b)) - μ (eball p (ENNReal.ofReal a)) =
      ∫⁻ t in Ioc a b, polarPerimeter p L t := by
  rw [measure_eball_eq_lintegral_polarPerimeter hμ hL (ha.trans hab),
    measure_eball_eq_lintegral_polarPerimeter hμ hL ha, ← Ioc_union_Ioc_eq_Ioc ha hab,
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  refine ENNReal.add_sub_cancel_left ?_
  rw [← measure_eball_eq_lintegral_polarPerimeter hμ hL ha]
  exact measure_eball_ne_top_aux hμ p a

/-- **Good radii.** If `P_pol ≤ K < ∞` on `(a, b)` (`0 < a < b`) and `ε ≠ 0`, some `t ∈ (a, b)`
has `P(B_t(p)) ≤ K + ε`.  Proof: the Lipschitz coarea inequality for the clamp
`min (max ρ a) b` of the distance `ρ = d(p, ·)`, whose level sets are complements of closed balls
(`P(Eᶜ) = P(E)`, closed and open balls are a.e. equal), and `μ(a ≤ ρ ≤ b) = ∫_{(a,b]} P_pol`. -/
theorem exists_perimeter_eball_le_polar (hμ : IsRiemannianVolume (m + 1) M μ)
    (hL : IsOrthonormalCoord p L) {a b : ℝ} (ha : 0 < a) (hab : a < b) {K ε : ℝ≥0∞}
    (hK : K ≠ ⊤) (hε : ε ≠ 0) (hP : ∀ τ ∈ Ioo a b, polarPerimeter p L τ ≤ K) :
    ∃ t ∈ Ioo a b, perimeter (m + 1) μ (eball p (ENNReal.ofReal t)) ≤ K + ε := by
  classical
  set f : M → ℝ := fun x ↦ min (max (distFn p x) a) b with hf
  have hfL : LipschitzWith 1 f := ((lipschitzWith_distFn p).max_const a).min_const b
  have hlev := lintegral_perimeter_levelSets_le (n := m + 1) (μ := μ) (A := univ) hμ isOpen_univ
    (f := f) hfL.locallyLipschitz.locallyLipschitzOn
  have hset : ∀ t ∈ Ioo a b, {x | t < f x} = (closedEBall p (ENNReal.ofReal t))ᶜ := by
    intro t ht
    ext x
    simp only [mem_setOf_eq, mem_compl_iff, hf]
    constructor
    · intro h hx
      have h1 := distFn_le_of_mem_closedEBall (ha.trans ht.1).le hx
      rcases lt_min_iff.1 h with ⟨h2, -⟩
      rcases lt_max_iff.1 h2 with h3 | h3
      · linarith
      · linarith [ht.1]
    · intro h
      have : t < distFn p x := lt_of_not_ge fun h' ↦ h (mem_closedEBall_of_distFn_le h')
      exact lt_min_iff.2 ⟨lt_max_iff.2 (Or.inl this), ht.2⟩
  have hae : ∀ t : ℝ, 0 ≤ t → eball p (ENNReal.ofReal t) =ᵐ[μ] closedEBall p (ENNReal.ofReal t) :=
    fun t ht ↦ ae_eq_of_subset_of_measure_ge eball_subset_closedEBall
      (le_of_eq (measure_closedEBall_eq_measure_eball hμ p ht))
      Metric.isOpen_eball.measurableSet.nullMeasurableSet
      (by rw [measure_closedEBall_eq_measure_eball hμ p ht]; exact measure_eball_ne_top_aux hμ p t)
  have hQ : ∀ t ∈ Ioo a b, perimeterIn (m + 1) μ {x | t < f x} univ =
      perimeter (m + 1) μ (eball p (ENNReal.ofReal t)) := by
    intro t ht
    rw [hset t ht, perimeterIn_compl]
    unfold perimeter
    refine perimeterIn_congr_ae ?_
    rw [Measure.restrict_univ]
    exact (hae t (ha.trans ht.1).le).symm
  -- the energy of the clamp
  set S : Set M := {x | a ≤ distFn p x ∧ distFn p x ≤ b} with hS
  have hSm : MeasurableSet S :=
    ((isClosed_le continuous_const (continuous_distFn p)).inter
      (isClosed_le (continuous_distFn p) continuous_const)).measurableSet
  have hpt : ∀ x, ENNReal.ofReal ‖rgrad (E := 𝔼 (m + 1)) f x‖ ≤ S.indicator 1 x := by
    intro x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact ENNReal.ofReal_le_one.2 (by simpa using norm_rgrad_le_of_lipschitzWith hfL x)
    · rw [indicator_of_notMem hx]
      have h0 : rgrad (E := 𝔼 (m + 1)) f x = 0 := by
        have hx' : distFn p x < a ∨ b < distFn p x := by
          by_contra hc
          exact hx ⟨not_lt.1 fun h ↦ hc (Or.inl h), not_lt.1 fun h ↦ hc (Or.inr h)⟩
        rcases hx' with h | h
        · have hev : f =ᶠ[𝓝 x] fun _ ↦ a :=
            (show ∀ᶠ y in 𝓝 x, distFn p y < a from
              (isOpen_lt (continuous_distFn p) continuous_const).mem_nhds h).mono fun y hy ↦ by
              simp only [hf]
              rw [max_eq_right (le_of_lt hy), min_eq_left hab.le]
          rw [rgrad_congr (g := fun _ ↦ a) hev, rgrad_const]
        · have hev : f =ᶠ[𝓝 x] fun _ ↦ b :=
            (show ∀ᶠ y in 𝓝 x, b < distFn p y from
              (isOpen_lt continuous_const (continuous_distFn p)).mem_nhds h).mono fun y hy ↦ by
              simp only [hf]
              rw [max_eq_left (by linarith [hy] : a ≤ distFn p y), min_eq_right (le_of_lt hy)]
          rw [rgrad_congr (g := fun _ ↦ b) hev, rgrad_const]
      rw [h0]; simp
  have hSsub : S ⊆ closedEBall p (ENNReal.ofReal b) \ eball p (ENNReal.ofReal a) := fun x hx ↦
    ⟨mem_closedEBall_of_distFn_le hx.2, fun h ↦ absurd (distFn_lt_of_mem_eball_aux h) (not_lt.2 hx.1)⟩
  have hμS : μ S ≤ ∫⁻ t in Ioc a b, polarPerimeter p L t := by
    calc μ S ≤ μ (closedEBall p (ENNReal.ofReal b) \ eball p (ENNReal.ofReal a)) :=
          measure_mono hSsub
      _ = μ (closedEBall p (ENNReal.ofReal b)) - μ (eball p (ENNReal.ofReal a)) :=
          measure_sdiff (eball_subset_closedEBall.trans' (eball_subset_eball (ENNReal.ofReal_le_ofReal hab.le)))
            Metric.isOpen_eball.measurableSet.nullMeasurableSet (measure_eball_ne_top_aux hμ p a)
      _ = ∫⁻ t in Ioc a b, polarPerimeter p L t := by
          rw [measure_closedEBall_eq_measure_eball hμ p (ha.trans hab).le,
            measure_eball_sub_eq_lintegral_Ioc hμ hL ha.le hab.le]
  have hint : ∫⁻ t in Ioo a b, perimeter (m + 1) μ (eball p (ENNReal.ofReal t)) ≤
      K * ENNReal.ofReal (b - a) := by
    calc ∫⁻ t in Ioo a b, perimeter (m + 1) μ (eball p (ENNReal.ofReal t))
        = ∫⁻ t in Ioo a b, perimeterIn (m + 1) μ {x | t < f x} univ :=
          setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ (hQ t ht).symm
      _ ≤ ∫⁻ t, perimeterIn (m + 1) μ {x | t < f x} univ := setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ x in univ, ENNReal.ofReal ‖rgrad (E := 𝔼 (m + 1)) f x‖ ∂μ := hlev
      _ ≤ ∫⁻ x, S.indicator 1 x ∂μ := by
          rw [Measure.restrict_univ]; exact lintegral_mono hpt
      _ = μ S := lintegral_indicator_one hSm
      _ ≤ ∫⁻ t in Ioc a b, polarPerimeter p L t := hμS
      _ = ∫⁻ t in Ioo a b, polarPerimeter p L t := (setLIntegral_congr Ioo_ae_eq_Ioc).symm
      _ ≤ ∫⁻ t in Ioo a b, K := setLIntegral_mono' measurableSet_Ioo hP
      _ = K * ENNReal.ofReal (b - a) := by rw [setLIntegral_const, Real.volume_Ioo]
  by_contra hno
  push Not at hno
  have hlow : (K + ε) * ENNReal.ofReal (b - a) ≤
      ∫⁻ t in Ioo a b, perimeter (m + 1) μ (eball p (ENNReal.ofReal t)) := by
    calc (K + ε) * ENNReal.ofReal (b - a) = ∫⁻ t in Ioo a b, K + ε := by
          rw [setLIntegral_const, Real.volume_Ioo]
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioo fun t ht ↦ (hno t ht).le
  have hpos : ENNReal.ofReal (b - a) ≠ 0 := (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'
  have := (ENNReal.mul_le_mul_iff_left hpos ENNReal.ofReal_ne_top).1 (hlow.trans hint)
  exact absurd this (not_le.2 (ENNReal.lt_add_right hK hε))

/-- **Lower semicontinuity along increasing balls** (Definition 6.8, property (2)):
if `t_j ≤ R` and `t_j → R` then `P(B_R(p)) ≤ liminf P(B_{t_j}(p))`. -/
theorem perimeter_eball_le_liminf_of_tendsto (hμ : IsRiemannianVolume (m + 1) M μ) (p : M)
    {R : ℝ} {t : ℕ → ℝ} (htR : ∀ j, t j ≤ R) (hlim : Tendsto t atTop (𝓝 R)) :
    perimeter (m + 1) μ (eball p (ENNReal.ofReal R)) ≤
      liminf (fun j ↦ perimeter (m + 1) μ (eball p (ENNReal.ofReal (t j)))) atTop := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hmeas : ∀ s : ℝ, MeasurableSet (eball p (ENNReal.ofReal s)) := fun s ↦
    Metric.isOpen_eball.measurableSet
  refine tvOpen_le_liminf (n := m + 1) (μ := μ) (A := univ) isOpen_univ
    (F := fun j ↦ (eball p (ENNReal.ofReal (t j))).indicator (1 : M → ℝ))
    (f := (eball p (ENNReal.ofReal R)).indicator (1 : M → ℝ)) (fun j ↦ ?_) fun K _ hK ↦ ?_
  · exact (locallyIntegrable_const (1 : ℝ)).indicator (hmeas _)
  suffices key : Tendsto (fun j ↦ ∫⁻ x in K, ‖(eball p (ENNReal.ofReal (t j))).indicator (1 : M → ℝ) x -
      (eball p (ENNReal.ofReal R)).indicator (1 : M → ℝ) x‖ₑ ∂μ) atTop
      (𝓝 (∫⁻ x in K, (0 : ℝ≥0∞) ∂μ)) by simpa using key
  refine tendsto_lintegral_of_dominated_convergence' (μ := μ.restrict K) (bound := fun _ ↦ 1)
    (f := fun _ ↦ 0) (fun j ↦ ?_) (fun j ↦ ?_)
    (by simpa [lintegral_const, Measure.restrict_apply_univ] using hK.measure_lt_top.ne) ?_
  · exact (((measurable_one.indicator (hmeas _)).sub
      (measurable_one.indicator (hmeas _))).enorm).aemeasurable
  · refine Eventually.of_forall fun x ↦ ?_
    have hb : ‖(eball p (ENNReal.ofReal (t j))).indicator (1 : M → ℝ) x -
        (eball p (ENNReal.ofReal R)).indicator (1 : M → ℝ) x‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      by_cases h1 : x ∈ eball p (ENNReal.ofReal (t j)) <;>
        by_cases h2 : x ∈ eball p (ENNReal.ofReal R) <;> simp [h1, h2]
    show ‖_‖ₑ ≤ 1
    rw [← ofReal_norm_eq_enorm]
    exact (ENNReal.ofReal_le_ofReal hb).trans (by simp)
  · refine Eventually.of_forall fun x ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    by_cases hx : x ∈ eball p (ENNReal.ofReal R)
    · have hx' : edist x p < ENNReal.ofReal R := hx
      filter_upwards [(ENNReal.tendsto_ofReal hlim).eventually (lt_mem_nhds hx')] with j hj
      have h1 : x ∈ eball p (ENNReal.ofReal (t j)) := hj
      simp [h1, hx]
    · refine Eventually.of_forall fun j ↦ ?_
      have h1 : x ∉ eball p (ENNReal.ofReal (t j)) := fun h ↦
        hx (eball_subset_eball (ENNReal.ofReal_le_ofReal (htR j)) h)
      beta_reduce
      simp [h1, hx]

end RicciGeometry
