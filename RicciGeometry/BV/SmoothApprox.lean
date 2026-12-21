module

public import RicciGeometry.BV.DualityEq
public import RicciGeometry.BV.CutoffLeibniz
public import RicciGeometry.BV.SmoothLevel
public import RicciGeometry.BV.WeakStar
public import RicciGeometry.BV.Lsc

/-!
# Further property (1): approximation by smooth bounded sets

* `exists_smoothBoundedSet_close`: for `E` of finite perimeter and `δ > 0` there is a smooth bounded
  set `F` of finite perimeter with `‖χ_F − χ_E‖₁ ≤ δ` and `P(F) ≤ P(E) + δ`.  (Bounded truncation
  `η_R χ_E`, global strict smooth approximation with support control, level selection.)
* `exists_smoothBounded_approx`: there are smooth bounded sets `F k` of finite
  perimeter with `χ_{F k} → χ_E` in `L¹_loc(M)` (indeed in `L¹(M)`) and `P(F k) → P(E)`.
* `exists_smoothBounded_approx_weakStar` (complete corollary): moreover
  `|Dχ_{F k}| ⇀* |Dχ_E|` against every continuous compactly supported test function.

Reading: `M` is connected (stated explicitly); `HasFinitePerimeter`
includes `μ E < ⊤` and measurability (Definition 6.9).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Topology
open scoped Manifold ContDiff ENNReal NNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {μ : Measure M}

omit [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M] in
/-- Points outside `eball p (2R+1)` have distance `≥ 1` from `eball p (2R)`. -/
theorem one_le_edist_of_notMem_eball {p x : M} {R : ℝ} (hR : 0 < R)
    (hx : x ∉ Metric.eball p (ENNReal.ofReal (2 * R + 1))) :
    ∀ y ∈ Metric.eball p (ENNReal.ofReal (2 * R)), 1 ≤ edist x y := by
  intro y hy
  by_contra hlt
  rw [not_le] at hlt
  have h1 : ENNReal.ofReal (2 * R + 1) ≤ edist x p := by simpa [Metric.mem_eball] using hx
  have h2 : edist y p < ENNReal.ofReal (2 * R) := hy
  have h3 : edist x p < ENNReal.ofReal (2 * R + 1) := by
    calc edist x p ≤ edist x y + edist y p := edist_triangle _ _ _
      _ < 1 + ENNReal.ofReal (2 * R) := ENNReal.add_lt_add hlt h2
      _ = ENNReal.ofReal (2 * R + 1) := by
        rw [ENNReal.ofReal_add (by linarith) zero_le_one, add_comm]; simp
  exact absurd h1 (not_le.2 h3)

/-- **One step of the approximation.**  For `E` of finite perimeter and `δ > 0` there is a smooth
bounded set `F` of finite perimeter with `‖χ_F − χ_E‖₁ ≤ δ` and `P(F) ≤ P(E) + δ`. -/
theorem exists_smoothBoundedSet_close (hμ : IsRiemannianVolume n M μ) {E : Set M}
    (hE : HasFinitePerimeter n μ E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Set M, IsSmoothBoundedSet n F ∧ HasFinitePerimeter n μ F ∧
      ∫⁻ x, ‖F.indicator (1 : M → ℝ) x - E.indicator (1 : M → ℝ) x‖ₑ ∂μ ≤ ENNReal.ofReal δ ∧
      perimeter n μ F ≤ perimeter n μ E + ENNReal.ofReal δ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  obtain ⟨hEm, hEμ, hEP⟩ := hasFinitePerimeter_iff.1 hE
  obtain ⟨p⟩ : Nonempty M := inferInstance
  set P : ℝ := (perimeter n μ E).toReal with hPdef
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  have hPE : perimeter n μ E = ENNReal.ofReal P := (ENNReal.ofReal_toReal hEP.ne).symm
  set m : ℝ := (μ E).toReal with hmdef
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hmE : μ E = ENNReal.ofReal m := (ENNReal.ofReal_toReal hEμ.ne).symm
  set η : ℝ := δ / 4 with hη
  have hη0 : 0 < η := by positivity
  set θ : ℝ := min (1 / 2) (3 * δ / (4 * (P + δ))) with hθ
  have hPδ : 0 < P + δ := by linarith
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hθP : θ * (P + δ) ≤ 3 * δ / 4 := by
    calc θ * (P + δ) ≤ (3 * δ / (4 * (P + δ))) * (P + δ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hPδ.le
      _ = 3 * δ / 4 := by field_simp
  have hbound : (1 / (1 - θ)) * (P + η) ≤ P + δ := by
    rw [one_div, inv_mul_le_iff₀ (by linarith)]
    nlinarith
  set c : ℝ := δ * θ / 4 with hc
  have hc0 : 0 < c := by positivity
  -- strict approximation of the indicator (for the truncation estimate)
  have hχ : LocallyIntegrable (E.indicator (1 : M → ℝ)) μ :=
    (locallyIntegrable_const (1 : ℝ)).indicator hEm
  obtain ⟨v, hvs, hvL1, hvgr⟩ := exists_smooth_strict_approx hμ hχ
  have hvper : limsup (fun k ↦ ∫⁻ x, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (v k) x‖ ∂μ) atTop ≤
      perimeter n μ E := hvgr.limsup_eq.le
  -- choice of R
  have hev1 : ∀ᶠ R : ℝ in atTop, ∫⁻ x, ‖truncCutoff p R x * E.indicator (1 : M → ℝ) x -
      E.indicator (1 : M → ℝ) x‖ₑ ∂μ < ENNReal.ofReal c :=
    (tendsto_lintegral_truncCutoff_indicator hEm hEμ p).eventually_lt_const
      (by simpa using ENNReal.ofReal_pos.2 hc0)
  obtain ⟨R, hR1, hR0, hR2⟩ := (hev1.and ((eventually_gt_atTop (0 : ℝ)).and
    (eventually_ge_atTop (2 * m / η)))).exists
  have hRm : R⁻¹ * m ≤ η / 2 := by
    rw [inv_mul_le_iff₀ hR0]
    have : 2 * m ≤ R * η := by rwa [div_le_iff₀ hη0] at hR2
    linarith
  set g : M → ℝ := fun x ↦ truncCutoff p R x * E.indicator (1 : M → ℝ) x with hg
  have hgm : Measurable g := (measurable_truncCutoff p R).mul (measurable_one.indicator hEm)
  have hint : Integrable (E.indicator (1 : M → ℝ)) μ :=
    (integrable_indicator_iff hEm).2 (integrableOn_const hEμ.ne)
  have hgint : Integrable g μ :=
    hint.bdd_mul (measurable_truncCutoff p R).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (truncCutoff_nonneg p R x)]
        exact truncCutoff_le_one p R x)
  have hgz : ∀ y ∉ Metric.eball p (ENNReal.ofReal (2 * R)), g y = 0 := fun y hy ↦ by
    simp [hg, truncCutoff_eq_zero hR0 hy]
  have hgL : tvOpen n μ g univ ≤ ENNReal.ofReal (P + η / 2) := by
    have h := tvOpen_truncCutoff_indicator_le_of_approx hμ hEm hEμ p hR0 hvs hvL1 hvper
    refine h.trans ?_
    rw [hPE, hmE, ← ENNReal.ofReal_mul (inv_nonneg.2 hR0.le), ← ENNReal.ofReal_add hP0
      (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨w, hws, hwL1, hwgr, hwsup⟩ := exists_smooth_strict_approx_of_support hμ hgint.locallyIntegrable
  have hw1 : ∀ᶠ k in atTop, ∫⁻ x, ‖w k x - g x‖ₑ ∂μ < ENNReal.ofReal c :=
    hwL1.eventually_lt_const (by simpa using ENNReal.ofReal_pos.2 hc0)
  have hw2 : ∀ᶠ k in atTop, ∫⁻ x, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (w k) x‖ ∂μ <
      ENNReal.ofReal (P + η) :=
    hwgr.eventually_lt_const (lt_of_le_of_lt hgL (ENNReal.ofReal_lt_ofReal_iff'.2
      ⟨by linarith, by linarith⟩))
  obtain ⟨k, hk1, hk2⟩ := (hw1.and hw2).exists
  have hsupp : ∀ x, x ∉ Metric.eball p (ENNReal.ofReal (2 * R + 1)) → w k x = 0 := fun x hx ↦
    hwsup _ hgz k x (one_le_edist_of_notMem_eball hR0 hx)
  have hεw : ∫⁻ x, ‖w k x - E.indicator (1 : M → ℝ) x‖ₑ ∂μ ≤ ENNReal.ofReal (δ * θ / 2) := by
    have hwc : Measurable (w k) := (hws k).continuous.measurable
    calc ∫⁻ x, ‖w k x - E.indicator (1 : M → ℝ) x‖ₑ ∂μ
        ≤ ∫⁻ x, (‖w k x - g x‖ₑ + ‖g x - E.indicator (1 : M → ℝ) x‖ₑ) ∂μ :=
          lintegral_mono fun x ↦ by
            simpa [edist_eq_enorm_sub] using edist_triangle (w k x) (g x) (E.indicator 1 x)
      _ = ∫⁻ x, ‖w k x - g x‖ₑ ∂μ + ∫⁻ x, ‖g x - E.indicator (1 : M → ℝ) x‖ₑ ∂μ :=
          lintegral_add_left (((hwc.sub hgm)).enorm) _
      _ ≤ ENNReal.ofReal c + ENNReal.ofReal c := add_le_add hk1.le hR1.le
      _ = ENNReal.ofReal (δ * θ / 2) := by
          rw [← ENNReal.ofReal_add hc0.le hc0.le]; congr 1; rw [hc]; ring
  obtain ⟨t, -, hreg, hsm, hfp, hdist, hper⟩ := exists_smoothBoundedSet_of_smooth_approx hμ hEm hEμ
    (hws k) hsupp (ε := ENNReal.ofReal (δ * θ / 2)) (B := ENNReal.ofReal (P + η))
    (by simpa using ENNReal.ofReal_pos.2 (by positivity)) ENNReal.ofReal_lt_top
    (by simpa using ENNReal.ofReal_pos.2 (by linarith)) ENNReal.ofReal_lt_top hεw hk2.le hθ0 hθ1
  refine ⟨{x | t < w k x}, hsm, hfp, ?_, ?_⟩
  · refine hdist.trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  · refine hper.trans ?_
    have h1θ : 0 < 1 - θ := by linarith
    rw [← ENNReal.ofReal_mul (by positivity), hPE, ← ENNReal.ofReal_add hP0 hδ.le]
    exact ENNReal.ofReal_le_ofReal hbound


/-- **Further property (1), p. 35**: a set `E` of finite perimeter is approximated
by smooth bounded sets `F k` of finite perimeter with `χ_{F k} → χ_E` in `L¹_loc(M)` and
`P(F k) → P(E)`. -/
theorem exists_smoothBounded_approx (hμ : IsRiemannianVolume n M μ) {E : Set M}
    (hE : HasFinitePerimeter n μ E) :
    ∃ F : ℕ → Set M, (∀ k, IsSmoothBoundedSet n (F k)) ∧ (∀ k, HasFinitePerimeter n μ (F k)) ∧
      (∀ K : Set M, IsCompact K → Tendsto (fun k ↦ ∫⁻ x in K,
        ‖(F k).indicator (1 : M → ℝ) x - E.indicator (1 : M → ℝ) x‖ₑ ∂μ) atTop (𝓝 0)) ∧
      Tendsto (fun k ↦ perimeter n μ (F k)) atTop (𝓝 (perimeter n μ E)) := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  choose F hsm hfp hdist hper using fun k : ℕ ↦
    exists_smoothBoundedSet_close hμ hE (δ := 1 / ((k : ℝ) + 1)) (by positivity)
  have hlim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hglob : Tendsto (fun k ↦ ∫⁻ x, ‖(F k).indicator (1 : M → ℝ) x -
      E.indicator (1 : M → ℝ) x‖ₑ ∂μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) hdist
  have hloc : ∀ K : Set M, IsCompact K → Tendsto (fun k ↦ ∫⁻ x in K,
        ‖(F k).indicator (1 : M → ℝ) x - E.indicator (1 : M → ℝ) x‖ₑ ∂μ) atTop (𝓝 0) :=
    fun K _ ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hglob
      (fun _ ↦ zero_le) fun k ↦ setLIntegral_le_lintegral _ _
  refine ⟨F, hsm, hfp, hloc, ?_⟩
  have hlow : perimeter n μ E ≤ liminf (fun k ↦ perimeter n μ (F k)) atTop :=
    tvOpen_le_liminf (n := n) (A := univ) (μ := μ) isOpen_univ
      (F := fun k ↦ (F k).indicator (1 : M → ℝ)) (f := E.indicator (1 : M → ℝ))
      (fun k ↦ (locallyIntegrable_const (1 : ℝ)).indicator (hfp k).1) (fun K _ hK ↦ hloc K hK)
  have hup : limsup (fun k ↦ perimeter n μ (F k)) atTop ≤ perimeter n μ E := by
    have hT : Tendsto (fun k : ℕ ↦ perimeter n μ E + ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop
        (𝓝 (perimeter n μ E)) := by
      simpa using (tendsto_const_nhds (x := perimeter n μ E)).add hlim
    exact (limsup_le_limsup (Eventually.of_forall hper)).trans hT.limsup_eq.le
  exact tendsto_of_le_liminf_of_limsup_le hlow hup

/-- **Further property (1), complete corollary**:
the approximating smooth bounded sets can moreover be taken with `|Dχ_{F k}| ⇀* |Dχ_E|`, i.e.
`∫ φ d|Dχ_{F k}| → ∫ φ d|Dχ_E|` for every continuous compactly supported `φ`. -/
theorem exists_smoothBounded_approx_weakStar (hμ : IsRiemannianVolume n M μ) {E : Set M}
    (hE : HasFinitePerimeter n μ E) :
    ∃ F : ℕ → Set M, (∀ k, IsSmoothBoundedSet n (F k)) ∧ (∀ k, HasFinitePerimeter n μ (F k)) ∧
      (∀ K : Set M, IsCompact K → Tendsto (fun k ↦ ∫⁻ x in K,
        ‖(F k).indicator (1 : M → ℝ) x - E.indicator (1 : M → ℝ) x‖ₑ ∂μ) atTop (𝓝 0)) ∧
      Tendsto (fun k ↦ perimeter n μ (F k)) atTop (𝓝 (perimeter n μ E)) ∧
      ∀ φ : M → ℝ, Continuous φ → HasCompactSupport φ →
        Tendsto (fun k ↦ ∫ x, φ x ∂(tvMeasure n μ ((F k).indicator 1))) atTop
          (𝓝 (∫ x, φ x ∂(tvMeasure n μ (E.indicator 1)))) := by
  obtain ⟨F, hsm, hfp, hloc, hP⟩ := exists_smoothBounded_approx hμ hE
  exact ⟨F, hsm, hfp, hloc, hP, fun _ hφ hφc ↦
    tendsto_integral_tvMeasure_of_strict hμ hE (fun k ↦ (hfp k).1) hloc hP hφ hφc⟩

end RicciGeometry
