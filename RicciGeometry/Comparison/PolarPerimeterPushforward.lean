module

public import RicciGeometry.Comparison.PolarPerimeterAllK

/-!
# Pushforward of the Riemannian volume by the distance, null spheres, and the limit `1`

Setting: `M` modelled on `𝔼 (m + 1)`, complete and connected, `μ` the Riemannian volume,
`ρ = d(p, ·)` (as a real function `x ↦ (edist x p).toReal`), `P = polarPerimeter p L`.

* `measure_closedEBall_eq_lintegral_polarPerimeter`: `μ(B̄_R(p)) = ∫_{(0,R]} P`;
* `map_dist_eq_withDensity`: `ρ_* μ = P(t) dt` restricted to `(0, ∞)`;
* `lintegral_comp_dist_eq_lintegral_polarPerimeter`: `∫ G(ρ) dμ = ∫_{(0,∞)} G(t) P(t) dt`;
* `measure_sphere_eq_zero`: `μ({x | d(x, p) = t}) = 0` for every `t`;
* `tendsto_polarPerimeter_div_modelArea`: `P(t)/S(t) → 1` as `t → 0⁺` (no curvature input
  beyond the Bishop–Gromov monotonicity; the value `1` comes from `μ(B_r)/v(r) → 1`).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal Manifold ContDiff Real Topology

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] {p : M} {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))}

/-- The polar perimeter is a measurable function of the radius. -/
theorem measurable_polarPerimeter [CompleteSpace M] : Measurable (polarPerimeter p L) := by
  have h : ∀ N : ℕ, Measurable fun t ↦ ∫⁻ θ : sphere (0 : 𝔼 (m + 1)) 1,
      polarWeight p L N (θ, t) ∂(volume : Measure (𝔼 (m + 1))).toSphere := fun N ↦
    ((measurable_polarWeight (p := p) (L := L) N).comp measurable_swap).lintegral_prod_right'
  refine measurable_of_tendsto_metrizable h (tendsto_pi_nhds.2 fun t ↦ ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop ⌈t⌉₊] with N hN
  rw [polarPerimeter_eq (R := N) ((Nat.le_ceil t).trans_lt (by exact_mod_cast hN))]

section Volume

variable [MeasurableSpace M] [BorelSpace M] [CompleteSpace M] [ConnectedSpace M] {μ : Measure M}

/-- Balls have finite volume (connected, complete, Riemannian volume). -/
theorem measure_eball_ne_top_aux (hμ : IsRiemannianVolume (m + 1) M μ) (p : M) (t : ℝ) :
    μ (eball p (ENNReal.ofReal t)) ≠ ⊤ := by
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  exact ((measure_mono eball_subset_closedEBall).trans_lt
    (isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) p
      ENNReal.ofReal_ne_top).measure_lt_top).ne

/-- **Closed balls from the polar perimeter**: `μ(B̄_R(p)) = ∫_{(0,R]} P(t) dt`, `R ≥ 0`. -/
theorem measure_closedEBall_eq_lintegral_polarPerimeter (hμ : IsRiemannianVolume (m + 1) M μ)
    (hL : IsOrthonormalCoord p L) {R : ℝ} (hR : 0 ≤ R) :
    μ (closedEBall p (ENNReal.ofReal R)) = ∫⁻ t in Ioc 0 R, polarPerimeter p L t := by
  set ν : Measure ℝ := volume.withDensity (polarPerimeter p L) with hν
  have hνI : ∀ r, ν (Ioc 0 r) = μ (eball p (ENNReal.ofReal r)) ∨ r < 0 := fun r ↦ by
    rcases lt_or_ge r 0 with h | h
    · exact Or.inr h
    · left
      rw [hν, withDensity_apply _ measurableSet_Ioc,
        measure_eball_eq_lintegral_polarPerimeter hμ hL h]
  have h1 : Tendsto (fun r ↦ μ (eball p (ENNReal.ofReal r))) (𝓝[>] R)
      (𝓝 (μ (closedEBall p (ENNReal.ofReal R)))) := by
    have h := tendsto_measure_biInter_gt (μ := μ) (s := fun r ↦ eball p (ENNReal.ofReal r))
      (a := R) (fun r _ ↦ Metric.isOpen_eball.measurableSet.nullMeasurableSet)
      (fun i j hi hij ↦ eball_subset_eball (ENNReal.ofReal_le_ofReal hij))
      ⟨R + 1, lt_add_one R, measure_eball_ne_top_aux hμ p _⟩
    have hint : (⋂ r > R, eball p (ENNReal.ofReal r)) = closedEBall p (ENNReal.ofReal R) := by
      ext x
      simp only [mem_iInter, mem_eball, mem_closedEBall]
      refine ⟨fun hx ↦ ?_, fun hx r hr ↦ lt_of_le_of_lt hx
        ((ENNReal.ofReal_lt_ofReal_iff (hR.trans_lt hr)).2 hr)⟩
      by_contra hlt
      push Not at hlt
      have hfin : edist x p ≠ ⊤ := (hx (R + 1) (lt_add_one R)).ne_top
      have hd : edist x p = ENNReal.ofReal (edist x p).toReal := (ENNReal.ofReal_toReal hfin).symm
      have hRd : R < (edist x p).toReal := by
        rw [hd] at hlt
        exact ((ENNReal.ofReal_lt_ofReal_iff' ).1 hlt).1
      have := hx _ hRd
      rw [← hd] at this
      exact lt_irrefl _ this
    simpa [Function.comp_def, hint] using h
  have h2 : Tendsto (fun r ↦ μ (eball p (ENNReal.ofReal r))) (𝓝[>] R)
      (𝓝 (ν (Ioc 0 R))) := by
    have h := tendsto_measure_biInter_gt (μ := ν) (s := fun r ↦ Ioc (0 : ℝ) r) (a := R)
      (fun r _ ↦ measurableSet_Ioc.nullMeasurableSet)
      (fun i j _ hij ↦ Ioc_subset_Ioc_right hij)
      ⟨R + 1, lt_add_one R, by
        rcases hνI (R + 1) with h | h
        · rw [h]; exact measure_eball_ne_top_aux hμ p _
        · linarith⟩
    have hint : (⋂ r > R, Ioc (0 : ℝ) r) = Ioc 0 R := by
      ext x
      simp only [mem_iInter, mem_Ioc]
      refine ⟨fun hx ↦ ⟨(hx (R + 1) (lt_add_one R)).1, ?_⟩, fun hx r hr ↦ ⟨hx.1, hx.2.trans hr.le⟩⟩
      exact le_of_forall_gt_imp_ge_of_dense fun r hr ↦ (hx r hr).2
    rw [hint] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : R < r)
    rcases hνI r with h | h
    · exact h
    · linarith
  have := tendsto_nhds_unique h1 h2
  rw [this, hν, withDensity_apply _ measurableSet_Ioc]

/-- **Spheres are null**: `μ{x | d(x, p) = t} = 0` for every `t ∈ ℝ`. -/
theorem measure_sphere_eq_zero (hμ : IsRiemannianVolume (m + 1) M μ)
    (hL : IsOrthonormalCoord p L) (t : ℝ) :
    μ {x | edist x p = ENNReal.ofReal t} = 0 := by
  have key : ∀ R : ℝ, 0 ≤ R → μ {x | edist x p = ENNReal.ofReal R} = 0 := fun R hR ↦ by
    have hsub : {x | edist x p = ENNReal.ofReal R} ⊆
        closedEBall p (ENNReal.ofReal R) \ eball p (ENNReal.ofReal R) := fun x hx ↦
      ⟨le_of_eq hx, not_lt.2 hx.ge⟩
    refine measure_mono_null hsub ?_
    rw [measure_sdiff eball_subset_closedEBall Metric.isOpen_eball.measurableSet.nullMeasurableSet
        (measure_eball_ne_top_aux hμ p R),
      measure_closedEBall_eq_lintegral_polarPerimeter hμ hL hR,
      measure_eball_eq_lintegral_polarPerimeter hμ hL hR, tsub_self]
  rcases le_or_gt 0 t with ht | ht
  · exact key t ht
  · have : ENNReal.ofReal t = ENNReal.ofReal 0 := by simp [ENNReal.ofReal_of_nonpos ht.le]
    rw [this]
    exact key 0 le_rfl

/-- Open and closed distance balls have the same volume. -/
theorem measure_closedEBall_eq_measure_eball (hμ : IsRiemannianVolume (m + 1) M μ) (p : M)
    {R : ℝ} (hR : 0 ≤ R) :
    μ (closedEBall p (ENNReal.ofReal R)) = μ (eball p (ENNReal.ofReal R)) := by
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := m + 1) p
  rw [measure_closedEBall_eq_lintegral_polarPerimeter hμ hL hR,
    measure_eball_eq_lintegral_polarPerimeter hμ hL hR]

/-- **Pushforward of the volume by the distance**: `ρ_* μ = P(t) dt` on `(0, ∞)`, where
`ρ x = (edist x p).toReal`. -/
theorem map_dist_eq_withDensity (hμ : IsRiemannianVolume (m + 1) M μ)
    (hL : IsOrthonormalCoord p L) :
    μ.map (fun x ↦ (edist x p).toReal) =
      (volume.restrict (Ioi (0 : ℝ))).withDensity (polarPerimeter p L) := by
  set ρ : M → ℝ := fun x ↦ (edist x p).toReal with hρ
  have hρm : Measurable ρ :=
    ENNReal.measurable_toReal.comp (continuous_id.edist continuous_const).measurable
  set ν : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity (polarPerimeter p L) with hν
  have hνIic : ∀ t, ν (Iic t) = ∫⁻ s in Ioc 0 t, polarPerimeter p L s := fun t ↦ by
    rw [hν, withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      inter_comm, Ioi_inter_Iic]
  have hF : ∀ t, μ.map ρ (Iic t) = ν (Iic t) := fun t ↦ by
    rw [Measure.map_apply hρm measurableSet_Iic, hνIic]
    rcases lt_or_ge t 0 with ht | ht
    · have : ρ ⁻¹' Iic t = ∅ := by
        ext x
        simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
        exact ht.trans_le ENNReal.toReal_nonneg
      rw [this, Ioc_eq_empty (not_lt.2 ht.le)]
      simp
    · have : ρ ⁻¹' Iic t = closedEBall p (ENNReal.ofReal t) := by
        ext x
        simp only [mem_preimage, mem_Iic, mem_closedEBall]
        exact (ENNReal.le_ofReal_iff_toReal_le (edist_ne_top_of_connectedSpace x p) ht).symm
      rw [this]
      exact measure_closedEBall_eq_lintegral_polarPerimeter hμ hL ht
  have hfin : ∀ t, μ.map ρ (Iic t) ≠ ⊤ := fun t ↦ by
    rw [Measure.map_apply hρm measurableSet_Iic]
    refine ne_top_of_le_ne_top (measure_eball_ne_top_aux hμ p (|t| + 1)) (measure_mono ?_)
    intro x hx
    simp only [mem_preimage, mem_Iic] at hx
    simp only [mem_eball]
    rw [← ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace x p)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
      (by linarith [le_abs_self t])
  refine Measure.ext_of_Ioc' _ _ (fun a b _ ↦ ?_) (fun a b hab ↦ ?_)
  · exact ne_top_of_le_ne_top (hfin b) (measure_mono Ioc_subset_Iic_self)
  · have hs : MeasurableSet (Iic a) := measurableSet_Iic
    rw [show Ioc a b = Iic b \ Iic a by ext x; simp [and_comm], measure_sdiff (Iic_subset_Iic.2 hab.le) hs.nullMeasurableSet (hfin a),
      measure_sdiff (Iic_subset_Iic.2 hab.le) hs.nullMeasurableSet, hF, hF]
    rw [← hF]
    exact hfin a

/-- **Pushforward / polar coordinates for radial integrals**: for measurable `G ≥ 0`,
`∫ G(ρ(x)) dμ = ∫_{(0,∞)} G(t) P(t) dt`. -/
theorem lintegral_comp_dist_eq_lintegral_polarPerimeter (hμ : IsRiemannianVolume (m + 1) M μ)
    (hL : IsOrthonormalCoord p L) {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G ((edist x p).toReal) ∂μ = ∫⁻ t in Ioi 0, G t * polarPerimeter p L t := by
  have hρm : Measurable fun x : M ↦ (edist x p).toReal :=
    ENNReal.measurable_toReal.comp (continuous_id.edist continuous_const).measurable
  rw [← lintegral_map hG hρm, map_dist_eq_withDensity hμ hL,
    lintegral_withDensity_eq_lintegral_mul _ measurable_polarPerimeter hG]
  simp only [Pi.mul_apply]
  exact lintegral_congr fun t ↦ mul_comm _ _

/-- **The polar ratio tends to `1`**: `P(t) / S(t) → 1` as `t → 0⁺`, every `κ`. The value `1`
is `lim μ(B_r)/v(r)` (Theorem 8.5(iii), `tendsto_measure_eball_div_volModel`); the polar ratio is
nonincreasing and `≤ 1`, so it is squeezed by `μ(B_r) = ∫_{(0,r]} P ≤ (sup_{(0,r]} P/S) v(r)`. -/
theorem tendsto_polarPerimeter_div_modelArea {κ : ℝ} (hRic : RicciGE (m + 1) M (m * κ))
    (hμ : IsRiemannianVolume (m + 1) M μ) (hL : IsOrthonormalCoord p L) :
    Tendsto (fun t ↦ polarPerimeter p L t / ENNReal.ofReal (modelArea (m + 1) κ t))
      (𝓝[>] 0) (𝓝 1) := by
  set f : ℝ → ℝ≥0∞ := fun t ↦ polarPerimeter p L t / ENNReal.ofReal (modelArea (m + 1) κ t)
    with hf
  have hwin : ∀ᶠ r in 𝓝[>] (0 : ℝ), κ ≤ 0 ∨ r < π / √κ := by
    rcases le_or_gt κ 0 with hκ | hκ
    · exact Eventually.of_forall fun _ ↦ Or.inl hκ
    · have : (0 : ℝ) < π / √κ := by positivity
      filter_upwards [Ioo_mem_nhdsGT this] with r hr using Or.inr hr.2
  have hlim := tendsto_measure_eball_div_volModel (Nat.add_one_pos m) κ hμ p
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨r, ⟨hrc, hrw⟩, hrpos⟩ := (((hlim.eventually (lt_mem_nhds hc)).and hwin).and
      self_mem_nhdsWithin).exists
    have hr0 : 0 < r := hrpos
    have hc1 : c ≠ ⊤ := (hc.trans ENNReal.one_lt_top).ne
    obtain ⟨t, ht, hct⟩ : ∃ t ∈ Ioc 0 r, c < f t := by
      by_contra hno
      push Not at hno
      have hP : ∀ t ∈ Ioc 0 r,
          polarPerimeter p L t ≤ c * ENNReal.ofReal (modelArea (m + 1) κ t) := fun t ht ↦ by
        have hS := modelArea_pos_anyK (Nat.add_one_pos m) ht.1
          (hrw.imp_right fun h ↦ ht.2.trans_lt h)
        have := hno t ht
        rwa [hf, ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hS).ne' ENNReal.ofReal_ne_top] at this
      have hμr : μ (eball p (ENNReal.ofReal r)) ≤
          c * ENNReal.ofReal (volModel (m + 1) κ r) := by
        rw [measure_eball_eq_lintegral_polarPerimeter hμ hL hr0.le]
        calc ∫⁻ t in Ioc 0 r, polarPerimeter p L t
            ≤ ∫⁻ t in Ioc 0 r, c * ENNReal.ofReal (modelArea (m + 1) κ t) :=
              setLIntegral_mono' measurableSet_Ioc hP
          _ = c * ENNReal.ofReal (volModel (m + 1) κ r) := by
              rw [lintegral_const_mul' _ _ hc1, lintegral_Ioc_modelArea_anyK (m + 1) le_rfl
                hr0.le (hrw.imp_right le_of_lt)]
              simp [volModel]
      exact absurd hrc (not_lt.2 (ENNReal.div_le_of_le_mul hμr))
    filter_upwards [Ioc_mem_nhdsGT ht.1] with s hs
    have hsw : s ∈ {t | 0 < t ∧ (κ ≤ 0 ∨ t < π / √κ)} :=
      ⟨hs.1, hrw.imp_right fun h ↦ (hs.2.trans ht.2).trans_lt h⟩
    have htw : t ∈ {t | 0 < t ∧ (κ ≤ 0 ∨ t < π / √κ)} :=
      ⟨ht.1, hrw.imp_right fun h ↦ ht.2.trans_lt h⟩
    exact hct.trans_le (antitoneOn_polarPerimeter_div_modelArea hRic hL hsw htw hs.2)
  · exact Eventually.of_forall fun s ↦
      lt_of_le_of_lt (polarPerimeter_div_modelArea_le_one hRic hL s) hc

end Volume

end RicciGeometry
