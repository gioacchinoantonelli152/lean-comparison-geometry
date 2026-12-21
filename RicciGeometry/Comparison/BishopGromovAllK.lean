module

public import IntermediateCurvature.Geometry.BishopGromov2

/-!
# Bishop–Gromov volume comparison for every real `κ`

Lecture notes, Thm 8.5(iii) (p. 46). Setting: `M` modelled on `𝔼 (m + 1)`, `m > 0`, complete,
connected, `μ` the Riemannian volume, `Ric ≥ m κ` (`RicciGE (m + 1) M (m * κ)`, no factor `n − 1`
in `RicciGE`), now with `κ : ℝ` arbitrary. The radius range is `(0, T_κ)` with `T_κ = π / √κ`
for `κ > 0` and `T_κ = ∞` for `κ ≤ 0`, written literally as `{r | 0 < r ∧ (κ ≤ 0 ∨ r < π / √κ)}`.

* `antitoneOn_measure_eball_div_volModel_anyK`: `r ↦ μ(B_r(p)) / V_κ(r)` is nonincreasing on
  `(0, T_κ)`;
* `measure_eball_le_volModel_anyK`: `μ(B_r(p)) ≤ V_κ(r)` for `0 ≤ r` and (`κ ≤ 0` or
  `r ≤ π / √κ`);
* `measure_closedEBall_le_volModel_anyK`: `μ(B̄_r(p)) ≤ V_κ(r)` for `0 ≤ r < T_κ`.

The proofs follow the `κ ≤ 0` proofs of `intermediate_curvature` (`BishopGromov2.lean`) verbatim,
reusing the `κ`-generic inputs `polarDensity_comparison` and `antitoneOn_polar_ratio_volModel`;
the only use of `κ ≤ 0` there (positivity of `sn κ` on the radius range) is replaced by
positivity of `sn κ` on `(0, T_κ)` (`sn_pos_of_lt` for `κ > 0`).
-/

public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Real

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- `sn κ` is positive on `(0, T_κ)`. -/
lemma sn_pos_of_lt_modelRadius {κ t : ℝ} (ht : 0 < t) (h : κ ≤ 0 ∨ t < π / √κ) :
    0 < sn κ t := by
  rcases le_or_gt κ 0 with hκ | hκ
  · exact sn_pos_of_nonpos hκ ht
  · exact sn_pos_of_lt hκ ht (h.resolve_left hκ.not_ge)

/-- `sn κ` is nonnegative on `[0, T_κ]`. -/
lemma sn_nonneg_of_le_modelRadius {κ t : ℝ} (ht : 0 ≤ t) (h : κ ≤ 0 ∨ t ≤ π / √κ) :
    0 ≤ sn κ t := by
  rcases le_or_gt κ 0 with hκ | hκ
  · exact sn_nonneg_of_nonpos hκ ht
  · exact sn_nonneg_of_le hκ ht (h.resolve_left hκ.not_ge)

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]
  [MeasurableSpace M] [BorelSpace M]

/-- **Relative volume comparison (Bishop–Gromov), every `κ`.** Under `Ric ≥ m κ`, the ratio
`r ↦ μ(B_r(p)) / V_κ(r)` is nonincreasing on `(0, T_κ)`, `T_κ = π / √κ` (`κ > 0`), `∞` (`κ ≤ 0`). -/
theorem antitoneOn_measure_eball_div_volModel_anyK [CompleteSpace M] [ConnectedSpace M]
    (hm : 0 < m) {κ : ℝ} (hRic : RicciGE (m + 1) M (m * κ)) {μ : Measure M}
    (hμ : IsRiemannianVolume (m + 1) M μ) (p : M) :
    AntitoneOn (fun r ↦ μ (Metric.eball p (ENNReal.ofReal r)) /
      ENNReal.ofReal (volModel (m + 1) κ r)) {r | 0 < r ∧ (κ ≤ 0 ∨ r < π / √κ)} := by
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := m + 1) p
  intro r hr s hs hrs
  have hs0 : (0 : ℝ) ≤ s := le_of_lt hs.1
  set c : sphere (0 : 𝔼 (m + 1)) 1 → ℝ := fun θ ↦ truncCutTime p (L θ) s with hc
  have hcs : ∀ θ, min (c θ) s = c θ := fun θ ↦ min_eq_left (truncCutTime_le p _ hs0)
  have hθ : ∀ θ : sphere (0 : 𝔼 (m + 1)) 1, ‖(θ : 𝔼 (m + 1))‖ = 1 := fun θ ↦ by simp
  have hA := antitoneOn_polar_ratio_volModel (volume : Measure (𝔼 (m + 1))).toSphere
    (Nat.add_one_pos m) (κ := κ) (R := s) (J := fun θ ↦ polarDensity p L θ) (c := c)
    (fun t ht ↦ sn_pos_of_lt_modelRadius ht.1 (hs.2.imp_right fun h ↦ ht.2.trans h))
    (fun θ ↦ (continuous_polarDensity p L θ).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (fun θ t ht ↦ polarDensity_nonneg p L θ ht.1.le)
    (fun θ ↦ by
      rw [hcs θ, Nat.add_sub_cancel]
      exact (polarDensity_comparison hm hRic hL (hθ θ) s).2.1)
  have h := hA ⟨hr.1, hrs⟩ ⟨hs.1, le_rfl⟩ hrs
  simp only at h
  rwa [← measure_eball_eq_polar_integral hμ hL hr.1.le hrs,
    ← measure_eball_eq_polar_integral hμ hL hs0 le_rfl] at h

/-- **Absolute Bishop bound, every `κ`.** Under `Ric ≥ m κ`: `μ(B_r(p)) ≤ V_κ(r)` for `0 ≤ r`
with `κ ≤ 0` or `r ≤ π / √κ`. -/
theorem measure_eball_le_volModel_anyK [CompleteSpace M] [ConnectedSpace M] (hm : 0 < m)
    {κ : ℝ} (hRic : RicciGE (m + 1) M (m * κ)) {μ : Measure M}
    (hμ : IsRiemannianVolume (m + 1) M μ) (p : M) {r : ℝ} (hr : 0 ≤ r)
    (hrκ : κ ≤ 0 ∨ r ≤ π / √κ) :
    μ (Metric.eball p (ENNReal.ofReal r)) ≤ ENNReal.ofReal (volModel (m + 1) κ r) := by
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := m + 1) p
  have hθ : ∀ θ : sphere (0 : 𝔼 (m + 1)) 1, ‖(θ : 𝔼 (m + 1))‖ = 1 := fun θ ↦ by simp
  have hsn0 : ∀ t ∈ Ioo 0 r, 0 ≤ sn κ t ^ m := fun t ht ↦
    pow_nonneg (sn_nonneg_of_le_modelRadius ht.1.le (hrκ.imp_right fun h ↦ ht.2.le.trans h)) _
  rw [measure_eball_eq_polar' hμ hL r]
  calc ∫⁻ θ : sphere (0 : 𝔼 (m + 1)) 1, (∫⁻ t in Ioo 0 (truncCutTime p (L θ) r),
        ENNReal.ofReal (polarDensity p L θ t)) ∂(volume : Measure (𝔼 (m + 1))).toSphere
      ≤ ∫⁻ _θ : sphere (0 : 𝔼 (m + 1)) 1, (∫⁻ t in Ioo 0 r, ENNReal.ofReal (sn κ t ^ m))
          ∂(volume : Measure (𝔼 (m + 1))).toSphere := by
        refine lintegral_mono fun θ ↦ ?_
        have hle := (polarDensity_comparison hm hRic hL (hθ θ) r).2.2
        calc ∫⁻ t in Ioo 0 (truncCutTime p (L θ) r), ENNReal.ofReal (polarDensity p L θ t)
            ≤ ∫⁻ t in Ioo 0 (truncCutTime p (L θ) r), ENNReal.ofReal (sn κ t ^ m) :=
              setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ENNReal.ofReal_le_ofReal (hle t ht)
          _ ≤ ∫⁻ t in Ioo 0 r, ENNReal.ofReal (sn κ t ^ m) :=
              lintegral_mono_set (Ioo_subset_Ioo_right (truncCutTime_le p _ hr))
    _ = ENNReal.ofReal (volModel (m + 1) κ r) := by
        rw [lintegral_const, toSphere_univ_eq,
          lintegral_Ioo_ofReal_eq (f := fun t ↦ sn κ t ^ m) ((continuous_sn κ).pow m) hr hsn0,
          volModel, Nat.add_sub_cancel,
          ENNReal.ofReal_mul (sphereArea_pos (Nat.add_one_pos m)).le, mul_comm]

/-- **Absolute Bishop bound, closed balls, every `κ`.** Under `Ric ≥ m κ`: `μ(B̄_r(p)) ≤ V_κ(r)`
for `0 ≤ r` with `κ ≤ 0` or `r < π / √κ`. -/
theorem measure_closedEBall_le_volModel_anyK [CompleteSpace M] [ConnectedSpace M] (hm : 0 < m)
    {κ : ℝ} (hRic : RicciGE (m + 1) M (m * κ)) {μ : Measure M}
    (hμ : IsRiemannianVolume (m + 1) M μ) (p : M) {r : ℝ} (hr : 0 ≤ r)
    (hrκ : κ ≤ 0 ∨ r < π / √κ) :
    μ (Metric.closedEBall p (ENNReal.ofReal r)) ≤ ENNReal.ofReal (volModel (m + 1) κ r) := by
  have ht : Tendsto (fun s ↦ ENNReal.ofReal (volModel (m + 1) κ s)) (𝓝[>] r)
      (𝓝 (ENNReal.ofReal (volModel (m + 1) κ r))) :=
    ((ENNReal.continuous_ofReal.comp (continuous_volModel (m + 1) κ)).tendsto r).mono_left
      nhdsWithin_le_nhds
  refine ge_of_tendsto ht ?_
  have hev : ∀ᶠ s in 𝓝[>] r, κ ≤ 0 ∨ s ≤ π / √κ := by
    rcases hrκ with hκ | hlt
    · exact Eventually.of_forall fun _ ↦ Or.inl hκ
    · filter_upwards [Ioo_mem_nhdsGT hlt] with s hs using Or.inr hs.2.le
  filter_upwards [self_mem_nhdsWithin, hev] with s (hs : r < s) hsκ
  refine (measure_mono fun x hx ↦ ?_).trans
    (measure_eball_le_volModel_anyK hm hRic hμ p (hr.trans hs.le) hsκ)
  exact lt_of_le_of_lt (Metric.mem_closedEBall.mp hx)
    ((ENNReal.ofReal_lt_ofReal_iff (hr.trans_lt hs)).2 hs)

end RicciGeometry
