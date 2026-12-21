module

public import IntermediateCurvature.Geometry.CutLocus3
public import RicciGeometry.Manifold.LocalJacobiA

/-!
# Local Jacobi layer, part B: the differential inequality and Jacobi's theorem

For Theorems 10.4, 11.1-11.3, this file
localizes `IntermediateCurvature/Geometry/CutLocus3.lean` (lines 453-583 and 626-817):
`[CompleteSpace M]` is replaced by the domain hypothesis `T ∈ geodesicDomain p θ`.

* `deriv_jacobiGramEntry_ge_of_dom`: `(|J_a|²)'(t) ≥ -2 (D²f(S, S) - Df(Γ(S, S)))`;
* **`det_jacobiGram_pos_of_dom`** (Jacobi's theorem): if `T θ ∈ segDom` and `T ∈ geodesicDomain p θ`,
  the Gram determinant of the Jacobi fields is positive on `(0, T)`.

Completeness-free IC lemmas (`exists_bound_quadratic`, `inner_sum_smul_right'`,
`inner_map_sum_smul`, `pos_of_deriv_ge_neg_mul`, ...) are reused from `IntermediateCurvature`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric IntermediateCurvature
open scoped Manifold ContDiff Topology ENNReal Matrix

namespace RicciGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M]

variable {p x₀ : M} {θ a : E}

omit [IsRiemannianManifold 𝓘(ℝ, E) M] in
/-- `t ↦ exp_p(tθ)` is continuous at every `t ∈ geodesicDomain p θ` (the fibre domain of `exp_p`
is open and `exp_p` is continuous on it). Replaces IC's use of `continuous_expMap_fiber`
(`SegmentDomain.lean:104`) in `deriv_jacobiGramEntry_ge` and `det_jacobiGram_pos`. -/
lemma continuousAt_expMap_smul_of_dom {t : ℝ} (hdom : t ∈ geodesicDomain p θ) :
    ContinuousAt (fun s : ℝ ↦ expMap (E := E) p (s • θ : E)) t := by
  have h1 : ContinuousAt (fun v : E ↦ expMap (E := E) p v) (t • θ) :=
    (continuousOn_expMap_fiber p).continuousAt
      ((isOpen_expDomain_fiber p).mem_nhds (smul_mem_expDomain_iff.mpr hdom))
  exact h1.comp (f := fun s : ℝ ↦ s • θ) (continuous_id.smul continuous_const).continuousAt

/-- **Key differential inequality** (`_of_dom`). Localizes IC `deriv_jacobiGramEntry_ge`
(`IntermediateCurvature/Geometry/CutLocus3.lean:453`): `[CompleteSpace M]` is replaced by
`T ∈ geodesicDomain p θ`. In the setting of `touching_second_order_of_dom`, assume moreover
an orthonormal frame `w` of `θ^⊥` (`dim E = m + 1`) with `det G(t) > 0` (no conjugate point at
`t`). Then, with `f = distChart x₀ y e`, `F = jacobiMap θ a 0 p x₀`, `q = (0, 0, t)`,
`S = ∂_s F(q)`:
`(|J_a|²)'(t) ≥ -2 (D²f(F q)(S, S) - Df(F q)(Γ(F q)(S, S)))`. -/
theorem deriv_jacobiGramEntry_ge_of_dom {y : M} {ρ : ℝ}
    {e : OpenPartialHomeomorph E M} {m : ℕ} (hdim : Module.finrank ℝ E = m + 1) {w : Fin m → E}
    (hwθ : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ (w i) = 0)
    (hθ : @norm (TangentSpace 𝓘(ℝ, E) p) _ θ = 1)
    (hθa : @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ a = 0) {T : ℝ} (hT : (T • θ : E) ∈ segDom E p)
    (hdomT : T ∈ geodesicDomain p θ)
    {t t₁ : ℝ} (ht : 0 < t) (htt₁ : t < t₁) (ht₁ : t₁ ≤ T)
    (hy : y = expMap (E := E) p (t₁ • θ : E)) (he : IsNormalBall E y ρ e)
    (hxe : expMap (E := E) p (t • θ : E) ∈ e.target)
    (hx : expMap (E := E) p (t • θ : E) ∈ (chartAt E x₀).source)
    (hdet : 0 < (jacobiGram (E := E) p θ w t).det) :
    -2 * (fderiv ℝ (fderiv ℝ (distChart x₀ y e)) (jacobiMap θ a 0 p x₀ ((0 : ℝ), (0 : ℝ), t))
          (fderiv ℝ (jacobiMap θ a 0 p x₀) ((0 : ℝ), (0 : ℝ), t) ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
          (fderiv ℝ (jacobiMap θ a 0 p x₀) ((0 : ℝ), (0 : ℝ), t) ((1 : ℝ), (0 : ℝ), (0 : ℝ))) -
        fderiv ℝ (distChart x₀ y e) (jacobiMap θ a 0 p x₀ ((0 : ℝ), (0 : ℝ), t))
          (christoffelBilin x₀ (jacobiMap θ a 0 p x₀ ((0 : ℝ), (0 : ℝ), t))
            (fderiv ℝ (jacobiMap θ a 0 p x₀) ((0 : ℝ), (0 : ℝ), t) ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
            (fderiv ℝ (jacobiMap θ a 0 p x₀) ((0 : ℝ), (0 : ℝ), t) ((1 : ℝ), (0 : ℝ), (0 : ℝ))))) ≤
      deriv (jacobiGramEntry (E := E) p θ a a) t := by
  set F := jacobiMap θ a 0 p x₀ with hF
  set q : ℝ × ℝ × ℝ := ((0 : ℝ), (0 : ℝ), t) with hqdef
  set d : ℝ × ℝ × ℝ := ((1 : ℝ), (0 : ℝ), (0 : ℝ)) with hd
  set ee : ℝ × ℝ × ℝ := ((0 : ℝ), (0 : ℝ), (1 : ℝ)) with hee
  set f := distChart x₀ y e with hf
  set z := expMap (E := E) p (t • θ : E) with hz
  set τ := tangentCoordChange 𝓘(ℝ, E) z x₀ z with hτ
  set σ := tangentCoordChange 𝓘(ℝ, E) x₀ z z with hσ
  have hfam := isChartGeodesicFamily_jacobiMap (θ := θ) (a := a) (b := (0 : E)) (p := p) (x₀ := x₀)
  have htdom : t ∈ geodesicDomain p θ :=
    (ordConnected_geodesicDomain p θ).out (zero_mem_geodesicDomain p θ) hdomT
      ⟨ht.le, htt₁.le.trans ht₁⟩
  have hq : q ∈ jacobiDom θ a 0 p x₀ := mem_jacobiDom_zero_of_dom htdom hx
  have hFq : F q = extChartAt 𝓘(ℝ, E) x₀ z := jacobiMap_zero_eq t
  have hzz : z ∈ (extChartAt 𝓘(ℝ, E) z).source := mem_extChartAt_source z
  have hzx : z ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by rw [extChartAt_source]; exact hx
  have hτσ : ∀ Z, τ (σ Z) = Z := fun Z ↦
    (tangentCoordChange_comp ⟨⟨hzx, hzz⟩, hzx⟩).trans (tangentCoordChange_self hzx)
  have hT0 : 0 ≤ T := ht.le.trans (htt₁.le.trans ht₁)
  have hxy : z ≠ y := by
    intro h
    have hd' : edist z y = ENNReal.ofReal (t₁ - t) := by
      rw [hy, edist_expMap_smul_of_mem_segDom_of_dom hθ hT hdomT ⟨ht.le, htt₁.le.trans ht₁⟩
        ⟨ht.le.trans htt₁.le, ht₁⟩, abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [h, edist_self] at hd'
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne hd'
  have hf0 : ContDiffAt ℝ 2 f (F q) := by
    rw [hFq]; exact contDiffAt_distChart he hxe hx hxy
  -- `Df(P) = -1`
  have hDP : fderiv ℝ f (F q) (fderiv ℝ F q ee) = -1 := by
    have hγc : ContinuousAt (fun τ : ℝ ↦ expMap (E := E) p (τ • θ : E)) t :=
      continuousAt_expMap_smul_of_dom htdom
    have hev : ∀ᶠ r in 𝓝 t, expMap (E := E) p (r • θ : E) ∈ e.target ∧
        expMap (E := E) p (r • θ : E) ∈ (chartAt E x₀).source ∧ 0 < r ∧ r < t₁ := by
      have h1 : ∀ᶠ r in 𝓝 t, expMap (E := E) p (r • θ : E) ∈ e.target :=
        hγc.preimage_mem_nhds (e.open_target.mem_nhds hxe)
      have h1' : ∀ᶠ r in 𝓝 t, expMap (E := E) p (r • θ : E) ∈ (chartAt E x₀).source :=
        hγc.preimage_mem_nhds ((chartAt E x₀).open_source.mem_nhds hx)
      filter_upwards [h1, h1', Ioi_mem_nhds ht, Iio_mem_nhds htt₁] with r hr hr' h2 h3
      exact ⟨hr, hr', h2, h3⟩
    have hval : (fun r : ℝ ↦ f (F ((0 : ℝ), (0 : ℝ), r))) =ᶠ[𝓝 t] fun r ↦ t₁ - r := by
      filter_upwards [hev] with r hr
      rw [show F ((0 : ℝ), (0 : ℝ), r) = extChartAt 𝓘(ℝ, E) x₀ (expMap (E := E) p (r • θ : E)) from
        jacobiMap_zero_eq r, hf, distChart_eq he hr.1 hr.2.1, hy,
        edist_expMap_smul_of_mem_segDom_of_dom hθ hT hdomT ⟨hr.2.2.1.le, hr.2.2.2.le.trans ht₁⟩
          ⟨ht.le.trans htt₁.le, ht₁⟩, abs_sub_comm, ENNReal.toReal_ofReal (abs_nonneg _),
        abs_of_nonneg (by linarith [hr.2.2.2])]
    have hℓ : ∀ r, HasDerivAt (fun r : ℝ ↦ ((0 : ℝ), (0 : ℝ), r)) ee r := fun r ↦
      (hasDerivAt_const r (0 : ℝ)).prodMk ((hasDerivAt_const r (0 : ℝ)).prodMk (hasDerivAt_id r))
    have h1 := hasDerivAt_comp_line hℓ (t := t)
      ((hf0.differentiableAt (by norm_num)).hasFDerivAt.comp q (hfam.hasFDerivAt hq))
    have h2 : HasDerivAt (fun r : ℝ ↦ t₁ - r) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub t₁
    exact h1.unique (h2.congr_of_eventuallyEq hval)
  -- `Df = -G(P, ·)`
  have hDf : ∀ Z : E, fderiv ℝ f (F q) Z = -chartMetric x₀ (F q) (fderiv ℝ F q ee) Z := by
    intro Z
    have hdom := htdom
    set v : Fin m → TangentSpace 𝓘(ℝ, E) z := fun i ↦ jacobiVec (E := E) p θ (w i) t with hv
    have hG : jacobiGram (E := E) p θ w t = Matrix.gram ℝ v := by
      ext i j
      rfl
    have hind : LinearIndependent ℝ v := by
      rw [hG] at hdet
      exact Matrix.linearIndependent_of_det_gram_ne_zero hdet.ne'
    have hdimV : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) z) = m + 1 := hdim
    have hv0 : @inner ℝ (TangentSpace 𝓘(ℝ, E) z) _ (radialVel (E := E) p θ t)
        (radialVel (E := E) p θ t) = 1 := by
      refine (inner_dExp_smul_self hdom).trans ?_
      have h1 := @real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, E) p) _ _ θ
      rw [hθ, one_pow] at h1
      exact h1
    have hperp : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, E) z) _ (radialVel (E := E) p θ t)
        (jacobiVec (E := E) p θ (w i) t) = 0 := fun i ↦ by
      refine (inner_dExp_radial hdom ht.ne' _).trans ?_
      have h1 := @real_inner_smul_right (TangentSpace 𝓘(ℝ, E) p) _ _ θ (w i) t
      rw [hwθ i, mul_zero] at h1
      exact h1
    have hl0 : fderiv ℝ f (F q) (τ (radialVel (E := E) p θ t)) = -1 := by
      rw [← fderiv_jacobiMap_t_of_dom (a := a) htdom hx]; exact hDP
    have hl : ∀ i, fderiv ℝ f (F q) (τ (jacobiVec (E := E) p θ (w i) t)) = 0 := fun i ↦ by
      have h := (touching_second_order_of_dom (a := w i) hθ (hwθ i) hT hdomT ht htt₁ ht₁ hy he hxe hx).1
      rw [fderiv_jacobiMap_s_of_dom htdom hx, jacobiMap_zero_eq] at h
      rw [hFq]; exact h
    have key := eq_neg_inner_of_frame (V := TangentSpace 𝓘(ℝ, E) z) hdimV hv0 hperp hind
      (fun X ↦ fderiv ℝ f (F q) (τ X))
      (fun X Y ↦ (congrArg (fderiv ℝ f (F q)) (map_add τ X Y)).trans (map_add _ _ _))
      (fun c X ↦ (congrArg (fderiv ℝ f (F q)) (map_smul τ c X)).trans
        ((map_smul _ c (τ X)).trans (smul_eq_mul _ _))) hl0 hl (σ Z)
    rw [hτσ] at key
    rw [key, inner_eq_chartMetric hx, hτσ, ← fderiv_jacobiMap_t_of_dom (a := a) htdom hx, ← hFq]
  -- assemble
  have htouch : 0 ≤ fderiv ℝ (fderiv ℝ f) (F q) (fderiv ℝ F q d) (fderiv ℝ F q d) +
      fderiv ℝ f (F q) (fderiv ℝ (fun q ↦ fderiv ℝ F q d) q d) +
      t * @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ a a :=
    (touching_second_order_of_dom (a := a) hθ hθa hT hdomT ht htt₁ ht₁ hy he hxe hx).2
  have hgauss : chartMetric x₀ (F q) (jacCov x₀ F ee d q) (fderiv ℝ F q d) +
      chartMetric x₀ (F q) (fderiv ℝ F q ee) (fderiv ℝ (fun q ↦ fderiv ℝ F q d) q d +
        christoffelBilin x₀ (F q) (fderiv ℝ F q d) (fderiv ℝ F q d)) =
      t * @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ a a :=
    chartMetric_jacCov_add_acc_of_dom (x₀ := x₀) hθa htdom hx
  have hderiv : deriv (jacobiGramEntry (E := E) p θ a a) t =
      2 * chartMetric x₀ (F q) (jacCov x₀ F ee d q) (fderiv ℝ F q d) :=
    (hasDerivAt_jacobiGramEntry_chart_of_dom (x₀ := x₀) (a := a) htdom hx).deriv
  have hsplit := hDf (fderiv ℝ (fun q ↦ fderiv ℝ F q d) q d)
  have hsplit2 := hDf (christoffelBilin x₀ (F q) (fderiv ℝ F q d) (fderiv ℝ F q d))
  have hlin : chartMetric x₀ (F q) (fderiv ℝ F q ee) (fderiv ℝ (fun q ↦ fderiv ℝ F q d) q d +
      christoffelBilin x₀ (F q) (fderiv ℝ F q d) (fderiv ℝ F q d)) =
      chartMetric x₀ (F q) (fderiv ℝ F q ee) (fderiv ℝ (fun q ↦ fderiv ℝ F q d) q d) +
      chartMetric x₀ (F q) (fderiv ℝ F q ee)
        (christoffelBilin x₀ (F q) (fderiv ℝ F q d) (fderiv ℝ F q d)) := map_add _ _ _
  rw [hderiv]
  linarith

/-- **Jacobi's theorem (no conjugate points before the cut time)** (`_of_dom`). Localizes IC
`det_jacobiGram_pos` (`IntermediateCurvature/Geometry/CutLocus3.lean:621`): `[CompleteSpace M]` is
replaced by `T ∈ geodesicDomain p θ`. Let `dim E = m + 1`, `θ` a unit
vector of `T_pM`, `w` an orthonormal frame of `θ^⊥` and `T θ ∈ segDom` (the radial geodesic is
minimizing on `[0, T]`). Then the Gram determinant of the Jacobi fields `D exp_p(tθ)[t wᵢ]` is
positive for `0 < t < T`; equivalently `D exp_p(tθ)` is invertible. This discharges the
no-conjugate-point hypothesis `hdet` of `jacobiDensity_comparison` up to the cut time. -/
theorem det_jacobiGram_pos_of_dom {m : ℕ} (hdim : Module.finrank ℝ E = m + 1)
    (hθ : @norm (TangentSpace 𝓘(ℝ, E) p) _ θ = 1) {w : Fin m → E}
    (hw : ∀ i j, @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ (w i) (w j) = if i = j then 1 else 0)
    (hwθ : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ (w i) = 0) {T : ℝ}
    (hT : (T • θ : E) ∈ segDom E p) (hdomT : T ∈ geodesicDomain p θ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    0 < (jacobiGram (E := E) p θ w t).det := by
  set D : ℝ → ℝ := fun s ↦ (jacobiGram (E := E) p θ w s).det with hDdef
  have hdomU : ∀ s ∈ Icc (0 : ℝ) T, s ∈ geodesicDomain p θ := fun s hs ↦
    (ordConnected_geodesicDomain p θ).out (zero_mem_geodesicDomain p θ) hdomT hs
  have hDc : ContinuousOn D (Icc 0 T) := by
    refine (continuous_id.matrix_det).comp_continuousOn
      (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_)
    exact fun s hs ↦ (hasDerivAt_jacobiGram (hdomU s hs) i j).continuousAt.continuousWithinAt
  have hgram : ∀ s, jacobiGram (E := E) p θ w s = Matrix.gram ℝ (fun i ↦ (dExp p (s • θ : E)
      (s • w i) : TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (s • θ : E)))) := fun s ↦ by
    ext i j; rfl
  have hDnn : ∀ s, 0 ≤ D s := fun s ↦ by
    simp only [hDdef]; rw [hgram s]; exact Matrix.PosSemidef.det_nonneg (Matrix.posSemidef_gram ℝ _)
  -- positivity for small times
  obtain ⟨δ, hδ, hsmall⟩ : ∃ δ > 0, ∀ s ∈ Ioo 0 δ, 0 < D s := by
    have h1 := tendsto_jacobiDensity_div_pow (E := E) (p := p) (θ := θ) hw
    have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (1 : ℝ) / 2 < jacobiDensity (E := E) p θ w s / s ^ m :=
      h1 (Ioi_mem_nhds (by norm_num))
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h2)
    refine ⟨δ, hδ, fun s hs ↦ ?_⟩
    have h3 := hδ' (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2) hs.1
    have h4 : 0 < jacobiDensity (E := E) p θ w s := by
      have := (lt_trans (by norm_num) h3 : (0 : ℝ) < _)
      exact (div_pos_iff_of_pos_right (pow_pos hs.1 m)).mp this
    exact Real.sqrt_pos.mp h4
  by_contra hneg
  have hDt : D t = 0 := le_antisymm (not_lt.mp hneg) (hDnn t)
  set δ' := min δ t / 2 with hδ'
  have hδ'pos : 0 < δ' := by have := ht.1; positivity
  have hδ'δ : δ' < δ := by have := min_le_left δ t; linarith
  have hδ't : δ' ≤ t := by have := min_le_right δ t; linarith
  set S' := Icc δ' t ∩ {s | D s = 0} with hS'
  have hS'c : IsClosed S' :=
    (hDc.mono (Icc_subset_Icc hδ'pos.le (ht.2.le))).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton (x := (0 : ℝ)))
  have hS'ne : S'.Nonempty := ⟨t, ⟨hδ't, le_rfl⟩, hDt⟩
  have hS'b : BddBelow S' := ⟨δ', fun s hs ↦ hs.1.1⟩
  set t₀ := sInf S' with ht₀
  have ht₀S : t₀ ∈ S' := hS'c.csInf_mem hS'ne hS'b
  have ht₀pos : 0 < t₀ := hδ'pos.trans_le ht₀S.1.1
  have ht₀T : t₀ < T := ht₀S.1.2.trans_lt ht.2
  have hpos : ∀ s ∈ Ioo 0 t₀, 0 < D s := by
    intro s hs
    by_cases hsδ : s < δ
    · exact hsmall s ⟨hs.1, hsδ⟩
    · refine lt_of_le_of_ne (hDnn s) (Ne.symm fun h0 ↦ ?_)
      have hmem : s ∈ S' := ⟨⟨by linarith [not_lt.mp hsδ], hs.2.le.trans ht₀S.1.2⟩, h0⟩
      exact absurd (csInf_le hS'b hmem) (not_le.mpr hs.2)
  -- a null direction at `t₀`
  obtain ⟨c, hc0, hcG⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ht₀S.2
  set a : E := ∑ i, c i • w i with ha
  have hθa : @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ a = 0 := by
    have := inner_sum_smul_right' (V := TangentSpace 𝓘(ℝ, E) p) θ c w
    refine this.trans ?_
    simp [hwθ]
  set φ := jacobiGramEntry (E := E) p θ a a with hφ
  have hφG : ∀ s, φ s = c ⬝ᵥ (jacobiGram (E := E) p θ w s *ᵥ c) := fun s ↦ by
    rw [hgram s]
    exact inner_map_sum_smul (U := TangentSpace 𝓘(ℝ, E) p)
      (V := TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (s • θ : E)))
      ((dExp p (s • θ : E) : TangentSpace 𝓘(ℝ, E) p →L[ℝ] _).comp
        (s • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) p)) :
          TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ] _) c w
  have hφ0 : φ t₀ = 0 := by rw [hφG, hcG, dotProduct_zero]
  have hφpos : ∀ s ∈ Ioo 0 t₀, 0 < φ s := fun s hs ↦ by
    rw [hφG, hgram s]
    have hpd := (Matrix.posSemidef_gram ℝ _).posDef_iff_det_ne_zero.mpr
      (by rw [← hgram s]; exact (hpos s hs).ne')
    have := hpd.dotProduct_mulVec_pos hc0
    simpa using this
  -- the differential inequality near `t₀`
  set γ : ℝ → M := fun s ↦ expMap (E := E) p (s • θ : E) with hγ
  have hγca : ∀ s ∈ Icc (0 : ℝ) T, ContinuousAt γ s := fun s hs ↦
    continuousAt_expMap_smul_of_dom (hdomU s hs)
  have ht₀I : t₀ ∈ Icc (0 : ℝ) T := ⟨ht₀pos.le, ht₀T.le⟩
  have hγc : ContinuousAt γ t₀ := hγca t₀ ht₀I
  set x₀ := γ t₀ with hx₀
  obtain ⟨ρ, hρ, hU⟩ := exists_uniform_isNormalBall (E := E) x₀
  obtain ⟨C₁, hC₁, hC₁ev⟩ := eventually_norm_tangentCoordChange_le (E := E) x₀
  have hUt : ∀ᶠ s in 𝓝 t₀, ∃ e, IsNormalBall E (γ s) ρ e := hγc.eventually hU
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.eventually_nhds_iff.mp hUt
  set t₁ := min (t₀ + min δ₁ (ρ / 2) / 2) T with ht₁
  have ht₀t₁ : t₀ < t₁ := lt_min (by have := lt_min hδ₁ (half_pos hρ); linarith) ht₀T
  have ht₁T : t₁ ≤ T := min_le_right _ _
  have ht₁δ : t₁ - t₀ < min δ₁ (ρ / 2) := by
    have := min_le_left (t₀ + min δ₁ (ρ / 2) / 2) T
    have := lt_min hδ₁ (half_pos hρ)
    linarith
  obtain ⟨e, he⟩ := hδ₁' (show dist t₁ t₀ < δ₁ by
    rw [Real.dist_eq, abs_of_pos (by linarith)]; exact ht₁δ.trans_le (min_le_left _ _))
  set y := γ t₁ with hy
  -- distances along the ray
  have hray : ∀ s ∈ Icc 0 t₁, edist (γ s) y = ENNReal.ofReal (t₁ - s) := fun s hs ↦ by
    rw [hy, hγ]; simp only
    rw [edist_expMap_smul_of_mem_segDom_of_dom hθ hT hdomT ⟨hs.1, hs.2.trans ht₁T⟩
      ⟨ht₀pos.le.trans ht₀t₁.le, ht₁T⟩, abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]
  have htarget : ∀ s ∈ Icc 0 t₁, t₁ - s < ρ → γ s ∈ e.target := fun s hs hsρ ↦ by
    rw [he.target_eq_image, ← he.eball_eq_image hρ le_rfl, Metric.mem_eball, hray s hs]
    exact (ENNReal.ofReal_lt_ofReal_iff hρ).mpr hsρ
  have hx₀e : x₀ ∈ e.target :=
    htarget t₀ ⟨ht₀pos.le, ht₀t₁.le⟩ (by linarith [ht₁δ, min_le_right δ₁ (ρ / 2)])
  -- choose `ε`
  have hev : ∀ᶠ s in 𝓝 t₀, γ s ∈ e.target ∧ γ s ∈ (chartAt E x₀).source ∧
      (∀ v : E, ‖tangentCoordChange 𝓘(ℝ, E) (γ s) x₀ (γ s) v‖ ≤
        C₁ * @norm (TangentSpace 𝓘(ℝ, E) (γ s)) _ v) := by
    have h1 : ∀ᶠ s in 𝓝 t₀, γ s ∈ e.target :=
      hγc.preimage_mem_nhds (e.open_target.mem_nhds hx₀e)
    have h2 : ∀ᶠ s in 𝓝 t₀, γ s ∈ (chartAt E x₀).source :=
      hγc.preimage_mem_nhds ((chartAt E x₀).open_source.mem_nhds
        (mem_chart_source E x₀))
    have h3 := hγc.eventually hC₁ev
    filter_upwards [h1, h2, h3] with s h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨ε₀, hε₀, hε₀'⟩ := Metric.eventually_nhds_iff.mp hev
  set ε := min (ε₀ / 2) (t₀ / 2) with hε
  have hεpos : 0 < ε := by positivity
  have hεt₀ : ε < t₀ := by have := min_le_right (ε₀ / 2) (t₀ / 2); linarith
  have hgood : ∀ s ∈ Icc (t₀ - ε) t₀, γ s ∈ e.target ∧ γ s ∈ (chartAt E x₀).source ∧
      (∀ v : E, ‖tangentCoordChange 𝓘(ℝ, E) (γ s) x₀ (γ s) v‖ ≤
        C₁ * @norm (TangentSpace 𝓘(ℝ, E) (γ s)) _ v) := fun s hs ↦ hε₀' (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2, min_le_left (ε₀ / 2) (t₀ / 2)])
  -- the quadratic bound
  set f := distChart x₀ y e with hf
  set u : ℝ → E := fun s ↦ extChartAt 𝓘(ℝ, E) x₀ (γ s) with hu
  have hne : ∀ s ∈ Icc (t₀ - ε) t₀, γ s ≠ y := fun s hs h ↦ by
    have := hray s ⟨by linarith [hs.1], hs.2.trans ht₀t₁.le⟩
    rw [h, edist_self] at this
    exact (ENNReal.ofReal_pos.mpr (by linarith [hs.2])).ne this
  have hf2 : ∀ s ∈ Icc (t₀ - ε) t₀, ContDiffAt ℝ 2 f (u s) := fun s hs ↦
    contDiffAt_distChart he (hgood s hs).1 (hgood s hs).2.1 (hne s hs)
  have hutgt : ∀ s ∈ Icc (t₀ - ε) t₀, u s ∈ (extChartAt 𝓘(ℝ, E) x₀).target := fun s hs ↦
    (extChartAt 𝓘(ℝ, E) x₀).map_source (by rw [extChartAt_source]; exact (hgood s hs).2.1)
  have huc : ContinuousOn u (Icc (t₀ - ε) t₀) :=
    (continuousOn_extChartAt x₀).comp
      (fun s hs ↦ (hγca s ⟨by linarith [hs.1], hs.2.trans ht₀T.le⟩).continuousWithinAt)
      fun s hs ↦ by
      rw [extChartAt_source]; exact (hgood s hs).2.1
  set B : ℝ → E → ℝ := fun s X ↦ fderiv ℝ (fderiv ℝ f) (u s) X X -
    fderiv ℝ f (u s) (christoffel x₀ (u s) X) with hBdef
  have hBc : ContinuousOn (fun z : ℝ × E ↦ B z.1 z.2)
      (Icc (t₀ - ε) t₀ ×ˢ Metric.sphere (0 : E) 1) := by
    intro z hz
    have hs := hz.1
    have hD1' := (hf2 z.1 hs).fderiv_right (m := 1) (by norm_num)
    have hD2 : ContinuousAt (fderiv ℝ (fderiv ℝ f)) (u z.1) :=
      (hD1'.fderiv_right (m := 0) (by norm_num)).continuousAt
    have hD1 : ContinuousAt (fderiv ℝ f) (u z.1) := hD1'.continuousAt
    have huz : ContinuousWithinAt (fun z : ℝ × E ↦ u z.1)
        (Icc (t₀ - ε) t₀ ×ˢ Metric.sphere (0 : E) 1) z :=
      (huc z.1 hs).comp continuousWithinAt_fst fun z hz ↦ hz.1
    have hΓ : ContinuousWithinAt (fun z : ℝ × E ↦ christoffel x₀ (u z.1) z.2)
        (Icc (t₀ - ε) t₀ ×ˢ Metric.sphere (0 : E) 1) z :=
      (contDiffAt_christoffel (hutgt z.1 hs) z.2).continuousAt.comp_continuousWithinAt
        (f := fun z : ℝ × E ↦ (u z.1, z.2)) (huz.prodMk continuousWithinAt_snd)
    exact (((hD2.comp_continuousWithinAt (f := fun z : ℝ × E ↦ u z.1) huz).clm_apply
      continuousWithinAt_snd).clm_apply continuousWithinAt_snd).sub
      ((hD1.comp_continuousWithinAt (f := fun z : ℝ × E ↦ u z.1) huz).clm_apply hΓ)
  have hBhom : ∀ s ∈ Icc (t₀ - ε) t₀, ∀ (c : ℝ) X, B s (c • X) = c ^ 2 * B s X := by
    intro s hs c X
    simp only [hBdef, map_smul, smul_apply, smul_eq_mul,
      christoffel_smul (hutgt s hs)]
    ring
  obtain ⟨K₀, hK₀⟩ := exists_bound_quadratic isCompact_Icc B hBc hBhom
  have hineq : ∀ s ∈ Ioo (t₀ - ε) t₀, -(2 * |K₀| * C₁ ^ 2) * φ s ≤ deriv φ s := by
    intro s hs
    have hsI : s ∈ Icc (t₀ - ε) t₀ := Ioo_subset_Icc_self hs
    have hs0 : 0 < s := by linarith [hs.1]
    have hkey := deriv_jacobiGramEntry_ge_of_dom (x₀ := x₀) (a := a) hdim hwθ hθ hθa hT hdomT hs0
      (hs.2.trans ht₀t₁) ht₁T rfl he (hgood s hsI).1 (hgood s hsI).2.1 (hpos s ⟨hs0, hs.2⟩)
    have hFs : jacobiMap θ a 0 p x₀ ((0 : ℝ), (0 : ℝ), s) = u s := jacobiMap_zero_eq s
    rw [hFs, christoffelBilin_self (hutgt s hsI)] at hkey
    set S := fderiv ℝ (jacobiMap θ a 0 p x₀) ((0 : ℝ), (0 : ℝ), s) ((1 : ℝ), (0 : ℝ), (0 : ℝ))
      with hSdef
    have hB := hK₀ s hsI S
    have hS : ‖S‖ ≤ C₁ * √(φ s) := by
      rw [hSdef, fderiv_jacobiMap_s_of_dom (hdomU s ⟨hs0.le, hs.2.le.trans ht₀T.le⟩) (hgood s hsI).2.1]
      refine ((hgood s hsI).2.2 _).trans ?_
      exact mul_le_mul_of_nonneg_left (norm_tangentSpace_eq_sqrt _ _).le hC₁.le
    have hS2 : ‖S‖ ^ 2 ≤ C₁ ^ 2 * φ s := by
      have := pow_le_pow_left₀ (norm_nonneg _) hS 2
      rwa [mul_pow, Real.sq_sqrt (hφpos s ⟨hs0, hs.2⟩).le] at this
    have h1 := (abs_le.mp hB).2
    have h2 := mul_le_mul_of_nonneg_left hS2 (abs_nonneg K₀)
    have h3 := mul_le_mul_of_nonneg_right (le_abs_self K₀) (sq_nonneg ‖S‖)
    have hkey' : -2 * B s S ≤ deriv φ s := hkey
    nlinarith
  have hφd : ∀ s ∈ Icc (0 : ℝ) T, HasDerivAt φ (deriv φ s) s := fun s hs ↦
    (jacobi_local (E := E) (hdomU s hs) a a).1.differentiableAt.hasDerivAt
  have hφsub : Icc (t₀ - ε) t₀ ⊆ Icc (0 : ℝ) T := fun s hs ↦
    ⟨by linarith [hs.1], hs.2.trans ht₀T.le⟩
  have hφcont : ContinuousOn φ (Icc (t₀ - ε) t₀) := fun s hs ↦
    (hφd s (hφsub hs)).continuousAt.continuousWithinAt
  have hfin := pos_of_deriv_ge_neg_mul (a := t₀ - ε) (b := t₀) (C := 2 * |K₀| * C₁ ^ 2)
    (by linarith) hφcont (fun s hs ↦ hφd s (hφsub (Ioo_subset_Icc_self hs))) hineq
    (hφpos (t₀ - ε) ⟨by linarith, by linarith⟩)
  rw [hφ0] at hfin
  exact lt_irrefl 0 hfin


end RicciGeometry
