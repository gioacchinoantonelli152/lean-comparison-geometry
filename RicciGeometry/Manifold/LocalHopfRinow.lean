module

public import RicciGeometry.Manifold.LocalGeodesic
public import RicciGeometry.Manifold.LocalHopfRinowMetric

/-!
# Local Hopf-Rinow, Riemannian part

Localizations of
IC `exists_expMap_smul_eq_of_edist_eq` and `exists_expMap_eq_edist`
(`IntermediateCurvature/Geometry/HopfRinowRiemannianComplete.lean`) in which completeness of `M`
and connectedness are replaced by compactness of the ball `B̄_{d(x,y)}(y)`.

* `exists_expMap_smul_eq_of_edist_eq_of_isCompact`: a shortest path inside a compact set is a radial
  geodesic `τ ↦ exp_{σ 0}(τ v)`, defined on `[0, D]`;
* `exists_expMap_eq_edist_of_isCompact`: minimizing geodesics (local Hopf-Rinow).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric IntermediateCurvature
open scoped Manifold ContDiff Topology ENNReal

namespace RicciGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M]

/-- A metric shortest path `σ` on `[0, D]`, `D > 0`, with values in a compact set `K`, is a radial
geodesic `τ ↦ exp_{σ 0}(τ v)` defined on `[0, D]`.

Localizes IC `exists_expMap_smul_eq_of_edist_eq`
(`IntermediateCurvature/Geometry/HopfRinowRiemannianComplete.lean:356`): the global domain facts
`geodesicDomain_eq_univ` are replaced by the compact-set extension of
`mem_geodesicDomain_of_isCompact` and `neg_mem_geodesicDomain_of_isCompact`, and the output carries
the domain statement `τ ∈ geodesicDomain (σ 0) v`. -/
theorem exists_expMap_smul_eq_of_edist_eq_of_isCompact {σ : ℝ → M} {D : ℝ} (hD : 0 < D)
    (hσ : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 D, edist (σ s) (σ t) = ENNReal.ofReal |s - t|)
    {K : Set M} (hK : IsCompact K) (hσK : ∀ s ∈ Icc 0 D, σ s ∈ K) :
    ∃ v : E, ∀ τ ∈ Icc 0 D,
      τ ∈ geodesicDomain (σ 0) v ∧ expMap (E := E) (σ 0) (τ • v : E) = σ τ := by
  have hgeo := isGeodesicOn_of_edist_eq (E := E) hσ
  set t₁ := D / 2 with ht₁def
  have ht₁ : t₁ ∈ Ioo 0 D := ⟨by positivity, by linarith⟩
  set y := σ t₁ with hy
  set w₁ := curveVel E σ t₁ with hw₁
  have hfrom : IsGeodesicFrom y w₁ ((fun τ ↦ t₁ + 1 * τ) ⁻¹' Ioo 0 D)
      (fun τ ↦ σ (t₁ + 1 * τ)) :=
    { isOpen := isOpen_preimage_affine isOpen_Ioo t₁ 1
      isPreconnected := isPreconnected_preimage_affine isPreconnected_Ioo t₁ 1
      zero_mem := by
        show t₁ + 1 * 0 ∈ Ioo 0 D
        rw [mul_zero, add_zero]
        exact ht₁
      isGeodesicOn := hgeo.comp_affine t₁ 1
      apply_zero := by
        show σ (t₁ + 1 * 0) = σ t₁
        rw [mul_zero, add_zero]
      hasMFDerivAt := hasMFDerivAt_comp_affine (hgeo.hasMFDerivAt ht₁) (by ring) (one_smul ℝ _) }
  set g := geodesic y w₁ with hg
  have hI : ∀ τ : ℝ, -t₁ < τ → τ < D - t₁ → τ ∈ (fun τ ↦ t₁ + 1 * τ) ⁻¹' Ioo 0 D := fun τ h1 h2 ↦ by
    show t₁ + 1 * τ ∈ Ioo 0 D
    constructor <;> linarith
  have hIoo : ∀ τ : ℝ, -t₁ < τ → τ < D - t₁ → σ (t₁ + τ) = g τ := fun τ h1 h2 ↦ by
    have := hfrom.eqOn_geodesic (hI τ h1 h2)
    simpa only [one_mul] using this
  have hdomI : ∀ τ : ℝ, -t₁ < τ → τ < D - t₁ → τ ∈ geodesicDomain y w₁ := fun τ h1 h2 ↦
    hfrom.subset_geodesicDomain (hI τ h1 h2)
  have hfwd : D - t₁ ∈ geodesicDomain y w₁ :=
    mem_geodesicDomain_of_isCompact (E := E) y w₁ (by linarith)
      (fun t h0 hb ↦ hdomI t (by linarith) hb) hK
      (fun t h0 hb ↦ by
        show g t ∈ K
        rw [← hIoo t (by linarith) hb]
        exact hσK _ ⟨by linarith, by linarith⟩)
  have hbwd : -t₁ ∈ geodesicDomain y w₁ :=
    neg_mem_geodesicDomain_of_isCompact (E := E) y w₁ (by linarith)
      (fun t h0 hb ↦ hdomI t h0 (by linarith)) hK
      (fun t h0 hb ↦ by
        show g t ∈ K
        rw [← hIoo t h0 (by linarith)]
        exact hσK _ ⟨by linarith, by linarith⟩)
  have hdomIcc : ∀ τ ∈ Icc (-t₁) (D - t₁), τ ∈ geodesicDomain y w₁ := fun τ hτ ↦ by
    rcases hτ.1.eq_or_lt with h | h
    · rw [← h]; exact hbwd
    rcases hτ.2.eq_or_lt with h' | h'
    · rw [h']; exact hfwd
    exact hdomI τ h h'
  have hσc : ContinuousOn σ (Icc 0 D) := by
    have hlip : LipschitzOnWith 1 σ (Icc 0 D) := fun s hs t ht ↦ by
      rw [hσ s hs t ht, ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
    exact hlip.continuousOn
  have hgc : ContinuousOn g (Icc (-t₁) (D - t₁)) := fun τ hτ ↦
    (((isGeodesicOn_geodesic y w₁) τ (hdomIcc τ hτ) (g τ) (mem_chart_source E _)).continuousAt
      ).continuousWithinAt
  have hσg : ∀ τ ∈ Icc (-t₁) (D - t₁), σ (t₁ + τ) = g τ := by
    have hIoo' : EqOn (fun τ ↦ σ (t₁ + τ)) g (Ioo (-t₁) (D - t₁)) := fun τ hτ ↦
      hIoo τ hτ.1 hτ.2
    have hc1 : ContinuousOn (fun τ ↦ σ (t₁ + τ)) (Icc (-t₁) (D - t₁)) :=
      hσc.comp (continuous_const.add continuous_id).continuousOn fun τ hτ ↦
        ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    exact hIoo'.of_subset_closure hc1 hgc Ioo_subset_Icc_self
      (by rw [closure_Ioo (by linarith)])
  set Q : TangentBundle 𝓘(ℝ, E) M := ⟨y, w₁⟩ with hQ
  have hshift := isGeodesicFrom_shift (q := Q) (s := -t₁) hbwd
  have hp : (geodesicFlow Q (-t₁)).1 = σ 0 := by
    have := hσg (-t₁) ⟨le_rfl, by linarith⟩
    rw [show t₁ + -t₁ = 0 by ring] at this
    exact this.symm
  have hdomτ : ∀ τ ∈ Icc 0 D,
      τ ∈ geodesicDomain (geodesicFlow Q (-t₁)).1 (geodesicFlow Q (-t₁)).2 := fun τ hτ ↦
    (mem_geodesicDomain_geodesicFlow_iff (q := Q) hbwd).mpr
      (hdomIcc _ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  refine ⟨(geodesicFlow Q (-t₁)).2, fun τ hτ ↦ ?_⟩
  have hτ' : -t₁ + τ ∈ Icc (-t₁) (D - t₁) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have h1 : expMap (E := E) (geodesicFlow Q (-t₁)).1 (τ • (geodesicFlow Q (-t₁)).2 : E) =
      g (-t₁ + τ) :=
    (expMap_smul (hdomτ τ hτ)).trans (geodesic_geodesicFlow (q := Q) hbwd (hdomIcc _ hτ'))
  rw [← hp]
  refine ⟨hdomτ τ hτ, h1.trans ?_⟩
  rw [← hσg (-t₁ + τ) hτ']
  congr 1
  ring

/-- **Local Hopf-Rinow.** If `B̄_{d(x,y)}(y)` is compact (`d(x,y) < ∞`), there is a minimizing
geodesic `t ↦ exp_x(t v)`, `t ∈ [0,1]`, from `x` to `y`; no completeness, no connectedness. The
geodesic is defined on `[0,1]` (`1 ∈ geodesicDomain x v`).

Localizes IC `exists_expMap_eq_edist`
(`IntermediateCurvature/Geometry/HopfRinowRiemannianComplete.lean:418`); the metric input is
`exists_shortestPath_of_isCompact` and the geodesic input is
`exists_expMap_smul_eq_of_edist_eq_of_isCompact`. -/
theorem exists_expMap_eq_edist_of_isCompact {x y : M}
    (hxy : edist x y ≠ ⊤) (hK : IsCompact (closedEBall y (edist x y))) :
    ∃ v : E, (1 : ℝ) ∈ geodesicDomain x v ∧ expMap (E := E) x v = y ∧
      edist x y = ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, E) x) _ v) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, edist x (expMap (E := E) x (t • v : E)) =
        ENNReal.ofReal (t * @norm (TangentSpace 𝓘(ℝ, E) x) _ v) := by
  obtain ⟨σ, hσ0, hσD, hσK, hσ⟩ :=
    exists_shortestPath_of_isCompact (isLengthSpace_of_isRiemannianManifold 𝓘(ℝ, E) M) hxy hK
  set D := (edist x y).toReal with hD
  have hDe : edist x y = ENNReal.ofReal D := (ENNReal.ofReal_toReal hxy).symm
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  rcases hD0.lt_or_eq with hDpos | hD0'
  · obtain ⟨v, hv⟩ := exists_expMap_smul_eq_of_edist_eq_of_isCompact (E := E) hDpos hσ hK
      hσK
    rw [hσ0] at hv
    have hdist : ∀ τ ∈ Icc 0 D, edist x (σ τ) = ENNReal.ofReal τ := fun τ hτ ↦ by
      have := hσ 0 ⟨le_rfl, hD0⟩ τ hτ
      rw [hσ0, zero_sub, abs_neg, abs_of_nonneg hτ.1] at this
      exact this
    obtain ⟨r, hr, e, he⟩ := exists_isNormalBall (E := E) x
    set c := @norm (TangentSpace 𝓘(ℝ, E) x) _ v with hc
    have hc0 : 0 ≤ c := @norm_nonneg (TangentSpace 𝓘(ℝ, E) x) _ v
    have hnorm : ∀ a : ℝ, 0 ≤ a → @norm (TangentSpace 𝓘(ℝ, E) x) _ (a • v : E) = a * c :=
      fun a ha ↦ by
        have e1 := norm_smul (β := TangentSpace 𝓘(ℝ, E) x) a v
        rw [Real.norm_eq_abs, abs_of_nonneg ha] at e1
        exact e1
    set τ := min D (r / (c + 1)) / 2 with hτ
    have hτpos : 0 < τ := by positivity
    have hτD : τ ≤ D := by have := min_le_left D (r / (c + 1)); linarith
    have hτc : τ * c < r := by
      have h1 : τ ≤ r / (c + 1) / 2 := by have := min_le_right D (r / (c + 1)); linarith
      have h2 : r / (c + 1) / 2 * c < r := by
        rw [div_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
      calc τ * c ≤ r / (c + 1) / 2 * c := mul_le_mul_of_nonneg_right h1 hc0
        _ < r := h2
    have hmem : (τ • v : E) ∈ tangentBall E x r :=
      mem_tangentBall_iff_norm.mpr ((hnorm τ hτpos.le).trans_lt hτc)
    have h1 := he.riemannianEDist_expMap hmem
    rw [hnorm τ hτpos.le, (hv τ ⟨hτpos.le, hτD⟩).2, ← IsRiemannianManifold.out,
      hdist τ ⟨hτpos.le, hτD⟩] at h1
    have hc1 : c = 1 := by
      have := (ENNReal.ofReal_eq_ofReal_iff hτpos.le (by positivity)).mp h1
      have h3 : τ * (c - 1) = 0 := by linarith
      rcases mul_eq_zero.mp h3 with h4 | h4
      · linarith
      · linarith
    refine ⟨D • v, ?_, ?_, ?_, fun t ht ↦ ?_⟩
    · have := (hv D ⟨hD0, le_rfl⟩).1
      exact (mem_geodesicDomain_smul_iff (p := x) (v := v) D 1).mpr (by rwa [mul_one])
    · rw [(hv D ⟨hD0, le_rfl⟩).2, hσD]
    · rw [hDe, hnorm D hD0, hc1, mul_one]
    · have htD : t * D ∈ Icc 0 D := ⟨mul_nonneg ht.1 hD0, by nlinarith [ht.2]⟩
      have e1 : (t • (D • v) : E) = (t * D) • v := smul_smul t D v
      rw [e1, (hv (t * D) htD).2, hdist (t * D) htD]
      exact congrArg ENNReal.ofReal (by rw [hnorm D hD0, hc1, mul_one])
  · have hpq : x = y := by
      have : edist x y = 0 := by rw [hDe, ← hD0', ENNReal.ofReal_zero]
      exact edist_eq_zero.mp this
    subst hpq
    refine ⟨0, zero_mem_expDomain x, expMap_zero x, ?_, fun t _ ↦ ?_⟩
    · rw [edist_self]
      exact (ENNReal.ofReal_eq_zero.mpr (le_of_eq (@norm_zero (TangentSpace 𝓘(ℝ, E) x) _))).symm
    · have e1 : (t • (0 : E) : E) = 0 := smul_zero t
      rw [e1, show expMap (E := E) x (0 : E) = x from expMap_zero x, edist_self]
      exact (ENNReal.ofReal_eq_zero.mpr (by
        rw [show @norm (TangentSpace 𝓘(ℝ, E) x) _ (0 : E) = 0 from
          @norm_zero (TangentSpace 𝓘(ℝ, E) x) _, mul_zero])).symm

end RicciGeometry
