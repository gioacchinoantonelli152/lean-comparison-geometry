module

public import RicciGeometry.BV.Compactness
public import RicciGeometry.Comparison.PolarPerimeterPushforward

/-!
# Existence of isoperimetric sets on compact manifolds

Lecture notes, Exercise 6.11 (p. 35).

* `isoProfile`: the isoperimetric profile `I(v) = inf { P(E, M) : E measurable, m(E) = v }` in `[0, ∞]`.
* `exists_eball_measure_eq`: on a compact connected Riemannian manifold of dimension `m + 1`, every value
  `V < m(M)` is the volume of a distance ball (null spheres and the intermediate value argument by the
  supremum of the radii with `m(B_r) ≤ V`).
* `exists_isoperimetric_set` (Exercise 6.11): for `n ≥ 1` and `0 < v < m(M)` there is a measurable `E` with
  `m(E) = v` and `I(v) = P(E, M)`. Proof: a minimizing sequence, compactness
  (`exists_subseq_tendsto_of_measure_add_perimeter_le`, `K = M`), `m(E) = v` from `L¹` convergence and
  `P(E) ≤ liminf P(E_k) = I(v)` from lower semicontinuity. If `I(v) = ∞` any set of volume `v` is a minimizer.

Readings: the statement needs `0 < n` (a compact connected `0`-manifold is a point), `E` ranges over
measurable sets, `I(v) ∈ [0, ∞]`, and `M` is connected (author's convention).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Def

variable {M : Type u} [EMetricSpace M] [MeasurableSpace M]
variable (n : ℕ) [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- The isoperimetric profile `I(v) = inf { P(E, M) : E measurable, m(E) = v }` in `[0, ∞]`. -/
def isoProfile (μ : Measure M) (v : ℝ) : ℝ≥0∞ :=
  ⨅ (F : Set M) (_ : MeasurableSet F) (_ : μ F = ENNReal.ofReal v), perimeterIn n μ F univ

end Def

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {μ : Measure M}

/-- On a compact connected Riemannian manifold of dimension `n ≥ 1`, every `V < m(M)` is the volume of an
open distance ball `B_r(p)`, `r ≥ 0` (null spheres and the supremum of the admissible radii). -/
theorem exists_eball_measure_eq [CompactSpace M] (hn : 0 < n) (hμ : IsRiemannianVolume n M μ)
    {V : ℝ≥0∞} (hV : V < μ univ) :
    ∃ (p : M) (r : ℝ), 0 ≤ r ∧ μ (eball p (ENNReal.ofReal r)) = V := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : Nonempty M := by
    rcases isEmpty_or_nonempty M with h | h
    · exact absurd hV (by simp [Set.univ_eq_empty_iff.2 h])
    · exact h
  obtain ⟨p⟩ := ‹Nonempty M›
  have hfin : ∀ t : ℝ, μ (eball p (ENNReal.ofReal t)) ≠ ⊤ := measure_eball_ne_top_aux hμ p
  have hball_mono : ∀ {r s : ℝ}, r ≤ s →
      eball p (ENNReal.ofReal r) ⊆ eball p (ENNReal.ofReal s) := fun {r s} hrs x hx ↦
    lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal hrs)
  -- a radius whose ball is everything
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ x : M, x ∈ eball p (ENNReal.ofReal D) := by
    have hg : Continuous fun x : M ↦ (edist x p).toReal :=
      ENNReal.continuousOn_toReal.comp_continuous (continuous_id.edist continuous_const)
        fun x ↦ edist_ne_top_of_connectedSpace x p
    obtain ⟨x0, -, hx0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.continuousOn
    refine ⟨(edist x0 p).toReal + 1, fun x ↦ ?_⟩
    have h1 : (edist x p).toReal ≤ (edist x0 p).toReal := hx0 (mem_univ x)
    have h2 : edist x p = ENNReal.ofReal (edist x p).toReal :=
      (ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace x p)).symm
    show edist x p < _
    rw [h2]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  set T : Set ℝ := {r | 0 ≤ r ∧ μ (eball p (ENNReal.ofReal r)) ≤ V} with hT
  have hT0 : (0 : ℝ) ∈ T := by
    refine ⟨le_rfl, ?_⟩
    simp
  have hTD : ∀ r ∈ T, r ≤ D := by
    intro r hr
    by_contra hlt
    rw [not_le] at hlt
    have : μ univ ≤ μ (eball p (ENNReal.ofReal r)) :=
      measure_mono fun x _ ↦ hball_mono hlt.le (hD x)
    exact absurd (this.trans hr.2) (not_le.2 hV)
  have hbdd : BddAbove T := ⟨D, hTD⟩
  set r : ℝ := sSup T with hr
  have hr0 : 0 ≤ r := le_csSup hbdd hT0
  refine ⟨p, r, hr0, le_antisymm ?_ ?_⟩
  · -- `≤ V`: the ball is the increasing union of balls with radii in `T`
    obtain ⟨u, hum, hut, huT⟩ := exists_seq_tendsto_sSup (⟨0, hT0⟩ : T.Nonempty) hbdd
    have hmono : Monotone fun k ↦ eball p (ENNReal.ofReal (u k)) := fun a b hab ↦
      hball_mono (hum hab)
    have hlim := tendsto_measure_iUnion_atTop (μ := μ) hmono
    have hsub : eball p (ENNReal.ofReal r) ⊆ ⋃ k, eball p (ENNReal.ofReal (u k)) := by
      intro x hx
      have h1 : Tendsto (fun k ↦ ENNReal.ofReal (u k)) atTop (𝓝 (ENNReal.ofReal r)) :=
        (ENNReal.continuous_ofReal.tendsto r).comp hut
      obtain ⟨k, hk⟩ := (h1.eventually (lt_mem_nhds (show edist x p < ENNReal.ofReal r from hx))).exists
      exact mem_iUnion.2 ⟨k, hk⟩
    refine (measure_mono hsub).trans (le_of_tendsto' hlim fun k ↦ (huT k).2)
  · -- `V ≤`: the closed ball is the decreasing intersection of larger balls
    have hnot : ∀ k : ℕ, V < μ (eball p (ENNReal.ofReal (r + 1 / ((k : ℝ) + 1)))) := by
      intro k
      by_contra hle
      rw [not_lt] at hle
      have hmem : r + 1 / ((k : ℝ) + 1) ∈ T := ⟨by positivity, hle⟩
      have := le_csSup hbdd hmem
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    set s : ℕ → Set M := fun k ↦ eball p (ENNReal.ofReal (r + 1 / ((k : ℝ) + 1))) with hs
    have hanti : Antitone s := fun a b hab ↦ hball_mono (by
      have : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hab)
      linarith)
    have hlim := tendsto_measure_iInter_atTop (μ := μ) (s := s)
      (fun k ↦ isOpen_eball.measurableSet.nullMeasurableSet) hanti ⟨0, hfin _⟩
    have h1 : V ≤ μ (⋂ k, s k) := ge_of_tendsto' hlim fun k ↦ (hnot k).le
    have hsub : (⋂ k, s k) ⊆ closedEBall p (ENNReal.ofReal r) := by
      intro x hx
      have h2 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (r + 1 / ((k : ℝ) + 1))) atTop
          (𝓝 (ENNReal.ofReal r)) := by
        simpa using ENNReal.tendsto_ofReal
          (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto
            (fun k : ℕ ↦ r + 1 / ((k : ℝ) + 1)) atTop (𝓝 (r + 0)))
      exact ge_of_tendsto' h2 fun k ↦ (mem_iInter.1 hx k).le
    exact h1.trans ((measure_mono hsub).trans
      (measure_closedEBall_eq_measure_eball hμ p hr0).le)

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M] [EMetricSpace M] [BorelSpace M] in
/-- `‖a‖ ≤ ‖b‖ + ‖a - b‖` in `L¹`. -/
theorem lintegral_enorm_le_add_sub {a b : M → ℝ} (hb : AEMeasurable b μ) :
    ∫⁻ x, ‖a x‖ₑ ∂μ ≤ ∫⁻ x, ‖b x‖ₑ ∂μ + ∫⁻ x, ‖a x - b x‖ₑ ∂μ := by
  rw [← lintegral_add_left' hb.enorm]
  refine lintegral_mono fun x ↦ ?_
  calc ‖a x‖ₑ = ‖b x + (a x - b x)‖ₑ := by congr 1; ring
    _ ≤ _ := enorm_add_le _ _

/-- **Exercise 6.11** (p. 35): existence of isoperimetric sets on compact manifolds. -/
theorem exists_isoperimetric_set [CompactSpace M] (hn : 0 < n) (hμ : IsRiemannianVolume n M μ)
    {v : ℝ} (hv0 : 0 < v) (hv : ENNReal.ofReal v < μ univ) :
    ∃ E : Set M, MeasurableSet E ∧ μ E = ENNReal.ofReal v ∧
      isoProfile n μ v = perimeterIn n μ E univ := by
  obtain ⟨p, r, hr, hE0⟩ := exists_eball_measure_eq hn hμ hv
  have hle : ∀ F : Set M, MeasurableSet F → μ F = ENNReal.ofReal v →
      isoProfile n μ v ≤ perimeterIn n μ F univ := fun F hF hFV ↦
    iInf_le_of_le F (iInf_le_of_le hF (iInf_le_of_le hFV le_rfl))
  by_cases hI : isoProfile n μ v = ⊤
  · refine ⟨eball p (ENNReal.ofReal r), isOpen_eball.measurableSet, hE0,
      le_antisymm (hle _ isOpen_eball.measurableSet hE0) ?_⟩
    rw [hI]
    exact le_top
  have hIlt : isoProfile n μ v < ⊤ := lt_top_iff_ne_top.2 hI
  have key : ∀ t : ℝ≥0∞, isoProfile n μ v < t →
      ∃ F : Set M, MeasurableSet F ∧ μ F = ENNReal.ofReal v ∧ perimeterIn n μ F univ < t := by
    intro t ht
    simp only [isoProfile, iInf_lt_iff] at ht
    obtain ⟨F, hF, hFV, h⟩ := ht
    exact ⟨F, hF, hFV, h⟩
  have hε : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ 0 := fun k ↦
    ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  have hex : ∀ k : ℕ, ∃ F : Set M, MeasurableSet F ∧ μ F = ENNReal.ofReal v ∧
      perimeterIn n μ F univ < isoProfile n μ v + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun k ↦
    key _ (ENNReal.lt_add_right hI (hε k))
  choose F hFm hFV hFp using hex
  have hε1 : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ 1 := fun k ↦
    ENNReal.inv_le_one.2 (by exact_mod_cast Nat.succ_pos k)
  have hfin : ∀ k, HasFinitePerimeter n μ (F k) := fun k ↦ by
    refine hasFinitePerimeter_iff.2 ⟨hFm k, by rw [hFV]; exact ENNReal.ofReal_lt_top, ?_⟩
    have h3 : isoProfile n μ v + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ isoProfile n μ v + 1 :=
      add_le_add le_rfl (hε1 k)
    exact (hFp k).trans_le (h3.trans_lt (ENNReal.add_lt_top.2 ⟨hIlt, ENNReal.one_lt_top⟩)).le
  have hb : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ k, μ (F k) + perimeter n μ (F k) ≤
      C := by
    refine ⟨ENNReal.ofReal v + (isoProfile n μ v + 1),
      ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.add_lt_top.2 ⟨hIlt, ENNReal.one_lt_top⟩⟩,
      fun k ↦ add_le_add (hFV k).le ((hFp k).le.trans (add_le_add le_rfl (hε1 k)))⟩
  obtain ⟨G, hG, φ, hφ, hconv⟩ := exists_subseq_tendsto_of_measure_add_perimeter_le (n := n) hμ hfin hb
  have hconvU : Tendsto (fun k ↦ ∫⁻ x, ‖(F (φ k)).indicator (1 : M → ℝ) x - G.indicator (1 : M → ℝ) x‖ₑ ∂μ)
      atTop (𝓝 0) := by
    simpa using hconv univ isCompact_univ
  have hmG : AEMeasurable (G.indicator (1 : M → ℝ)) μ := (measurable_one.indicator hG.1).aemeasurable
  have hmF : ∀ k, AEMeasurable ((F k).indicator (1 : M → ℝ)) μ := fun k ↦
    (measurable_one.indicator (hFm k)).aemeasurable
  have hGmeas := lintegral_enorm_indicator_one (μ := μ) hG.1
  have h1 : ∀ k, μ G ≤ ENNReal.ofReal v + ∫⁻ x, ‖(F (φ k)).indicator (1 : M → ℝ) x -
      G.indicator (1 : M → ℝ) x‖ₑ ∂μ := fun k ↦ by
    have := lintegral_enorm_le_add_sub (μ := μ) (a := G.indicator (1 : M → ℝ))
      (b := (F (φ k)).indicator (1 : M → ℝ)) (hmF _)
    rw [hGmeas, lintegral_enorm_indicator_one (hFm _), hFV] at this
    refine this.trans (add_le_add le_rfl (le_of_eq ?_))
    exact lintegral_congr fun x ↦ enorm_sub_rev _ _
  have h2 : ∀ k, ENNReal.ofReal v ≤ μ G + ∫⁻ x, ‖(F (φ k)).indicator (1 : M → ℝ) x -
      G.indicator (1 : M → ℝ) x‖ₑ ∂μ := fun k ↦ by
    have := lintegral_enorm_le_add_sub (μ := μ) (a := (F (φ k)).indicator (1 : M → ℝ))
      (b := G.indicator (1 : M → ℝ)) hmG
    rwa [hGmeas, lintegral_enorm_indicator_one (hFm _), hFV] at this
  have hμG : μ G = ENNReal.ofReal v := by
    have hl1 : Tendsto (fun k ↦ ENNReal.ofReal v + ∫⁻ x, ‖(F (φ k)).indicator (1 : M → ℝ) x -
        G.indicator (1 : M → ℝ) x‖ₑ ∂μ) atTop (𝓝 (ENNReal.ofReal v)) := by
      simpa using tendsto_const_nhds.add hconvU
    have hl2 : Tendsto (fun k ↦ μ G + ∫⁻ x, ‖(F (φ k)).indicator (1 : M → ℝ) x -
        G.indicator (1 : M → ℝ) x‖ₑ ∂μ) atTop (𝓝 (μ G)) := by
      simpa using tendsto_const_nhds.add hconvU
    exact le_antisymm (ge_of_tendsto' hl1 h1) (ge_of_tendsto' hl2 h2)
  -- lower semicontinuity
  have hloc : ∀ k, LocallyIntegrable ((F (φ k)).indicator (1 : M → ℝ)) μ := fun k ↦
    (hfin (φ k)).2.1.locallyIntegrable
  have hlsc := tvOpen_le_liminf (n := n) (μ := μ) (A := univ) isOpen_univ hloc
    (f := G.indicator (1 : M → ℝ)) fun K _ hK ↦ hconv K hK
  have hεt : Tendsto (fun k ↦ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hseq : Tendsto (fun k ↦ isoProfile n μ v + ((φ k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop
      (𝓝 (isoProfile n μ v)) := by
    simpa using tendsto_const_nhds.add (hεt.comp hφ.tendsto_atTop)
  have hPG : perimeterIn n μ G univ ≤ isoProfile n μ v := by
    refine hlsc.trans ?_
    rw [← hseq.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun k ↦ (hFp (φ k)).le)
  exact ⟨G, hG.1, hμG, le_antisymm (hle G hG.1 hμG) hPG⟩

end RicciGeometry
