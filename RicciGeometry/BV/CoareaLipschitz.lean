module

public import RicciGeometry.BV.CoareaPointwise

/-!
# Coarea formula, "≥" half, for locally Lipschitz functions (Theorem 6.10)

For `f` locally Lipschitz on an open set `A`, on a connected manifold with Riemannian volume:
`∫_ℝ P({f > t}, A) dt ≤ ∫_A |∇f| dm` (`lintegral_perimeter_levelSets_le`). This is the Lipschitz case of
the inequality `∫ P({f > t}, B) dt ≤ |Df|(B)` of the printed Theorem 6.10 (p. 33, `|Df|(B) = ∫ P({f>t}, B) dt`)
in the form that does not need property (1).

Proof: the ramps `φ_{ε,t} ∘ f` (`ε = 1/(k+1)`) are locally Lipschitz approximations of `χ_{f>t}`, so
`P({f>t}, A) ≤ liminf_k ∫_A |∇(φ_{ε_k,t} ∘ f)|`, with `|∇(φ_{ε,t} ∘ f)| ≤ ε⁻¹ 1_{t<f<t+ε} |∇f|` a.e.;
Tonelli gives `∫ dt ∫_A ε⁻¹ 1_{t<f<t+ε} |∇f| = ∫_A |∇f|` and Fatou's lemma concludes. No measurability of
`t ↦ P({f>t}, A)` is needed for the inequality (lintegral of an arbitrary function).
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
  {μ : Measure M} {A : Set M}

/-- The ramps `φ_{ε_k,t} ∘ f` are an admissible approximation of `χ_{f > t}` on `A`. -/
theorem isLipApprox_ramp (hμ : IsRiemannianVolume n M μ) (hA : IsOpen A) {f : M → ℝ}
    (hf : LocallyLipschitzOn A f) (t : ℝ) :
    IsLipApprox μ ({x | t < f x}.indicator (1 : M → ℝ)) A
      (fun k x ↦ ramp (1 / ((k : ℝ) + 1)) t (f x)) := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  refine ⟨fun k ↦ locallyLipschitzOn_ramp_comp (by positivity) t hf, fun K hKA hK ↦ ?_⟩
  have hKm : MeasurableSet K := hK.measurableSet
  have hS : MeasurableSet (A ∩ f ⁻¹' Ioi t) :=
    (hf.continuousOn.isOpen_inter_preimage hA isOpen_Ioi).measurableSet
  have hχ : AEMeasurable ({x | t < f x}.indicator (1 : M → ℝ)) (μ.restrict K) := by
    refine ((measurable_one.indicator hS).aemeasurable (μ := μ.restrict K)).congr ?_
    refine ae_restrict_of_forall_mem hKm fun x hx ↦ ?_
    by_cases h : t < f x <;> simp [hKA hx, h]
  suffices key : Tendsto (fun k : ℕ ↦ ∫⁻ x in K, ‖ramp (1 / ((k : ℝ) + 1)) t (f x) -
      {x | t < f x}.indicator (1 : M → ℝ) x‖ₑ ∂μ) atTop (𝓝 (∫⁻ x in K, (0 : ℝ≥0∞) ∂μ)) by
    simpa using key
  refine tendsto_lintegral_of_dominated_convergence' (μ := μ.restrict K) (bound := fun _ ↦ 1)
    (f := fun _ ↦ 0) (fun k ↦ ?_) (fun k ↦ ?_)
    (by simpa [lintegral_const, Measure.restrict_apply_univ] using hK.measure_lt_top.ne) ?_
  · have hu : AEMeasurable (fun x ↦ ramp (1 / ((k : ℝ) + 1)) t (f x)) (μ.restrict K) :=
      (((locallyLipschitzOn_ramp_comp (by positivity) t hf).continuousOn.mono hKA).aemeasurable hKm)
    exact (hu.sub hχ).enorm
  · refine Eventually.of_forall fun x ↦ ?_
    have h0 := ramp_nonneg (1 / ((k : ℝ) + 1)) t (f x)
    have h1 := ramp_le_one (1 / ((k : ℝ) + 1)) t (f x)
    have hb : ‖ramp (1 / ((k : ℝ) + 1)) t (f x) - {x | t < f x}.indicator (1 : M → ℝ) x‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      by_cases hx : t < f x
      · rw [Set.indicator_of_mem (show x ∈ {x | t < f x} from hx)]
        simp only [Pi.one_apply]
        constructor <;> linarith
      · rw [Set.indicator_of_notMem (show x ∉ {x | t < f x} from hx)]
        constructor <;> linarith
    show ‖_‖ₑ ≤ 1
    rw [← ofReal_norm_eq_enorm]
    exact (ENNReal.ofReal_le_ofReal hb).trans (by simp)
  · refine Eventually.of_forall fun x ↦ ?_
    have hε : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_const_nhds.congr' ?_
    by_cases hx : t < f x
    · filter_upwards [hε.eventually (gt_mem_nhds (sub_pos.2 hx))] with k hk
      have h1 : ramp (1 / ((k : ℝ) + 1)) t (f x) = 1 := ramp_eq_one (by linarith) (by positivity)
      have h2 : {x | t < f x}.indicator (1 : M → ℝ) x = 1 :=
        Set.indicator_of_mem (show x ∈ {x | t < f x} from hx) _
      rw [h1, h2]; simp
    · refine Eventually.of_forall fun k ↦ ?_
      have h1 : ramp (1 / ((k : ℝ) + 1)) t (f x) = 0 := ramp_eq_zero (not_lt.1 hx) (by positivity)
      have h2 : {x | t < f x}.indicator (1 : M → ℝ) x = 0 :=
        Set.indicator_of_notMem (show x ∉ {x | t < f x} from hx) _
      beta_reduce
      rw [h1, h2]; simp

/-- **Coarea formula, "≥" half, for locally Lipschitz functions** (Theorem 6.10):
`∫_ℝ P({f > t}, A) dt ≤ ∫_A |∇f| dm` for `f` locally Lipschitz on the open set `A`
(connected `M`, Riemannian volume `μ`). The left side is a lower integral (no measurability of
`t ↦ P({f > t}, A)` is needed). -/
theorem lintegral_perimeter_levelSets_le (hμ : IsRiemannianVolume n M μ) (hA : IsOpen A)
    {f : M → ℝ} (hf : LocallyLipschitzOn A f) :
    ∫⁻ t : ℝ, perimeterIn n μ {x | t < f x} A ≤
      ∫⁻ x in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) f x‖ ∂μ := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) with hε
  have hεpos : ∀ k, 0 < ε k := fun k ↦ by positivity
  set F : M → ℝ := A.piecewise f 0 with hF
  have hFm : Measurable F :=
    ContinuousOn.measurable_piecewise hf.continuousOn continuousOn_const hA.measurableSet
  have hFA : ∀ x ∈ A, F x = f x := fun x hx ↦ Set.piecewise_eq_of_mem _ _ _ hx
  set G : M → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ‖rgrad (E := 𝔼 n) f x‖ with hG
  have hGm : AEMeasurable G (μ.restrict A) :=
    (aestronglyMeasurable_norm_rgrad (n := n) f).aemeasurable.ennreal_ofReal
  set g : ℕ → ℝ × M → ℝ≥0∞ := fun k p ↦
    {p : ℝ × M | F p.2 - ε k < p.1 ∧ p.1 < F p.2}.indicator
      (fun p ↦ ENNReal.ofReal (ε k)⁻¹ * G p.2) p with hg
  have hset : ∀ k, MeasurableSet {p : ℝ × M | F p.2 - ε k < p.1 ∧ p.1 < F p.2} := fun k ↦
    (measurableSet_lt ((hFm.comp measurable_snd).sub_const _) measurable_fst).inter
      (measurableSet_lt measurable_fst (hFm.comp measurable_snd))
  have hgm : ∀ k, AEMeasurable (g k) ((volume : Measure ℝ).prod (μ.restrict A)) := fun k ↦
    ((hGm.comp_snd (μ := (volume : Measure ℝ))).const_mul _).indicator (hset k)
  set b : ℕ → ℝ → ℝ≥0∞ := fun k t ↦ ∫⁻ x in A, g k (t, x) ∂μ with hb
  have hbint : ∀ k, ∫⁻ t, b k t = ∫⁻ x in A, G x ∂μ := fun k ↦ by
    simp only [hb]
    rw [lintegral_lintegral_swap (hgm k)]
    refine lintegral_congr fun x ↦ ?_
    have : (fun t ↦ g k (t, x)) =
        (Ioo (F x - ε k) (F x)).indicator (fun _ ↦ ENNReal.ofReal (ε k)⁻¹ * G x) := by
      funext t
      simp only [hg, Set.indicator_apply, mem_setOf_eq, mem_Ioo]
    rw [this, lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo, sub_sub_cancel,
      mul_assoc, mul_comm (G x), ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 (hεpos k).le),
      inv_mul_cancel₀ (hεpos k).ne', ENNReal.ofReal_one, one_mul]
  have hbm : ∀ k, AEMeasurable (b k) volume := fun k ↦ (hgm k).lintegral_prod_right'
  have hP : ∀ t : ℝ, perimeterIn n μ {x | t < f x} A ≤ liminf (fun k ↦ b k t) atTop := by
    intro t
    refine (tvOpen_le_of_isLipApprox (isLipApprox_ramp hμ hA hf t)).trans
      (liminf_le_liminf (Eventually.of_forall fun k ↦ ?_))
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hA.measurableSet,
      ae_mdifferentiableAt_of_locallyLipschitzOn hμ hA hf] with x hxA hxd
    have hcont : ContinuousAt f x := hf.continuousOn.continuousAt (hA.mem_nhds hxA)
    have key := norm_rgrad_ramp_le (n := n) (hεpos k) t hcont hxd
    simp only [hg, Set.indicator_apply, mem_setOf_eq, hFA x hxA, hG]
    by_cases hx : t < f x ∧ f x < t + ε k
    · rw [if_pos hx] at key
      rw [if_pos ⟨by linarith [hx.2], hx.1⟩, ← ENNReal.ofReal_mul (inv_nonneg.2 (hεpos k).le)]
      exact ENNReal.ofReal_le_ofReal key
    · rw [if_neg hx] at key
      have : ‖rgrad (E := 𝔼 n) (fun z ↦ ramp (ε k) t (f z)) x‖ = 0 := le_antisymm key (norm_nonneg _)
      rw [this, ENNReal.ofReal_zero]
      exact bot_le
  calc ∫⁻ t, perimeterIn n μ {x | t < f x} A ≤ ∫⁻ t, liminf (fun k ↦ b k t) atTop :=
        lintegral_mono hP
    _ ≤ liminf (fun k ↦ ∫⁻ t, b k t) atTop := lintegral_liminf_le' hbm
    _ = ∫⁻ x in A, G x ∂μ := by simp [hbint, liminf_const]

end RicciGeometry
