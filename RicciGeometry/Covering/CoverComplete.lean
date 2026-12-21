module

public import RicciGeometry.Covering.RiemannianCover
public import RicciGeometry.Covering.LengthLemma

/-!
# Completeness of a Riemannian cover

If `pr : M' → M` is a Riemannian covering and `M` is complete, then `M'` is complete.
A Cauchy sequence in `M'` projects to a Cauchy sequence (`pr` is `1`-Lipschitz, length lemma); the
tail lies in a single sheet over an evenly covered neighbourhood of the limit, because points at
distance `< δ` are joined by a `C¹` path of length `< δ`, which stays over the neighbourhood and so,
by connectedness of the interval, in one sheet.
-/

@[expose] public section

noncomputable section

open MeasureTheory Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u v

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
  {M' : Type v} [EMetricSpace M'] [ChartedSpace (𝔼 n) M'] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M']
  [RiemannianBundle (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M']

/-- A Riemannian covering is `1`-Lipschitz for the Riemannian distances. -/
theorem IsRiemannianCover.lipschitzWith_one {pr : M' → M} (hpr : IsRiemannianCover (n := n) pr) :
    LipschitzWith 1 pr :=
  LipschitzWith.of_edist_le fun a b ↦ by
    simpa using edist_le_of_inner_mfderiv
      (hpr.isLocalDiffeomorph.contMDiff.of_le (by exact_mod_cast le_top)) hpr.inner_mfderiv a b

/-- Points of a `C¹` path of length `< δ` stay within `δ` of its starting point. -/
theorem edist_lt_of_pathELength_lt {γ : ℝ → M'} (hγ : CMDiff[Icc 0 1] 1 γ)
    {δ : ℝ≥0∞} (hl : pathELength 𝓘(ℝ, 𝔼 n) γ 0 1 < δ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    edist (γ t) (γ 0) < δ := by
  have h1 : CMDiff[Icc 0 t] 1 γ := hγ.mono (Icc_subset_Icc_right ht.2)
  have h2 := riemannianEDist_le_pathELength (I := 𝓘(ℝ, 𝔼 n)) h1 rfl rfl ht.1
  rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, 𝔼 n))] at h2
  rw [edist_comm]
  exact lt_of_le_of_lt (h2.trans (pathELength_mono (le_refl _) ht.2)) hl

/-- **Completeness of a Riemannian cover.** If `M` is complete, so is every Riemannian cover `M'`. -/
theorem IsRiemannianCover.completeSpace [CompleteSpace M] {pr : M' → M}
    (hpr : IsRiemannianCover (n := n) pr) : CompleteSpace M' := by
  classical
  refine EMetric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpr1 := hpr.lipschitzWith_one
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (hpr1.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨hdisc, U, hyU, hU, -, H, hH⟩ := hpr.isCoveringMap y
  obtain ⟨ε₀, hε₀, hball⟩ := EMetric.isOpen_iff.mp hU y hyU
  have hδ : 0 < ε₀ / 2 := ENNReal.half_pos hε₀.ne'
  have hsum : ε₀ / 2 + ε₀ / 2 = ε₀ := ENNReal.add_halves ε₀
  obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp hu _ hδ
  have e1 := EMetric.tendsto_nhds.mp hy _ hδ
  have e1' : ∀ᶠ k in atTop, edist (pr (u k)) y < ε₀ / 2 := e1
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp e1'
  set K := max N N1 with hK
  have hmemU : ∀ k, N1 ≤ k → pr (u k) ∈ U := fun k hk ↦
    hball (lt_of_lt_of_le (hN1 k hk) ((le_self_add : ε₀ / 2 ≤ ε₀ / 2 + ε₀ / 2).trans_eq hsum) : edist (pr (u k)) y < ε₀)
  -- sheet constancy
  have hsheet : ∀ k (hk : K ≤ k),
      (H ⟨u k, hmemU k ((le_max_right _ _).trans hk)⟩).2 =
        (H ⟨u K, hmemU K (le_max_right _ _)⟩).2 := by
    intro k hk
    have hKN : N ≤ K := le_max_left _ _
    have hKN1 : N1 ≤ K := le_max_right _ _
    have hkN1 : N1 ≤ k := hKN1.trans hk
    obtain ⟨γ, h0, h1, hγ, hl⟩ := exists_lt_of_riemannianEDist_lt (I := 𝓘(ℝ, 𝔼 n))
      (x := u K) (y := u k)
      (r := ε₀ / 2) (by
        rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, 𝔼 n))]; exact hN K hKN k (hKN.trans hk))
    have hγc : ContinuousOn γ (Icc 0 1) := hγ.continuousOn
    have hmem : ∀ t : Icc (0 : ℝ) 1, pr (γ t) ∈ U := by
      intro t
      have h3 := edist_lt_of_pathELength_lt hγ hl t.2
      rw [h0] at h3
      have h4 : edist (pr (γ t)) (pr (u K)) < ε₀ / 2 := lt_of_le_of_lt (hpr1.edist_le_mul _ _ |>.trans (by simp)) h3
      refine hball ?_
      calc edist (pr (γ t)) y ≤ edist (pr (γ t)) (pr (u K)) + edist (pr (u K)) y := edist_triangle _ _ _
        _ < ε₀ / 2 + ε₀ / 2 := ENNReal.add_lt_add h4 (hN1 K hKN1)
        _ = ε₀ := hsum
    have hcont : Continuous (fun t : Icc (0 : ℝ) 1 ↦ (H ⟨γ t, hmem t⟩).2) := by
      have : Continuous (fun t : Icc (0 : ℝ) 1 ↦ (⟨γ t, hmem t⟩ : pr ⁻¹' U)) :=
        (hγc.domRestrict).subtype_mk _
      exact continuous_snd.comp (H.continuous.comp this)
    have : DiscreteTopology (pr ⁻¹' {y}) := hdisc
    have := PreconnectedSpace.constant (inferInstance : PreconnectedSpace (Icc (0 : ℝ) 1)) hcont
      (x := ⟨1, by simp⟩) (y := ⟨0, by simp⟩)
    simpa [h0, h1] using this
  set i := (H ⟨u K, hmemU K (le_max_right _ _)⟩).2 with hi
  refine ⟨((H.symm (⟨y, hyU⟩, i) : pr ⁻¹' U) : M'), ?_⟩
  let v : ℕ → U := fun k ↦ if h : pr (u k) ∈ U then ⟨pr (u k), h⟩ else ⟨y, hyU⟩
  have hv : Tendsto v atTop (𝓝 ⟨y, hyU⟩) :=
    tendsto_subtype_rng.mpr (hy.congr' (eventually_atTop.mpr ⟨N1, fun k hk ↦ by
      show pr (u k) = ((v k : U) : M)
      simp only [v, dif_pos (hmemU k hk)]⟩))
  have ht : Tendsto (fun k ↦ ((H.symm (v k, i) : pr ⁻¹' U) : M')) atTop
      (𝓝 ((H.symm (⟨y, hyU⟩, i) : pr ⁻¹' U) : M')) :=
    continuous_subtype_val.continuousAt.tendsto.comp
      ((H.symm.continuous.tendsto _).comp (hv.prodMk_nhds tendsto_const_nhds))
  refine ht.congr' (eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩)
  have hk' := hmemU k ((le_max_right _ _).trans hk)
  have hvk : v k = ⟨pr (u k), hk'⟩ := by simp [v, hk']
  have : (v k, i) = H ⟨u k, hk'⟩ :=
    Prod.ext (Subtype.ext (by rw [hvk, hH])) (hsheet k hk).symm
  have h2 := H.symm_apply_eq.mpr this
  rw [h2]

end RicciGeometry
