module

public import RicciGeometry.Topology.SardCodimOne

/-!
# Sard's theorem in codimension one: positive-rank stratum and assembly

* `measure_image_posRank_eq_zero` — the stratum `{Df not surjective, Df ≠ 0}`, given Sard one
  dimension lower (straightening + Fubini on compact pieces);
* **`volume_image_critical_eq_zero_succ`** — Sard for `C^∞` maps `ℝⁿ⁺¹ → ℝⁿ` on open sets.
-/

@[expose] public section

namespace RicciGeometry

open Set MeasureTheory Filter Metric Module
open scoped Topology ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Sard, positive-rank stratum `{Df(x) not surjective, Df(x) ≠ 0}`, assuming Sard for `C^∞`
maps `ℝᵐ⁺¹ → ℝᵐ` (the induction hypothesis). -/
theorem measure_image_posRank_eq_zero {m : ℕ}
    (ih : ∀ (S' : Set (EuclideanSpace ℝ (Fin (m + 1))))
      (g : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin m)), IsOpen S' →
      ContDiffOn ℝ ∞ g S' → volume (g '' {w ∈ S' | ¬ Function.Surjective (fderiv ℝ g w)}) = 0)
    (μ : Measure F) [μ.IsAddHaarMeasure] (hE : finrank ℝ E = m + 2) (hF : finrank ℝ F = m + 1)
    {f : E → F} {S : Set E} (hS : IsOpen S) (hf : ContDiffOn ℝ ∞ f S) :
    μ (f '' {x ∈ S | ¬ Function.Surjective (fderiv ℝ f x) ∧ fderiv ℝ f x ≠ 0}) = 0 := by
  set A := {x ∈ S | ¬ Function.Surjective (fderiv ℝ f x) ∧ fderiv ℝ f x ≠ 0}
  apply measure_image_eq_zero_of_locally μ f A
  rintro x ⟨hxS, -, hx0⟩
  obtain ⟨y₀, hy₀⟩ := ContinuousLinearMap.exists_ne_zero hx0
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hy₀
  have hℓ0 : ℓ ≠ 0 := by rintro rfl; simp at hℓ
  obtain ⟨T, hT⟩ := exists_equivProd_fst_eq (W := EuclideanSpace ℝ (Fin m)) ℓ hℓ0
    (by simp [hF])
  let u : E → ℝ := fun z => ℓ (f z)
  have hu : ContDiffOn ℝ ∞ u S := ℓ.contDiff.comp_contDiffOn hf
  have hux : fderiv ℝ u x ≠ 0 := by
    have hd := ((hf.contDiffAt (hS.mem_nhds hxS)).differentiableAt (by simp)).hasFDerivAt
    have hud : HasFDerivAt u (ℓ.comp (fderiv ℝ f x)) x := ℓ.hasFDerivAt.comp x hd
    rw [hud.fderiv]
    intro h0
    apply hℓ
    simpa using congrArg (fun L => L y₀) h0
  obtain ⟨V, W, H, G, hVo, hxV, hVS, hWo, hG, hHV, hGW⟩ :=
    exists_straightening (E' := EuclideanSpace ℝ (Fin (m + 1))) (by simp [hE]) hS hu hxS hux
  obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hVo.mem_nhds hxV)
  refine ⟨closedBall x r, closedBall_mem_nhds x hr, ?_⟩
  set C := {z ∈ S | ¬ Function.Surjective (fderiv ℝ f z)}
  set K := C ∩ closedBall x r
  have hAK : A ∩ closedBall x r ⊆ K := fun z hz => ⟨⟨hz.1.1, hz.1.2.1⟩, hz.2⟩
  refine measure_mono_null (image_mono hAK) ?_
  have hKS : K ⊆ S := fun z hz => hz.1.1
  have hKc : IsCompact K := by
    have : K = closedBall x r \ {z ∈ S | Function.Surjective (fderiv ℝ f z)} := by
      ext z
      simp only [K, C, mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨-, hz⟩, hzb⟩
        exact ⟨hzb, fun h => hz h.2⟩
      · rintro ⟨hzb, hz⟩
        exact ⟨⟨hVS (hrV hzb), fun h => hz ⟨hVS (hrV hzb), h⟩⟩, hzb⟩
    rw [this]
    exact (isCompact_closedBall x r).diff
      (isOpen_setOf_surjective_fderiv hS (hf.of_le (by exact_mod_cast le_top)))
  set B := (fun z => T (f z)) '' K
  have hBc : IsCompact B :=
    hKc.image_of_continuousOn (T.continuous.comp_continuousOn (hf.continuousOn.mono hKS))
  have : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin m))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hB0 : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin m))) B = 0 := by
    rw [Measure.volume_eq_prod, Measure.measure_prod_null hBc.isClosed.measurableSet]
    refine Eventually.of_forall fun s => ?_
    let g : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin m) :=
      fun w => (T (f (G (s, w)))).2
    let Us : Set (EuclideanSpace ℝ (Fin (m + 1))) := {w | (s, w) ∈ W}
    have hUs : IsOpen Us := hWo.preimage (continuous_const.prodMk continuous_id)
    have hfG : ContDiffOn ℝ ∞ (f ∘ G) W := hf.comp hG fun q hq => hVS (hGW q hq).1
    have hι : ContDiffOn ℝ ∞ (fun w : EuclideanSpace ℝ (Fin (m + 1)) => (s, w)) Us :=
      (contDiff_const.prodMk contDiff_id).contDiffOn
    have hg : ContDiffOn ℝ ∞ g Us :=
      ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m))).comp
        (T : F →L[ℝ] ℝ × EuclideanSpace ℝ (Fin m))).contDiff.comp_contDiffOn
        (hfG.comp hι fun w hw => hw)
    refine measure_mono_null ?_ (ih Us g hUs hg)
    rintro y ⟨z, hzK, hzy⟩
    have hzV : z ∈ V := hrV hzK.2
    obtain ⟨hHz1, hHzW, hGHz⟩ := hHV z hzV
    have hs : (H z).1 = s := by
      rw [hHz1]
      have := congrArg Prod.fst hzy
      simpa [u, hT] using this
    subst hs
    have hpW : ((H z).1, (H z).2) ∈ W := hHzW
    refine ⟨(H z).2, ⟨hpW, ?_⟩, ?_⟩
    · intro hsurj
      apply hzK.1.2
      set p := H z
      let ft : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × EuclideanSpace ℝ (Fin m) :=
        fun q => T (f (G q))
      have hGp : HasFDerivAt G (fderiv ℝ G p) p :=
        ((hG.contDiffAt (hWo.mem_nhds hHzW)).differentiableAt (by simp)).hasFDerivAt
      have hfp : HasFDerivAt f (fderiv ℝ f (G p)) (G p) :=
        ((hf.contDiffAt (hS.mem_nhds (hVS (hGW p hHzW).1))).differentiableAt
          (by simp)).hasFDerivAt
      have hD := (T : F →L[ℝ] ℝ × EuclideanSpace ℝ (Fin m)).hasFDerivAt.comp p (hfp.comp p hGp)
      have hev : ∀ᶠ q in 𝓝 p, (ft q).1 = q.1 := by
        filter_upwards [hWo.mem_nhds hHzW] with q hq
        have h1 := (hHV (G q) (hGW q hq).1).1
        rw [(hGW q hq).2] at h1
        simp only [ft, hT]
        exact h1.symm
      have hDs := surjective_of_slice (f := ft) hD hev hsurj
      intro y'
      obtain ⟨q, hq⟩ := hDs (T y')
      refine ⟨fderiv ℝ G p q, ?_⟩
      rw [← hGHz]
      exact T.injective (by simpa using hq)
    · change (T (f (G ((H z).1, (H z).2)))).2 = y
      rw [Prod.mk.eta, hGHz]
      simpa using congrArg Prod.snd hzy
  have h0 := measure_preimage_eq_zero_of_equiv μ volume T hB0
  refine measure_mono_null ?_ h0
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, hz, rfl⟩

/-- **Sard's theorem in codimension one.** For `S ⊆ ℝⁿ⁺¹` open and `f : ℝⁿ⁺¹ → ℝⁿ` of class
`C^∞` on `S`, the image of the critical set `{x ∈ S | Df(x) is not surjective}` has Lebesgue
measure zero. -/
theorem volume_image_critical_eq_zero_succ {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n)} (hS : IsOpen S)
    (hf : ContDiffOn ℝ ∞ f S) :
    volume (f '' {x ∈ S | ¬ Function.Surjective (fderiv ℝ f x)}) = 0 := by
  induction n with
  | zero =>
    have hempty : {x ∈ S | ¬ Function.Surjective (fderiv ℝ f x)} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_not]
      intro _ y
      exact ⟨0, by ext i; exact i.elim0⟩
    rw [hempty, image_empty, measure_empty]
  | succ m ih =>
    have hE : finrank ℝ (EuclideanSpace ℝ (Fin (m + 1 + 1))) = m + 2 := by
      rw [finrank_euclideanSpace_fin]
    have hF : finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 := by
      rw [finrank_euclideanSpace_fin]
    have h1 := measure_image_posRank_eq_zero (fun S' g hS' hg => ih hS' hg) volume hE hF hS hf
    have h2 := measure_image_bend_eq_zero volume (n := m + 1) hE hF (by omega) hS hf
    have h3 := measure_image_flat_eq_zero volume (n := m + 1) (by omega) hE hF hS hf
    have hsub : {x ∈ S | ¬ Function.Surjective (fderiv ℝ f x)} ⊆
        ({x ∈ S | ¬ Function.Surjective (fderiv ℝ f x) ∧ fderiv ℝ f x ≠ 0} ∪
          {x ∈ S | fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x ≠ 0}) ∪
          {x ∈ S | fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x = 0} := by
      rintro x ⟨hxS, hx⟩
      by_cases h0 : fderiv ℝ f x = 0
      · by_cases h2 : fderiv ℝ (fderiv ℝ f) x = 0
        · exact Or.inr ⟨hxS, h0, h2⟩
        · exact Or.inl (Or.inr ⟨hxS, h0, h2⟩)
      · exact Or.inl (Or.inl ⟨hxS, hx, h0⟩)
    refine measure_mono_null (image_mono hsub) ?_
    rw [image_union, image_union]
    exact measure_union_null (measure_union_null h1 h2) h3

end RicciGeometry
