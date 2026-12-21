module

public import RicciGeometry.Soul.SectContinuity

/-!
# Uniform bound of the curvature tensor on a compact manifold

On a compact manifold `M` there is `C ≥ 0` with `|⟨R(A, B) Cc, D⟩| ≤ C ‖A‖ ‖B‖ ‖Cc‖ ‖D‖` for all
tangent vectors at all points (`exists_curvVec_bound_of_compact`).  Proof: in a trivialization the
ratio `|⟨R(A,B)Cc, D⟩| / (‖A‖‖B‖‖Cc‖‖D‖)` is continuous on the compact set of
model-unit vectors over a compact set, and is invariant under scaling; then a finite cover
(same method as `exists_curv_bound`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric VectorField FiberBundle
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

universe u

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

namespace RicciGeometry

open IntermediateCurvature

section Cont

set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

theorem inner_curvVec_scale4 {y : M} (A B Cc D : TangentSpace 𝓘(ℝ, E) y) (s t u v : ℝ) :
    ⟪curvVec y (s • A) (t • B) (u • Cc), v • D⟫ = s * t * u * v * ⟪curvVec y A B Cc, D⟫ := by
  rw [curvVec_smul_left, curvVec_smul_middle, curvVec_smul_right]
  simp only [real_inner_smul_left, real_inner_smul_right]
  ring

theorem curvVec_zero_left' {y : M} (B Cc : TangentSpace 𝓘(ℝ, E) y) :
    curvVec y (0 : TangentSpace 𝓘(ℝ, E) y) B Cc = 0 := by
  have h := curvVec_smul_left (x := y) (0 : ℝ) (0 : TangentSpace 𝓘(ℝ, E) y) B Cc
  simpa using h

theorem curvVec_zero_middle' {y : M} (A Cc : TangentSpace 𝓘(ℝ, E) y) :
    curvVec y A (0 : TangentSpace 𝓘(ℝ, E) y) Cc = 0 := by
  have h := curvVec_smul_middle (x := y) (0 : ℝ) A (0 : TangentSpace 𝓘(ℝ, E) y) Cc
  simpa using h

theorem curvVec_zero_right' {y : M} (A B : TangentSpace 𝓘(ℝ, E) y) :
    curvVec y A B (0 : TangentSpace 𝓘(ℝ, E) y) = 0 := by
  have h := curvVec_smul_right (x := y) (0 : ℝ) A B (0 : TangentSpace 𝓘(ℝ, E) y)
  simpa using h

theorem exists_curvVec_bound_local (z₀ : M) {S : Set M} (hS : IsCompact S)
    (hsub : S ⊆ (chartAt E z₀).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ S, ∀ A B Cc D : TangentSpace 𝓘(ℝ, E) y,
      |⟪curvVec y A B Cc, D⟫| ≤ C * (‖A‖ * ‖B‖ * ‖Cc‖ * ‖D‖) := by
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) z₀ with he
  have hbs : e.baseSet = (chartAt E z₀).source := by
    rw [he]; exact TangentBundle.trivializationAt_baseSet (I := 𝓘(ℝ, E)) z₀
  have hbase : ∀ y ∈ S, y ∈ e.baseSet := fun y hy ↦ hbs ▸ hsub hy
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  set γ : S × E × E × E × E → M := fun x ↦ (x.1 : M) with hγ
  set Av : (x : S × E × E × E × E) → TangentSpace 𝓘(ℝ, E) (γ x) :=
    fun x ↦ e.symm (γ x) x.2.1 with hAv
  set Bv : (x : S × E × E × E × E) → TangentSpace 𝓘(ℝ, E) (γ x) :=
    fun x ↦ e.symm (γ x) x.2.2.1 with hBv
  set Cv : (x : S × E × E × E × E) → TangentSpace 𝓘(ℝ, E) (γ x) :=
    fun x ↦ e.symm (γ x) x.2.2.2.1 with hCv
  set Dv : (x : S × E × E × E × E) → TangentSpace 𝓘(ℝ, E) (γ x) :=
    fun x ↦ e.symm (γ x) x.2.2.2.2 with hDv
  have hγc : Continuous γ := continuous_subtype_val.comp continuous_fst
  have hcont : ∀ (f : S × E × E × E × E → E), Continuous f →
      Continuous fun x ↦ (⟨γ x, e.symm (γ x) (f x)⟩ : TangentBundle 𝓘(ℝ, E) M) := fun f hf ↦
    e.continuousOn_symm.comp_continuous (hγc.prodMk hf) fun x ↦ ⟨hbase _ x.1.2, mem_univ _⟩
  have hcA := hcont _ (continuous_fst.comp continuous_snd)
  have hcB := hcont _ (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hcC := hcont _ (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
    continuous_snd)))
  have hcD := hcont _ (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
    continuous_snd)))
  have hΦ : Continuous fun x ↦ ⟪curvVec (γ x) (Av x) (Bv x) (Cv x), Dv x⟫ :=
    continuous_inner_curvVec_along γ Av Bv Cv Dv hcA hcB hcC hcD
  have hnorm : ∀ (V : (x : S × E × E × E × E) → TangentSpace 𝓘(ℝ, E) (γ x)),
      (Continuous fun x ↦ (⟨γ x, V x⟩ : TangentBundle 𝓘(ℝ, E) M)) →
      Continuous fun x ↦ ‖V x‖ := fun V hV ↦ by
    have := (continuous_inner_along γ V V hV hV).sqrt
    refine this.congr fun x ↦ ?_
    simp only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hnA := hnorm Av hcA
  have hnB := hnorm Bv hcB
  have hnC := hnorm Cv hcC
  have hnD := hnorm Dv hcD
  set Sph : Set (S × E × E × E × E) := univ ×ˢ (sphere (0 : E) 1 ×ˢ (sphere (0 : E) 1 ×ˢ
    (sphere (0 : E) 1 ×ˢ sphere (0 : E) 1))) with hSdef
  have hSc : IsCompact Sph :=
    isCompact_univ.prod ((isCompact_sphere _ _).prod ((isCompact_sphere _ _).prod
      ((isCompact_sphere _ _).prod (isCompact_sphere _ _))))
  have hsl : ∀ y ∈ e.baseSet, ∀ a : E, e.symmL ℝ y a = e.symm y a := fun y hy a ↦
    e.symmL_apply hy a
  have hlin : ∀ y ∈ e.baseSet, ∀ (s : ℝ) (a : E), e.symm y (s • a) = s • e.symm y a := by
    intro y hy s a
    rw [← hsl y hy, ← hsl y hy]
    exact map_smul _ _ _
  have hz0 : ∀ y ∈ e.baseSet, e.symm y (0 : E) = 0 := fun y hy ↦ by
    rw [← hsl y hy]; exact map_zero _
  have hsymm_ne : ∀ (y : M), y ∈ e.baseSet → ∀ a : E, a ≠ 0 → e.symm y a ≠ 0 := by
    intro y hy a ha h
    apply ha
    have h1 := e.apply_mk_symm hy a
    have h2 := e.apply_mk_symm hy (0 : E)
    rw [hz0 y hy] at h2
    rw [h] at h1
    exact congrArg Prod.snd (h1.symm.trans h2)
  have hne : ∀ x ∈ Sph, Av x ≠ 0 ∧ Bv x ≠ 0 ∧ Cv x ≠ 0 ∧ Dv x ≠ 0 := by
    rintro x ⟨-, ha, hb, hc, hd⟩
    have hn : ∀ a : E, a ∈ sphere (0 : E) 1 → a ≠ 0 := fun a ha h ↦ by
      rw [mem_sphere_zero_iff_norm, h, norm_zero] at ha; exact zero_ne_one ha
    exact ⟨hsymm_ne _ (hbase _ x.1.2) _ (hn _ ha), hsymm_ne _ (hbase _ x.1.2) _ (hn _ hb),
      hsymm_ne _ (hbase _ x.1.2) _ (hn _ hc), hsymm_ne _ (hbase _ x.1.2) _ (hn _ hd)⟩
  have hden : ∀ x ∈ Sph, ‖Av x‖ * ‖Bv x‖ * ‖Cv x‖ * ‖Dv x‖ ≠ 0 := fun x hx ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hne x hx
    exact (mul_pos (mul_pos (mul_pos (norm_pos_iff.2 h1) (norm_pos_iff.2 h2))
      (norm_pos_iff.2 h3)) (norm_pos_iff.2 h4)).ne'
  have hmax : ∃ G : ℝ, 0 ≤ G ∧ ∀ x ∈ Sph, |⟪curvVec (γ x) (Av x) (Bv x) (Cv x), Dv x⟫| ≤
      G * (‖Av x‖ * ‖Bv x‖ * ‖Cv x‖ * ‖Dv x‖) := by
    rcases Sph.eq_empty_or_nonempty with hSe | hSne
    · exact ⟨0, le_rfl, fun x hx ↦ absurd hx (by rw [hSe]; exact id)⟩
    · have hcn : ContinuousOn (fun x ↦ |⟪curvVec (γ x) (Av x) (Bv x) (Cv x), Dv x⟫| /
          (‖Av x‖ * ‖Bv x‖ * ‖Cv x‖ * ‖Dv x‖)) Sph :=
        (hΦ.abs.continuousOn).div (((hnA.mul hnB).mul hnC).mul hnD).continuousOn hden
      obtain ⟨x₀, hx₀, hm⟩ := hSc.exists_isMaxOn hSne hcn
      have hnn : ∀ x, 0 ≤ ‖Av x‖ * ‖Bv x‖ * ‖Cv x‖ * ‖Dv x‖ := fun x ↦
        mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
          (norm_nonneg _)
      refine ⟨|⟪curvVec (γ x₀) (Av x₀) (Bv x₀) (Cv x₀), Dv x₀⟫| /
        (‖Av x₀‖ * ‖Bv x₀‖ * ‖Cv x₀‖ * ‖Dv x₀‖), div_nonneg (abs_nonneg _) (hnn x₀),
        fun x hx ↦ ?_⟩
      have hpos : 0 < ‖Av x‖ * ‖Bv x‖ * ‖Cv x‖ * ‖Dv x‖ :=
        lt_of_le_of_ne (hnn x) (hden x hx).symm
      exact (div_le_iff₀ hpos).1 (hm hx)
  obtain ⟨G, hG0, hG⟩ := hmax
  refine ⟨G, hG0, fun y hy A B Cc D ↦ ?_⟩
  have hyb : y ∈ e.baseSet := hbase y hy
  set a : E := (e ⟨y, A⟩).2 with ha
  set b : E := (e ⟨y, B⟩).2 with hb
  set c : E := (e ⟨y, Cc⟩).2 with hc
  set d : E := (e ⟨y, D⟩).2 with hd
  have hA : A = e.symm y a := (e.symm_apply_apply_mk hyb A).symm
  have hB : B = e.symm y b := (e.symm_apply_apply_mk hyb B).symm
  have hC : Cc = e.symm y c := (e.symm_apply_apply_mk hyb Cc).symm
  have hD : D = e.symm y d := (e.symm_apply_apply_mk hyb D).symm
  have hz : ∀ (v : TangentSpace 𝓘(ℝ, E) y) (r : E), r = 0 → v = e.symm y r → v = 0 := by
    intro v r hr hv; rw [hv, hr, hz0 y hyb]
  by_cases ha0 : a = 0
  · have := hz A a ha0 hA
    subst this
    rw [curvVec_zero_left']; simp
  by_cases hb0 : b = 0
  · have := hz B b hb0 hB
    subst this
    rw [curvVec_zero_middle']; simp
  by_cases hc0 : c = 0
  · have := hz Cc c hc0 hC
    subst this
    rw [curvVec_zero_right']; simp
  by_cases hd0 : d = 0
  · have := hz D d hd0 hD
    subst this
    simp
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have hnb : 0 < ‖b‖ := norm_pos_iff.2 hb0
  have hnc : 0 < ‖c‖ := norm_pos_iff.2 hc0
  have hnd : 0 < ‖d‖ := norm_pos_iff.2 hd0
  set s : ℝ := ‖a‖⁻¹ with hs
  set t : ℝ := ‖b‖⁻¹ with ht
  set u : ℝ := ‖c‖⁻¹ with hu
  set v : ℝ := ‖d‖⁻¹ with hv
  have hspos : 0 < s := inv_pos.2 hna
  have htpos : 0 < t := inv_pos.2 hnb
  have hupos : 0 < u := inv_pos.2 hnc
  have hvpos : 0 < v := inv_pos.2 hnd
  set x' : S × E × E × E × E := (⟨y, hy⟩, s • a, t • b, u • c, v • d) with hx'
  have hAx : Av x' = s • A := by
    show e.symm y (s • a) = _
    rw [hlin y hyb, ← hA]
  have hBx : Bv x' = t • B := by
    show e.symm y (t • b) = _
    rw [hlin y hyb, ← hB]
  have hCx : Cv x' = u • Cc := by
    show e.symm y (u • c) = _
    rw [hlin y hyb, ← hC]
  have hDx : Dv x' = v • D := by
    show e.symm y (v • d) = _
    rw [hlin y hyb, ← hD]
  have hxS : x' ∈ Sph := by
    refine ⟨mem_univ _, ?_, ?_, ?_, ?_⟩
    · show s • a ∈ sphere (0 : E) 1
      rw [mem_sphere_zero_iff_norm, norm_smul, hs, norm_inv, norm_norm, inv_mul_cancel₀ hna.ne']
    · show t • b ∈ sphere (0 : E) 1
      rw [mem_sphere_zero_iff_norm, norm_smul, ht, norm_inv, norm_norm, inv_mul_cancel₀ hnb.ne']
    · show u • c ∈ sphere (0 : E) 1
      rw [mem_sphere_zero_iff_norm, norm_smul, hu, norm_inv, norm_norm, inv_mul_cancel₀ hnc.ne']
    · show v • d ∈ sphere (0 : E) 1
      rw [mem_sphere_zero_iff_norm, norm_smul, hv, norm_inv, norm_norm, inv_mul_cancel₀ hnd.ne']
  have h : |⟪curvVec y (Av x') (Bv x') (Cv x'), Dv x'⟫| ≤
      G * (‖Av x'‖ * ‖Bv x'‖ * ‖Cv x'‖ * ‖Dv x'‖) := hG x' hxS
  rw [hAx, hBx, hCx, hDx, inner_curvVec_scale4, norm_smul, norm_smul, norm_smul, norm_smul,
    abs_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hspos, abs_of_pos htpos, abs_of_pos hupos, abs_of_pos hvpos] at h
  have hst : 0 < s * t * u * v := by positivity
  rw [abs_of_pos hst] at h
  have : s * t * u * v * |⟪curvVec y A B Cc, D⟫| ≤
      s * t * u * v * (G * (‖A‖ * ‖B‖ * ‖Cc‖ * ‖D‖)) := by
    calc _ ≤ _ := h
      _ = _ := by ring
  exact le_of_mul_le_mul_left this hst

end Cont

section Global

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- **Uniform bound of the curvature tensor on a compact manifold.** -/
theorem exists_curvVec_bound_of_compact [CompactSpace M] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : M) (A B Cc D : TangentSpace 𝓘(ℝ, 𝔼 n) y),
      |⟪curvVec y A B Cc, D⟫| ≤ C * (‖A‖ * ‖B‖ * ‖Cc‖ * ‖D‖) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have hK : ∀ z : M, ∃ K : Set M, IsCompact K ∧ K ∈ 𝓝 z ∧ K ⊆ (chartAt (𝔼 n) z).source :=
    fun z ↦ by
      obtain ⟨K, hKc, hzK, hKU⟩ :=
        exists_compact_subset (chartAt (𝔼 n) z).open_source (mem_chart_source (𝔼 n) z)
      exact ⟨K, hKc, mem_interior_iff_mem_nhds.1 hzK, hKU⟩
  choose K hKc hKn hKsub using hK
  choose C hC0 hCz using fun z : M ↦ exists_curvVec_bound_local (E := 𝔼 n) z (hKc z) (hKsub z)
  obtain ⟨t, -, hcover⟩ := isCompact_univ.elim_nhds_subcover K (fun z _ ↦ hKn z)
  refine ⟨∑ z ∈ t, C z, Finset.sum_nonneg fun z _ ↦ hC0 z, fun y A B Cc D ↦ ?_⟩
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hcover (mem_univ y))
  exact (hCz z y hyz A B Cc D).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ ↦ hC0 i) hz) (by positivity))

end Global

end RicciGeometry
