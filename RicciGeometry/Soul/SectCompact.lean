module

public import RicciGeometry.Soul.SectContinuity
public import RicciGeometry.Soul.Defs

/-!
# Uniform positivity of the curvature on compact sets (Gromoll-Meyer support)

* `PosSectionalCurvature n M` -- `sec > 0`: `0 < sect x v w` for linearly independent `v, w`;
* `exists_curv_bound` -- if `⟨R(J, P)P, J⟩ > 0` for nonzero orthogonal `J, P`, then on every
  compact set `⟨R(J, P)P, J⟩ ≥ c |J|² |P|²` for orthogonal `J, P` (compactness of orthonormal
  pairs in a trivialization, continuity from `SectContinuity`, finite cover);
* `exists_posSect_curv_bound`, `nonneg_of_posSect` -- consequences of `sec > 0`.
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

theorem scale4 {y : M} (J P : TangentSpace 𝓘(ℝ, E) y) (s t : ℝ) :
    ⟪curvVec y (s • J) (t • P) (t • P), s • J⟫ = s ^ 2 * t ^ 2 * ⟪curvVec y J P P, J⟫ := by
  rw [curvVec_smul_left, curvVec_smul_middle, curvVec_smul_right]
  simp only [real_inner_smul_left, real_inner_smul_right]
  ring

theorem exists_curv_bound_local
    (hpos : ∀ (y : M) (J P : TangentSpace 𝓘(ℝ, E) y), J ≠ 0 → P ≠ 0 → ⟪J, P⟫ = 0 →
      0 < ⟪curvVec y J P P, J⟫)
    (z₀ : M) {S : Set M} (hS : IsCompact S) (hsub : S ⊆ (chartAt E z₀).source) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ S, ∀ J P : TangentSpace 𝓘(ℝ, E) y, ⟪J, P⟫ = 0 →
      c * (⟪J, J⟫ * ⟪P, P⟫) ≤ ⟪curvVec y J P P, J⟫ := by
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) z₀ with he
  have hbs : e.baseSet = (chartAt E z₀).source := by
    rw [he]; exact TangentBundle.trivializationAt_baseSet (I := 𝓘(ℝ, E)) z₀
  have hbase : ∀ y ∈ S, y ∈ e.baseSet := fun y hy ↦ hbs ▸ hsub hy
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  set γ : S × E × E → M := fun x ↦ (x.1 : M) with hγ
  set Av : (x : S × E × E) → TangentSpace 𝓘(ℝ, E) (γ x) := fun x ↦ e.symm (γ x) x.2.1 with hAv
  set Bv : (x : S × E × E) → TangentSpace 𝓘(ℝ, E) (γ x) := fun x ↦ e.symm (γ x) x.2.2 with hBv
  have hγc : Continuous γ := continuous_subtype_val.comp continuous_fst
  have hmem : ∀ x : S × E × E, (γ x, x.2.1) ∈ e.baseSet ×ˢ (univ : Set E) := fun x ↦
    ⟨hbase _ x.1.2, mem_univ _⟩
  have hmem' : ∀ x : S × E × E, (γ x, x.2.2) ∈ e.baseSet ×ˢ (univ : Set E) := fun x ↦
    ⟨hbase _ x.1.2, mem_univ _⟩
  have hcA : Continuous fun x ↦ (⟨γ x, Av x⟩ : TangentBundle 𝓘(ℝ, E) M) :=
    e.continuousOn_symm.comp_continuous (hγc.prodMk (continuous_fst.comp continuous_snd)) hmem
  have hcB : Continuous fun x ↦ (⟨γ x, Bv x⟩ : TangentBundle 𝓘(ℝ, E) M) :=
    e.continuousOn_symm.comp_continuous (hγc.prodMk (continuous_snd.comp continuous_snd)) hmem'
  have hN : Continuous fun x ↦ ⟪curvVec (γ x) (Av x) (Bv x) (Bv x), Av x⟫ :=
    continuous_inner_curvVec_along γ Av Bv Bv Av hcA hcB hcB hcA
  have hB1 : Continuous fun x ↦ ⟪Av x, Av x⟫ := continuous_inner_along γ Av Av hcA hcA
  have hB2 : Continuous fun x ↦ ⟪Bv x, Bv x⟫ := continuous_inner_along γ Bv Bv hcB hcB
  have hG : Continuous fun x ↦ ⟪Av x, Bv x⟫ := continuous_inner_along γ Av Bv hcA hcB
  set C : Set (S × E × E) := {x | ‖x.2.1‖ = 1 ∧ ‖x.2.2‖ = 1 ∧ ⟪Av x, Bv x⟫ = 0} with hC
  have hCc : IsCompact C := by
    have h1 : IsCompact (univ ×ˢ (Metric.sphere (0 : E) 1 ×ˢ Metric.sphere (0 : E) 1) :
        Set (S × E × E)) :=
      isCompact_univ.prod ((isCompact_sphere _ _).prod (isCompact_sphere _ _))
    refine h1.of_isClosed_subset ?_ ?_
    · have c1 : IsClosed {x : S × E × E | ‖x.2.1‖ = 1} :=
        isClosed_eq (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const
      have c2 : IsClosed {x : S × E × E | ‖x.2.2‖ = 1} :=
        isClosed_eq (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const
      have c3 : IsClosed {x : S × E × E | ⟪Av x, Bv x⟫ = 0} := isClosed_eq hG continuous_const
      exact c1.inter (c2.inter c3)
    · rintro x ⟨h1, h2, -⟩
      exact ⟨mem_univ _, by simpa using h1, by simpa using h2⟩
  have hsl : ∀ y ∈ e.baseSet, ∀ a : E, e.symmL ℝ y a = e.symm y a := fun y hy a ↦
    e.symmL_apply hy a
  have hlin : ∀ y ∈ e.baseSet, ∀ (s : ℝ) (a : E), e.symm y (s • a) = s • e.symm y a := by
    intro y hy s a
    rw [← hsl y hy, ← hsl y hy]
    exact map_smul _ _ _
  have hsymm_ne : ∀ (y : M), y ∈ e.baseSet → ∀ a : E, a ≠ 0 → e.symm y a ≠ 0 := by
    intro y hy a ha h
    apply ha
    have h1 := e.apply_mk_symm hy a
    have hz : e.symm y 0 = 0 := by
      rw [← hsl y hy]; exact map_zero _
    have h2 := e.apply_mk_symm hy (0 : E)
    rw [hz] at h2
    rw [h] at h1
    have := h1.symm.trans h2
    exact congrArg Prod.snd this
  have hne : ∀ x ∈ C, Av x ≠ 0 ∧ Bv x ≠ 0 := by
    rintro x ⟨ha, hb, -⟩
    exact ⟨hsymm_ne _ (hbase _ x.1.2) _ (by intro h; rw [h, norm_zero] at ha; exact zero_ne_one ha),
      hsymm_ne _ (hbase _ x.1.2) _ (by intro h; rw [h, norm_zero] at hb; exact zero_ne_one hb)⟩
  have hselfpos : ∀ {y : M} (v : TangentSpace 𝓘(ℝ, E) y), v ≠ 0 → 0 < ⟪v, v⟫ := fun v hv ↦ by
    rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.2 hv) 2
  have hmin : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ C,
      c * (⟪Av x, Av x⟫ * ⟪Bv x, Bv x⟫) ≤ ⟪curvVec (γ x) (Av x) (Bv x) (Bv x), Av x⟫ := by
    rcases C.eq_empty_or_nonempty with hCe | hCne
    · exact ⟨1, one_pos, fun x hx ↦ absurd hx (by rw [hCe]; exact id)⟩
    · have hden : ∀ x ∈ C, ⟪Av x, Av x⟫ * ⟪Bv x, Bv x⟫ ≠ 0 := fun x hx ↦
        (mul_pos (hselfpos _ (hne x hx).1) (hselfpos _ (hne x hx).2)).ne'
      obtain ⟨x₀, hx₀, hm⟩ := hCc.exists_isMinOn hCne
        (hN.continuousOn.div (hB1.mul hB2).continuousOn hden)
      refine ⟨_, div_pos (hpos _ _ _ (hne x₀ hx₀).1 (hne x₀ hx₀).2 hx₀.2.2)
        (mul_pos (hselfpos _ (hne x₀ hx₀).1) (hselfpos _ (hne x₀ hx₀).2)), fun x hx ↦ ?_⟩
      exact (le_div_iff₀ (mul_pos (hselfpos _ (hne x hx).1) (hselfpos _ (hne x hx).2))).1 (hm hx)
  obtain ⟨c, hc, hcC⟩ := hmin
  refine ⟨c, hc, fun y hy J P hJP ↦ ?_⟩
  have hyb : y ∈ e.baseSet := hbase y hy
  set a : E := (e ⟨y, J⟩).2 with ha
  set b : E := (e ⟨y, P⟩).2 with hb
  have hJ : J = e.symm y a := (e.symm_apply_apply_mk hyb J).symm
  have hP : P = e.symm y b := (e.symm_apply_apply_mk hyb P).symm
  by_cases ha0 : a = 0
  · have : J = 0 := by
      rw [hJ, ha0, ← hsl y hyb]; exact map_zero _
    subst this
    have h0 : ⟪curvVec y (0 : TangentSpace 𝓘(ℝ, E) y) P P, (0 : TangentSpace 𝓘(ℝ, E) y)⟫ = 0 :=
      inner_zero_right _
    rw [h0]; simp
  by_cases hb0 : b = 0
  · have : P = 0 := by
      rw [hP, hb0, ← hsl y hyb]; exact map_zero _
    subst this
    have h0 : curvVec y J (0 : TangentSpace 𝓘(ℝ, E) y) 0 = 0 := by
      have h := curvVec_smul_middle (x := y) (0 : ℝ) J (0 : TangentSpace 𝓘(ℝ, E) y)
        (0 : TangentSpace 𝓘(ℝ, E) y)
      simpa using h
    rw [h0]; simp
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have hnb : 0 < ‖b‖ := norm_pos_iff.2 hb0
  set s : ℝ := ‖a‖⁻¹ with hs
  set t : ℝ := ‖b‖⁻¹ with ht
  have hspos : 0 < s := inv_pos.2 hna
  have htpos : 0 < t := inv_pos.2 hnb
  set x' : S × E × E := (⟨y, hy⟩, s • a, t • b) with hx'
  have hAx : Av x' = s • J := by
    show e.symm y (s • a) = _
    rw [hlin y hyb, ← hJ]
  have hBx : Bv x' = t • P := by
    show e.symm y (t • b) = _
    rw [hlin y hyb, ← hP]
  have hxC : x' ∈ C := by
    refine ⟨?_, ?_, ?_⟩
    · show ‖s • a‖ = 1
      rw [norm_smul, hs, norm_inv, norm_norm, inv_mul_cancel₀ hna.ne']
    · show ‖t • b‖ = 1
      rw [norm_smul, ht, norm_inv, norm_norm, inv_mul_cancel₀ hnb.ne']
    · rw [hAx, hBx, real_inner_smul_left, real_inner_smul_right, hJP]; ring
  have h := hcC x' hxC
  have e1 : ⟪Av x', Av x'⟫ = s ^ 2 * ⟪J, J⟫ := by
    rw [hAx, real_inner_smul_left, real_inner_smul_right]; ring
  have e2 : ⟪Bv x', Bv x'⟫ = t ^ 2 * ⟪P, P⟫ := by
    rw [hBx, real_inner_smul_left, real_inner_smul_right]; ring
  have e3 : ⟪curvVec (γ x') (Av x') (Bv x') (Bv x'), Av x'⟫ =
      s ^ 2 * t ^ 2 * ⟪curvVec y J P P, J⟫ := by
    rw [hAx, hBx]; exact scale4 J P s t
  rw [e1, e2, e3] at h
  have hst : 0 < s ^ 2 * t ^ 2 := by positivity
  nlinarith [h, hst]

/-- **Uniform positivity of the curvature on a compact set.** If `⟨R(J, P)P, J⟩ > 0` for all
nonzero orthogonal `J, P`, then on every compact set there is `c > 0` with
`⟨R(J, P)P, J⟩ ≥ c |J|² |P|²` for all orthogonal `J, P`. -/
theorem exists_curv_bound [T2Space M] [LocallyCompactSpace M]
    (hpos : ∀ (y : M) (J P : TangentSpace 𝓘(ℝ, E) y), J ≠ 0 → P ≠ 0 → ⟪J, P⟫ = 0 →
      0 < ⟪curvVec y J P P, J⟫)
    {S : Set M} (hS : IsCompact S) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ S, ∀ J P : TangentSpace 𝓘(ℝ, E) y, ⟪J, P⟫ = 0 →
      c * (⟪J, J⟫ * ⟪P, P⟫) ≤ ⟪curvVec y J P P, J⟫ := by
  have hK : ∀ z : M, ∃ K : Set M, IsCompact K ∧ K ∈ 𝓝 z ∧ K ⊆ (chartAt E z).source := fun z ↦ by
    obtain ⟨K, hKc, hzK, hKU⟩ :=
      exists_compact_subset (chartAt E z).open_source (mem_chart_source E z)
    exact ⟨K, hKc, mem_interior_iff_mem_nhds.1 hzK, hKU⟩
  choose K hKc hKn hKsub using hK
  have hcb : ∀ z : M, ∃ c : ℝ, 0 < c ∧ ∀ y ∈ S ∩ K z, ∀ J P : TangentSpace 𝓘(ℝ, E) y,
      ⟪J, P⟫ = 0 → c * (⟪J, J⟫ * ⟪P, P⟫) ≤ ⟪curvVec y J P P, J⟫ := fun z ↦
    exists_curv_bound_local hpos z (hS.inter_right (hKc z).isClosed)
      (inter_subset_right.trans (hKsub z))
  choose c hc hcz using hcb
  obtain ⟨t, -, hcover⟩ := hS.elim_nhds_subcover K (fun z _ ↦ hKn z)
  by_cases ht : t.Nonempty
  · refine ⟨t.inf' ht c, (Finset.lt_inf'_iff ht).2 fun z _ ↦ hc z, fun y hy J P hJP ↦ ?_⟩
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hcover hy)
    have h1 := hcz z y ⟨hy, hyz⟩ J P hJP
    have h2 : t.inf' ht c ≤ c z := Finset.inf'_le _ hz
    have h3 : 0 ≤ ⟪J, J⟫ * ⟪P, P⟫ :=
      mul_nonneg real_inner_self_nonneg real_inner_self_nonneg
    nlinarith [mul_le_mul_of_nonneg_right h2 h3]
  · refine ⟨1, one_pos, fun y hy ↦ ?_⟩
    obtain ⟨z, hz, -⟩ := mem_iUnion₂.1 (hcover hy)
    exact absurd ⟨z, hz⟩ ht

end Cont
section PosSect

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

variable (n M) in
/-- `sec > 0`: `0 < sect x v w` for linearly independent `v, w`. -/
def PosSectionalCurvature : Prop :=
  ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, 𝔼 n) x), LinearIndependent ℝ ![v, w] → 0 < sect x v w

theorem inner_curvVec_swap {y : M} (J P : TangentSpace 𝓘(ℝ, 𝔼 n) y) :
    ⟪curvVec y J P P, J⟫ = sect y P J := by
  have hpair : ⟪curvVec y J P P, J⟫ = ⟪curvVec y P J J, P⟫ := by
    have := (curvTensor (E := 𝔼 n) y).pair_symm J P P J
    simpa only [curvTensor_apply] using this
  exact hpair

theorem linearIndependent_pair_of_orth {y : M} {u v : TangentSpace 𝓘(ℝ, 𝔼 n) y} (hu : u ≠ 0)
    (hv : v ≠ 0) (huv : ⟪u, v⟫ = 0) : LinearIndependent ℝ ![u, v] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 := congrArg (fun z ↦ ⟪u, z⟫) hst
  simp only [inner_add_right, real_inner_smul_right, huv, inner_zero_right, mul_zero,
    add_zero] at h1
  have hs : s = 0 := by
    have : ⟪u, u⟫ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hu)
    exact (mul_eq_zero.1 h1).resolve_right this
  subst hs
  simp only [zero_smul, zero_add] at hst
  exact ⟨rfl, (smul_eq_zero.1 hst).resolve_right hv⟩

theorem exists_posSect_curv_bound (hK : PosSectionalCurvature n M) {S : Set M} (hS : IsCompact S) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ S, ∀ J P : TangentSpace 𝓘(ℝ, 𝔼 n) y, ⟪J, P⟫ = 0 →
      c * (⟪J, J⟫ * ⟪P, P⟫) ≤ ⟪curvVec y J P P, J⟫ := by
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  refine exists_curv_bound (fun y J P hJ hP hJP ↦ ?_) hS
  rw [inner_curvVec_swap]
  exact hK y P J (linearIndependent_pair_of_orth hP hJ ((real_inner_comm _ _).trans hJP))

theorem nonneg_of_posSect (hK : PosSectionalCurvature n M) :
    ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, 𝔼 n) x), 0 ≤ sect x v w := by
  intro x v w
  by_cases hli : LinearIndependent ℝ ![v, w]
  · exact (hK x v w hli).le
  · have hz : ∀ (v w : TangentSpace 𝓘(ℝ, 𝔼 n) x), (∃ c : ℝ, w = c • v) → sect x v w = 0 := by
      rintro v w ⟨c, rfl⟩
      have h : curvVec x v (c • v) (c • v) = 0 := by
        rw [curvVec_smul_middle, curvVec_smul_right]
        have : curvVec x v v v = 0 := (curvTensor (E := 𝔼 n) x).self_eq_zero v v
        rw [this]; simp
      show ⟪curvVec x v (c • v) (c • v), v⟫ = 0
      rw [h]; exact inner_zero_left _
    by_cases hv : v = 0
    · subst hv
      show 0 ≤ ⟪curvVec x (0 : TangentSpace 𝓘(ℝ, 𝔼 n) x) w w, (0 : TangentSpace 𝓘(ℝ, 𝔼 n) x)⟫
      rw [inner_zero_right]
    · have hc : ∃ c : ℝ, w = c • v := by
        by_contra hnc
        apply hli
        rw [LinearIndependent.pair_iff]
        intro s t hst
        by_cases ht : t = 0
        · subst ht
          simp only [zero_smul, add_zero] at hst
          exact ⟨(smul_eq_zero.1 hst).resolve_right hv, rfl⟩
        · exfalso
          apply hnc
          refine ⟨-(s / t), ?_⟩
          have h2 : t • w = -(s • v) := eq_neg_of_add_eq_zero_right hst
          have h3 : w = t⁻¹ • (t • w) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
          rw [h3, h2, smul_neg, smul_smul, ← neg_smul, div_eq_inv_mul]
      exact (hz v w hc).ge

end PosSect

end RicciGeometry
