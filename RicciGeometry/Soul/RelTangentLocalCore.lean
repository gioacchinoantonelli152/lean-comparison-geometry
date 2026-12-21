module

public import RicciGeometry.Soul.RelTangentLocalAux
public import RicciGeometry.Soul.SubmanifoldOpen
public import IntermediateCurvature.Geometry.Gauss

/-!
# `E_q = T_qW` in a local picture

Lecture notes, Lemma 13.7, items 6-8 (pp. 74-77), "`E_p := T_pW`".

* `relTangent_eq_range_mfderiv` -- let `C` be totally convex, `ψ` a parametrization (on `Wb`, with
  values in `U` cut out of `C`) of a `dim C`-submanifold `ψ(Wb)` with `C ∩ U ⊆ ψ(Wb)`. Then for every
  `w ∈ Wb` with `ψ w ∈ C ∩ U`, `E_{ψ w} = range Dψ(w) = T_{ψ w}(ψ(Wb))`.

Proof. `⊆`: `v ∈ D_q` gives a segment `exp_q(s t v)` in `C ∩ U ⊆ ψ(Wb)` for small `s ≥ 0`, hence `v`
tangent (`mem_range_mfderiv_of_eventually_mem`). `⊇`: `ri C ∩ U` is open in `ψ(Wb)` (both are
`k`-submanifolds) and dense near `w` (`C = closure (ri C)`); for `w'` there, `χ(w') := V(ψ w') ∈ D_q`
with `V` a local inverse of `exp_q` at `0`, so `Dχ(w')` takes values in the closed subspace `E_q`, and
by continuity so does `Dχ(w) = Dψ(w)`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open Bundle Manifold Set Filter Function Metric Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] {C : Set M}

/-- `D exp_q (0)` is the identity. -/
theorem dExp_zero_apply (q : M) (y : 𝔼 n) : dExp (E := 𝔼 n) q (0 : 𝔼 n) y = y :=
  congrArg (fun L : (𝔼 n) →L[ℝ] (𝔼 n) ↦ L y) (mfderiv_expMap_zero (E := 𝔼 n) q)

/-- `D_q ⊆ range Dψ(w)`. -/
theorem relCone_subset_range_mfderiv (htc : IsTotallyConvex (n := n) C) {k : ℕ} {U : Set M}
    (hU : IsOpen U) {Wb : Set (𝔼 k)} {ψ : (𝔼 k) → M}
    (hl : IsLocalParam (n := n) k (ψ '' Wb) univ Wb ψ) (hCU : C ∩ U ⊆ ψ '' Wb) {w : 𝔼 k}
    (hw : w ∈ Wb) (hqC : ψ w ∈ C) (hqU : ψ w ∈ U) :
    relCone (n := n) C (ψ w) ⊆
      Set.range (mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ψ w : (𝔼 k) →L[ℝ] (𝔼 n)) := by
  rintro v ⟨hv0, t, ht, hN⟩
  have h1 : geodesic (ψ w) (t • v : 𝔼 n) 1 ∈ C := by
    rw [← expMap_smul_eq, one_smul]; exact relInt_subset C hN
  have hccont : Continuous fun s : ℝ ↦ expMap (E := 𝔼 n) (ψ w) (s • (t • v : 𝔼 n) : 𝔼 n) :=
    (continuous_expMap_fiber (E := 𝔼 n) (ψ w)).comp (continuous_id.smul continuous_const)
  have hUev : ∀ᶠ s in 𝓝 (0 : ℝ), expMap (E := 𝔼 n) (ψ w) (s • (t • v : 𝔼 n) : 𝔼 n) ∈ U :=
    hccont.continuousAt.eventually_mem (by
      show U ∈ 𝓝 (expMap (E := 𝔼 n) (ψ w) ((0 : ℝ) • (t • v : 𝔼 n) : 𝔼 n))
      have h0 : expMap (E := 𝔼 n) (ψ w) ((0 : ℝ) • (t • v : 𝔼 n) : 𝔼 n) = ψ w := by
        simp only [zero_smul]; exact expMap_zero _
      rw [h0]
      exact hU.mem_nhds hqU)
  have hev : ∀ᶠ s in 𝓝[≥] (0 : ℝ), ∃ w' ∈ Wb,
      ψ w' = expMap (E := 𝔼 n) (ψ w) (s • (t • v : 𝔼 n) : 𝔼 n) := by
    filter_upwards [Icc_mem_nhdsGE (zero_lt_one' ℝ), hUev.filter_mono nhdsWithin_le_nhds]
      with s hs hsU
    have hsC : expMap (E := 𝔼 n) (ψ w) (s • (t • v : 𝔼 n) : 𝔼 n) ∈ C := by
      rw [expMap_smul_eq]
      exact htc (ψ w) (t • v : 𝔼 n) hqC (mem_geodesicDomain_univ _ _ _) h1 s hs
    obtain ⟨w', hw', hw'eq⟩ := hCU ⟨hsC, hsU⟩
    exact ⟨w', hw', hw'eq⟩
  have := mem_range_mfderiv_of_eventually_mem hl hw hev
  obtain ⟨ξ, hξ⟩ := this
  refine ⟨t⁻¹ • ξ, ?_⟩
  rw [map_smul, hξ]
  show t⁻¹ • (t • v : 𝔼 n) = v
  rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

/-- A function differentiable at `w`, mapping a neighbourhood of `w` into a closed subspace, has
derivative with values in that subspace. -/
theorem fderiv_apply_mem_of_eventually_mem {k : ℕ} {χ : (𝔼 k) → (𝔼 n)} {w : 𝔼 k}
    (hχ : DifferentiableAt ℝ χ w) {F : Submodule ℝ (𝔼 n)} (hF : IsClosed (F : Set (𝔼 n)))
    (hev : ∀ᶠ w' in 𝓝 w, χ w' ∈ F) (ξ : 𝔼 k) : fderiv ℝ χ w ξ ∈ F := by
  have hline : HasDerivAt (fun s : ℝ ↦ w + s • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const ξ).const_add w
  have hd : HasDerivAt (fun s : ℝ ↦ χ (w + s • ξ)) (fderiv ℝ χ w ξ) 0 := by
    have h0 : HasFDerivAt χ (fderiv ℝ χ w) (w + (0 : ℝ) • ξ) := by
      simpa using hχ.hasFDerivAt
    exact h0.comp_hasDerivAt (0 : ℝ) hline
  have hslope := hasDerivAt_iff_tendsto_slope.1 hd
  have hcont : Continuous fun s : ℝ ↦ w + s • ξ := by fun_prop
  have hev0 : ∀ᶠ y in 𝓝 (w + (0 : ℝ) • ξ), χ y ∈ F := by simpa using hev
  have hev' : ∀ᶠ s in 𝓝 (0 : ℝ), χ (w + s • ξ) ∈ F := hcont.continuousAt.eventually hev0
  refine hF.mem_of_tendsto hslope ?_
  filter_upwards [hev'.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hs0
  have hχ0 : χ (w + (0 : ℝ) • ξ) ∈ F := by
    simpa using hev.self_of_nhds
  rw [slope_def_module]
  exact F.smul_mem _ (F.sub_mem hs hχ0)

/-- **`range Dψ(w) ⊆ E_q`.** -/
theorem range_mfderiv_subset_relTangent (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) {k : ℕ} (hk : setDim (n := n) C = k) {U : Set M} (hU : IsOpen U)
    {Wb : Set (𝔼 k)} {ψ : (𝔼 k) → M} (hl : IsLocalParam (n := n) k (ψ '' Wb) univ Wb ψ)
    (hCU : C ∩ U ⊆ ψ '' Wb) {w : 𝔼 k} (hw : w ∈ Wb) (hqC : ψ w ∈ C) (hqU : ψ w ∈ U) :
    Set.range (mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ψ w : (𝔼 k) →L[ℝ] (𝔼 n)) ⊆
      (relTangent (n := n) C (ψ w) : Set (𝔼 n)) := by
  obtain ⟨-, hWbo, hψc, hψinj, -, -⟩ := id hl
  set F : Submodule ℝ (𝔼 n) := relTangent (n := n) C (ψ w) with hFdef
  have hFc : IsClosed (F : Set (𝔼 n)) := Submodule.closed_of_finiteDimensional F
  have hψat : ∀ w' ∈ Wb, ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ ψ w' := fun w' hw' ↦
    hψc.contMDiffAt (hWbo.mem_nhds hw')
  -- the open set `A` of parameters whose image is in `ri C ∩ U`
  have hN : IsEmbeddedSubmanifold (n := n) k (relInt (n := n) C) :=
    hk ▸ isEmbeddedSubmanifold_relInt hne htc hcpt
  have hQ' : IsEmbeddedSubmanifold (n := n) k (relInt (n := n) C ∩ U) := by
    refine isEmbeddedSubmanifold_of_local fun y hy ↦ ⟨relInt (n := n) C, U, hU, hy.2, hN, ?_⟩
    rw [inter_assoc, inter_self]
  have hψW : IsEmbeddedSubmanifold (n := n) k (ψ '' Wb) :=
    fun y _ ↦ ⟨univ, Wb, ψ, hl, mem_univ _⟩
  have hQ'sub : relInt (n := n) C ∩ U ⊆ ψ '' Wb := fun y hy ↦
    hCU ⟨relInt_subset C hy.1, hy.2⟩
  set A : Set (𝔼 k) := {w' | w' ∈ Wb ∧ ψ w' ∈ relInt (n := n) C ∩ U} with hAdef
  have hAo : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro w' hw'
    obtain ⟨Uy, hUy, hyUy, hsub⟩ :=
      exists_isOpen_inter_subset_of_isEmbeddedSubmanifold hQ' hψW hQ'sub hw'.2
    have h1 : Wb ∈ 𝓝 w' := hWbo.mem_nhds hw'.1
    have h2 : ψ ⁻¹' Uy ∈ 𝓝 w' := (hψat w' hw'.1).continuousAt.preimage_mem_nhds
      (hUy.mem_nhds hyUy)
    filter_upwards [h1, h2] with w'' hw''1 hw''2
    exact ⟨hw''1, hsub ⟨mem_image_of_mem ψ hw''1, hw''2⟩⟩
  -- the local inverse of `exp_q` at `0`
  have hinj0 : Injective (dExp (E := 𝔼 n) (ψ w) (0 : 𝔼 n)) := fun x y hxy ↦
    (dExp_zero_apply (ψ w) x).symm.trans (hxy.trans (dExp_zero_apply (ψ w) y))
  obtain ⟨V, hVs, hVu, hVr, -⟩ := exists_expMap_localInverse_nhds (n := n) (q := ψ w) hinj0
  have hq0 : expMap (E := 𝔼 n) (ψ w) (0 : 𝔼 n) = ψ w := expMap_zero _
  rw [hq0] at hVs hVu hVr
  set χ : (𝔼 k) → (𝔼 n) := fun w' ↦ V (ψ w') with hχdef
  have hEv : ∀ᶠ w' in 𝓝 w, w' ∈ Wb ∧ ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ V (ψ w') ∧
      expMap (E := 𝔼 n) (ψ w) (V (ψ w')) = ψ w' := by
    filter_upwards [hWbo.mem_nhds hw, (hψat w hw).continuousAt.eventually hVs,
      (hψat w hw).continuousAt.eventually hVr] with w' h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨G, hG, hGo, hwG⟩ := _root_.eventually_nhds_iff.1 hEv
  have hχat : ∀ w' ∈ G, ContDiffAt ℝ ∞ χ w' := fun w' hw' ↦
    contMDiffAt_iff_contDiffAt.1 ((hG w' hw').2.1.comp w' (hψat w' (hG w' hw').1))
  -- values of `χ` on `G ∩ A` lie in `E_q`
  have hχF : ∀ w' ∈ G ∩ A, χ w' ∈ F := by
    rintro w' ⟨hw'G, hw'A⟩
    by_cases h0 : χ w' = 0
    · rw [h0]; exact F.zero_mem
    · refine Submodule.subset_span ⟨h0, 1, one_pos, ?_⟩
      rw [one_smul]
      rw [(hG w' hw'G).2.2]
      exact hw'A.2.1
  have hderiv : ∀ w' ∈ G ∩ A, ∀ ξ : 𝔼 k, fderiv ℝ χ w' ξ ∈ F := fun w' hw' ξ ↦
    fderiv_apply_mem_of_eventually_mem ((hχat w' hw'.1).differentiableAt (by simp)) hFc
      (Filter.eventually_of_mem ((hGo.inter hAo).mem_nhds hw') fun w'' hw'' ↦ hχF w'' hw'') ξ
  -- density
  have hdense : w ∈ closure (G ∩ A) := by
    rw [mem_closure_iff_nhds]
    intro T hT
    obtain ⟨T', hT'T, hT'o, hwT'⟩ := _root_.mem_nhds_iff.1 hT
    obtain ⟨O, hO, hOiff⟩ := exists_isOpen_of_isLocalParam hl (hT'o.inter hGo)
    have hqO : ψ w ∈ O := (hOiff w hw).2 ⟨hwT', hwG⟩
    have hqcl : ψ w ∈ closure (relInt (n := n) C) := by
      rw [closure_relInt hne htc hcpt]; exact hqC
    obtain ⟨y, ⟨hyO, hyU⟩, hyN⟩ := mem_closure_iff.1 hqcl (O ∩ U) (hO.inter hU) ⟨hqO, hqU⟩
    obtain ⟨w'', hw''W, rfl⟩ := hCU ⟨relInt_subset C hyN, hyU⟩
    have := (hOiff w'' hw''W).1 hyO
    exact ⟨w'', hT'T this.1, this.2, hw''W, hyN, hyU⟩
  have : (𝓝[G ∩ A] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hdense
  -- `Dψ(w) = Dχ(w)`
  have hχw : ContDiffAt ℝ ∞ χ w := hχat w hwG
  have hA : HasFDerivAt χ (fderiv ℝ χ w) w := (hχw.differentiableAt (by simp)).hasFDerivAt
  have hAm : HasMFDerivAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) χ w (fderiv ℝ χ w) :=
    hasMFDerivAt_iff_hasFDerivAt.2 hA
  have hexp := hasMFDerivAt_expMap_fiber (E := 𝔼 n)
    (mem_expDomain_of_completeSpace (E := 𝔼 n) (ψ w) (V (ψ w)))
  have hcomp := HasMFDerivAt.comp w hexp hAm
  have hcomp' : HasMFDerivAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ψ w
      ((dExp (E := 𝔼 n) (ψ w) (V (ψ w))).comp (fderiv ℝ χ w)) :=
    hcomp.congr_of_eventuallyEq (by
      filter_upwards [hEv] with w' hw' using hw'.2.2.symm)
  have hV0 : V (ψ w) = 0 := hVu
  have hDeq : ∀ ξ : 𝔼 k, mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ψ w ξ = fderiv ℝ χ w ξ := by
    intro ξ
    rw [hcomp'.mfderiv]
    change dExp (E := 𝔼 n) (ψ w) (V (ψ w)) (fderiv ℝ χ w ξ) = _
    rw [hV0, dExp_zero_apply]
  rintro v ⟨ξ, hξ⟩
  have hcont : ContinuousAt (fun w' ↦ fderiv ℝ χ w' ξ) w :=
    ((hχw.fderiv_right (m := 0) (by simp)).continuousAt).clm_apply continuousAt_const
  have key : fderiv ℝ χ w ξ ∈ F :=
    hFc.mem_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun w' hw' ↦ hderiv w' hw' ξ)
  have hv : v = fderiv ℝ χ w ξ := hξ.symm.trans (hDeq ξ)
  rw [hv]
  exact key

/-- **`E_q = T_qW = range Dψ(w)`** in a local picture. -/
theorem relTangent_eq_range_mfderiv (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) {k : ℕ} (hk : setDim (n := n) C = k) {U : Set M} (hU : IsOpen U)
    {Wb : Set (𝔼 k)} {ψ : (𝔼 k) → M} (hl : IsLocalParam (n := n) k (ψ '' Wb) univ Wb ψ)
    (hCU : C ∩ U ⊆ ψ '' Wb) {w : 𝔼 k} (hw : w ∈ Wb) (hqC : ψ w ∈ C) (hqU : ψ w ∈ U) :
    (relTangent (n := n) C (ψ w) : Set (𝔼 n)) =
      Set.range (mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ψ w : (𝔼 k) →L[ℝ] (𝔼 n)) := by
  refine Subset.antisymm ?_ (range_mfderiv_subset_relTangent hne htc hcpt hk hU hl hCU hw hqC hqU)
  have hsub := relCone_subset_range_mfderiv htc hU hl hCU hw hqC hqU
  set D : (𝔼 k) →L[ℝ] (𝔼 n) := (mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ψ w : (𝔼 k) →L[ℝ] (𝔼 n)) with hD
  have h1 : relTangent (n := n) C (ψ w) ≤ LinearMap.range D.toLinearMap :=
    Submodule.span_le.2 fun v hv ↦ by
      obtain ⟨ξ, hξ⟩ := hsub hv
      exact ⟨ξ, hξ⟩
  intro v hv
  obtain ⟨ξ, hξ⟩ := LinearMap.mem_range.1 (h1 hv)
  exact ⟨ξ, hξ⟩

end RicciGeometry
