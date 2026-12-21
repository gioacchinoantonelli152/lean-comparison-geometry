module

public import RicciGeometry.Soul.RelTangentLocalCore

/-!
# The local picture `W = exp_a(T_aN) ∩ U`, `E_p = T_pW`, `dim E_p = k`

Lecture notes, Lemma 13.7, items 6-8 (pp. 74-77): "for `a ∈ N` near `p`, `C ∩ U ⊆ W := exp_a(T_aN) ∩ U`,
`E_p := T_pW`".

* `exists_local_picture_of_injective` -- for `a ∈ N`, `exp_a u ∈ C` and `D exp_a(u)` injective there
  are an open `U ∋ exp_a u`, an open `Wb ⊆ T_aN ≅ 𝔼 k` (through `ι`) and the parametrization
  `ψ = exp_a ∘ ι` of the `k`-submanifold `ψ(Wb)` (an open piece of `exp_a(T_aN)`) with
  `C ∩ U ⊆ ψ(Wb)`;
* `exists_local_picture` -- such a picture around every `p ∈ C` (`a = p` for `p ∈ N`; `a` the midpoint
  of a minimizing segment to `N` for `p ∈ bd C`);
* `relTangent_eq_submanifoldTangent_localPicture` -- `E_q = T_q W` (printed definition) for `q ∈ C ∩ U`;
* `finrank_relTangent` -- `dim E_p = k` for every `p ∈ C`.

`W` is realised as the image `ψ(Wb)` of an open subset of `T_aN` (the global set `exp_a(T_aN) ∩ U` is in
general not a submanifold since `exp_a` need not be injective).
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

/-- **The local picture at `exp_a u`** (`a ∈ N`, `D exp_a(u)` injective). -/
theorem exists_local_picture_of_injective (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) {a : M} (ha : a ∈ relInt (n := n) C) {u : 𝔼 n}
    (hu : expMap (E := 𝔼 n) a u ∈ C) (hinj : Injective (dExp (E := 𝔼 n) a u)) :
    ∃ (U : Set M) (Wb : Set (𝔼 (setDim (n := n) C))) (ι : (𝔼 (setDim (n := n) C)) →L[ℝ] (𝔼 n))
      (ψ : (𝔼 (setDim (n := n) C)) → M),
      IsOpen U ∧ expMap (E := 𝔼 n) a u ∈ U ∧ IsOpen Wb ∧ Injective ι ∧
      Set.range ι = submanifoldTangent (n := n) (setDim (n := n) C) (relInt (n := n) C) a ∧
      (∀ ξ, ψ ξ = expMap (E := 𝔼 n) a (ι ξ)) ∧
      IsLocalParam (n := n) (setDim (n := n) C) (ψ '' Wb) univ Wb ψ ∧
      C ∩ U ⊆ ψ '' Wb ∧ expMap (E := 𝔼 n) a u ∈ ψ '' Wb := by
  set k : ℕ := setDim (n := n) C with hk
  obtain ⟨E, hE, hfin⟩ := exists_submodule_submanifoldTangent (n := n)
    (isEmbeddedSubmanifold_relInt hne htc hcpt) ha
  -- the linear parametrization of `T_aN`
  have hdim : Module.finrank ℝ (𝔼 k) = Module.finrank ℝ E := by
    rw [hfin, finrank_euclideanSpace_fin]
  let e : (𝔼 k) ≃ₗ[ℝ] E := LinearEquiv.ofFinrankEq _ _ hdim
  let ι : (𝔼 k) →L[ℝ] (𝔼 n) := LinearMap.toContinuousLinearMap (E.subtype ∘ₗ e.toLinearMap)
  have hιapp : ∀ ξ, ι ξ = (e ξ : 𝔼 n) := fun ξ ↦ rfl
  have hι : Injective ι := fun x y hxy ↦ e.injective (Subtype.ext (by simpa [hιapp] using hxy))
  have hrange : Set.range ι = submanifoldTangent (n := n) k (relInt (n := n) C) a := by
    rw [← hE]
    ext v
    constructor
    · rintro ⟨ξ, rfl⟩; exact (e ξ).2
    · intro hv
      exact ⟨e.symm ⟨v, hv⟩, by simp [hιapp]⟩
  have huT : u ∈ Set.range ι := by
    rw [hrange]; exact mem_submanifoldTangent_of_expMap_mem hne htc hcpt ha hu
  obtain ⟨ξp, hξp⟩ := huT
  obtain ⟨P, hP⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    (f := ι) hι
  -- the parametrization
  set ψ : (𝔼 k) → M := fun ξ ↦ expMap (E := 𝔼 n) a (ι ξ) with hψdef
  have hexpsm : ∀ v : 𝔼 n, ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞
      (fun v : 𝔼 n ↦ expMap (E := 𝔼 n) a v) v := fun v ↦
    contMDiffAt_expMap_fiber (mem_expDomain_of_completeSpace (E := 𝔼 n) a v)
  have hψsm : ∀ ξ, ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ ψ ξ := fun ξ ↦
    (hexpsm (ι ξ)).comp ξ ι.contDiff.contMDiff.contMDiffAt
  have hψev : ∀ᶠ ξ in 𝓝 ξp, ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ ψ ξ :=
    Filter.Eventually.of_forall hψsm
  have hexpd : HasMFDerivAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (fun v : 𝔼 n ↦ expMap (E := 𝔼 n) a v) (ι ξp)
      (dExp (E := 𝔼 n) a (ι ξp)) :=
    hasMFDerivAt_expMap_fiber (mem_expDomain_of_completeSpace (E := 𝔼 n) a (ι ξp))
  have hιd : HasMFDerivAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ι ξp ι :=
    hasMFDerivAt_iff_hasFDerivAt.2 ι.hasFDerivAt
  have hψd := HasMFDerivAt.comp ξp hexpd hιd
  have hψinjξ : Injective (mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ψ ξp) := by
    have hmf : mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ψ ξp = (dExp (E := 𝔼 n) a (ι ξp)).comp ι :=
      hψd.mfderiv
    intro x y hxy
    rw [hmf] at hxy
    have hxy' : dExp (E := 𝔼 n) a (ι ξp) (ι x) = dExp (E := 𝔼 n) a (ι ξp) (ι y) := hxy
    rw [hξp] at hxy'
    exact hι (hinj hxy')
  obtain ⟨Wb, hWb, hξpWb, hψc, hψinj, hψemb⟩ :=
    exists_isOpen_isEmbedding_of_injective_mfderiv hψev hψinjξ
  -- the local inverse of `exp_a` at `u`
  obtain ⟨V, hVs, hVu, hVr, -⟩ := exists_expMap_localInverse_nhds (n := n) (q := a) hinj
  set p : M := expMap (E := 𝔼 n) a u with hp
  have hOu : u ∈ P ⁻¹' Wb := by
    show P u ∈ Wb
    rw [← hξp, hP]; exact hξpWb
  have hVcont : ContinuousAt V p := hVs.self_of_nhds.continuousAt
  have hVO : ∀ᶠ y in 𝓝 p, V y ∈ P ⁻¹' Wb :=
    hVcont.eventually_mem ((hWb.preimage P.continuous).mem_nhds (by rw [hVu]; exact hOu))
  obtain ⟨U, hUev, hUo, hpU⟩ := _root_.eventually_nhds_iff.1 (hVr.and hVO)
  -- `C ∩ U ⊆ ψ(Wb)`
  have hCU : C ∩ U ⊆ ψ '' Wb := by
    rintro y ⟨hyC, hyU⟩
    obtain ⟨h1, h2⟩ := hUev y hyU
    have hyT : V y ∈ Set.range ι := by
      rw [hrange]
      exact mem_submanifoldTangent_of_expMap_mem hne htc hcpt ha (by rw [h1]; exact hyC)
    obtain ⟨ξ, hξ⟩ := hyT
    have hξW : ξ ∈ Wb := by
      have : P (V y) ∈ Wb := h2
      rwa [← hξ, hP] at this
    exact ⟨ξ, hξW, by rw [hψdef]; simp only [hξ]; exact h1⟩
  have hpψ : p ∈ ψ '' Wb := ⟨ξp, hξpWb, by simp only [hψdef, hξp]; exact hp.symm⟩
  exact ⟨U, Wb, ι, ψ, hUo, hpU, hWb, hι, hrange, fun ξ ↦ rfl,
    ⟨isOpen_univ, hWb, hψc, hψinj, (inter_univ _).symm, hψemb⟩, hCU, hpψ⟩

/-- **A local picture around every `p ∈ C`.** -/
theorem exists_local_picture (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) {p : M} (hp : p ∈ C) :
    ∃ (a : M) (U : Set M) (Wb : Set (𝔼 (setDim (n := n) C))) (ι : (𝔼 (setDim (n := n) C)) →L[ℝ] (𝔼 n))
      (ψ : (𝔼 (setDim (n := n) C)) → M),
      a ∈ relInt (n := n) C ∧ IsOpen U ∧ p ∈ U ∧ IsOpen Wb ∧ Injective ι ∧
      Set.range ι = submanifoldTangent (n := n) (setDim (n := n) C) (relInt (n := n) C) a ∧
      (∀ ξ, ψ ξ = expMap (E := 𝔼 n) a (ι ξ)) ∧
      IsLocalParam (n := n) (setDim (n := n) C) (ψ '' Wb) univ Wb ψ ∧
      C ∩ U ⊆ ψ '' Wb ∧ p ∈ ψ '' Wb := by
  by_cases hpN : p ∈ relInt (n := n) C
  · have hinj : Injective (dExp (E := 𝔼 n) p (0 : 𝔼 n)) := fun x y hxy ↦
      (dExp_zero_apply p x).symm.trans (hxy.trans (dExp_zero_apply p y))
    have h0 : expMap (E := 𝔼 n) p (0 : 𝔼 n) = p := expMap_zero p
    obtain ⟨U, Wb, ι, ψ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      exists_local_picture_of_injective hne htc hcpt hpN (u := 0) (by rw [h0]; exact hp) hinj
    rw [h0] at h2 h9
    exact ⟨p, U, Wb, ι, ψ, hpN, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · obtain ⟨a, ha, u, hu, hinj⟩ :=
      exists_dExp_injective_of_mem_relBd hne htc hcpt (show p ∈ relBd (n := n) C from ⟨hp, hpN⟩)
    obtain ⟨U, Wb, ι, ψ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      exists_local_picture_of_injective hne htc hcpt ha (u := u) (by rw [hu]; exact hp) hinj
    rw [hu] at h2 h9
    exact ⟨a, U, Wb, ι, ψ, ha, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- **`E_q = T_qW`** (the printed definition) in the local picture, for every `q ∈ C ∩ U`. -/
theorem relTangent_eq_submanifoldTangent_localPicture (hne : C.Nonempty)
    (htc : IsTotallyConvex (n := n) C) (hcpt : IsCompact C) {U : Set M} (hU : IsOpen U)
    {Wb : Set (𝔼 (setDim (n := n) C))} {ψ : (𝔼 (setDim (n := n) C)) → M}
    (hl : IsLocalParam (n := n) (setDim (n := n) C) (ψ '' Wb) univ Wb ψ)
    (hCU : C ∩ U ⊆ ψ '' Wb) {q : M} (hqC : q ∈ C) (hqU : q ∈ U) (hq : q ∈ ψ '' Wb) :
    (relTangent (n := n) C q : Set (𝔼 n)) =
      submanifoldTangent (n := n) (setDim (n := n) C) (ψ '' Wb) q := by
  obtain ⟨w, hw, rfl⟩ := hq
  rw [submanifoldTangent_eq_range hl hw]
  exact relTangent_eq_range_mfderiv hne htc hcpt rfl hU hl hCU hw hqC hqU

/-- **`dim E_p = k`** for every `p ∈ C` (Lemma 13.7, `E_p` is `k`-dimensional). -/
theorem finrank_relTangent (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) {p : M} (hp : p ∈ C) :
    Module.finrank ℝ (relTangent (n := n) C p) = setDim (n := n) C := by
  obtain ⟨a, U, Wb, ι, ψ, -, hU, hpU, hWb, -, -, -, hl, hCU, ⟨w, hw, rfl⟩⟩ :=
    exists_local_picture hne htc hcpt hp
  have hset := relTangent_eq_range_mfderiv hne htc hcpt rfl hU hl hCU hw hp hpU
  set D : (𝔼 (setDim (n := n) C)) →L[ℝ] (𝔼 n) :=
    (mfderiv 𝓘(ℝ, 𝔼 (setDim (n := n) C)) 𝓘(ℝ, 𝔼 n) ψ w :
      (𝔼 (setDim (n := n) C)) →L[ℝ] (𝔼 n)) with hD
  have hsub : relTangent (n := n) C (ψ w) = LinearMap.range D.toLinearMap :=
    SetLike.coe_injective (by rw [hset]; rfl)
  have hinjD : Injective D.toLinearMap := hl.2.2.2.1 w hw
  rw [hsub, LinearMap.finrank_range_of_inj hinjD]
  simp

end RicciGeometry
