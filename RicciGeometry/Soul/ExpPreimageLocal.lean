module

public import RicciGeometry.Soul.RelTangentLocal
public import RicciGeometry.Soul.ExpPreimageOpenAux

/-!
# `exp_p⁻¹(ri C)` is open in `E_p` near `0` (local statement)

Lecture notes, Lemma 13.7, p. 77 ("`exp_p⁻¹(N)` is open in `T_cP`").

* `exists_isOpen_localExpPreimage` -- for `p ∈ C` there is an open neighbourhood `P` of `0 ∈ 𝔼 n` such
  that `{v ∈ E_p | v ∈ P ∧ exp_p v ∈ ri C}` is open in `E_p`.

Proof. Take the local picture `ψ` at `p` (`exists_local_picture`) and a local inverse `V` of `exp_p`
at `0`. On the open set `𝒪 = {ξ | ψ ξ ∈ ri C ∩ Y}` of parameters (`ri C ∩ Y` is a `k`-submanifold
inside `ψ(Wb)`, hence relatively open), `Φ = V ∘ ψ` takes values in the `k`-dimensional space `E_p`
(`D_p ⊆ E_p`) and has injective differential (`ψ = exp_p ∘ Φ`), hence is open as a map `𝒪 → E_p`
(inverse function theorem, `dim E_p = k`). The set in question is `P ∩ Φ(𝒪)`.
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

/-- **Local openness of `exp_p⁻¹(ri C)` in `E_p`** (local form). -/
theorem exists_isOpen_localExpPreimage (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) {p : M} (hp : p ∈ C) :
    ∃ P : Set (𝔼 n), IsOpen P ∧ (0 : 𝔼 n) ∈ P ∧
      IsOpen {v : relTangent (n := n) C p | (v : 𝔼 n) ∈ P ∧
        expMap (E := 𝔼 n) p (v : 𝔼 n) ∈ relInt (n := n) C} := by
  set k : ℕ := setDim (n := n) C with hk
  set N : Set M := relInt (n := n) C with hN
  set E : Submodule ℝ (𝔼 n) := relTangent (n := n) C p with hE
  obtain ⟨a, U, Wb, ι, ψ, -, hU, hpU, hWb, -, -, -, hl, hCU, ⟨ξp, hξp, hψξp⟩⟩ :=
    exists_local_picture hne htc hcpt hp
  have hinj0 : Injective (dExp (E := 𝔼 n) p (0 : 𝔼 n)) := fun x y hxy ↦
    (dExp_zero_apply p x).symm.trans (hxy.trans (dExp_zero_apply p y))
  obtain ⟨V, hVs, -, hVr, hVl⟩ := exists_expMap_localInverse_nhds (n := n) (q := p) hinj0
  have hexp0 : expMap (E := 𝔼 n) p (0 : 𝔼 n) = p := expMap_zero p
  rw [hexp0] at hVs hVr
  obtain ⟨Y₀, hY₀sub, hY₀o, hpY₀⟩ := _root_.eventually_nhds_iff.1 (hVs.and hVr)
  set Y : Set M := Y₀ ∩ U with hY
  have hYo : IsOpen Y := hY₀o.inter hU
  have hpY : p ∈ Y := ⟨hpY₀, hpU⟩
  have hYV : ∀ y ∈ Y, ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ V y := fun y hy ↦ (hY₀sub y hy.1).1
  have hYr : ∀ y ∈ Y, expMap (E := 𝔼 n) p (V y) = y := fun y hy ↦ (hY₀sub y hy.1).2
  -- the neighbourhood `P`
  have hPev : ∀ᶠ v in 𝓝 (0 : 𝔼 n), expMap (E := 𝔼 n) p v ∈ Y ∧ V (expMap (E := 𝔼 n) p v) = v := by
    refine Filter.Eventually.and ?_ hVl
    exact (continuous_expMap_fiber (E := 𝔼 n) p).continuousAt.eventually_mem (by
      show Y ∈ 𝓝 (expMap (E := 𝔼 n) p (0 : 𝔼 n))
      rw [hexp0]; exact hYo.mem_nhds hpY)
  obtain ⟨P, hPsub, hPo, h0P⟩ : ∃ P : Set (𝔼 n),
      (∀ y ∈ P, expMap (E := 𝔼 n) p y ∈ Y ∧ V (expMap (E := 𝔼 n) p y) = y) ∧ IsOpen P ∧
        (0 : 𝔼 n) ∈ P := _root_.eventually_nhds_iff.1 hPev
  refine ⟨P, hPo, h0P, ?_⟩
  -- the parametrization
  have hψcont : ContinuousOn ψ Wb := hl.2.2.1.continuousOn
  have hψat : ∀ ξ ∈ Wb, ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ ψ ξ := fun ξ hξ ↦
    hl.2.2.1.contMDiffAt (hWb.mem_nhds hξ)
  set Φ : (𝔼 k) → (𝔼 n) := fun ξ ↦ V (ψ ξ) with hΦ
  have hΦat : ∀ ξ ∈ Wb, ψ ξ ∈ Y → ContDiffAt ℝ ∞ Φ ξ := fun ξ hξ hy ↦
    contMDiffAt_iff_contDiffAt.1 ((hYV _ hy).comp ξ (hψat ξ hξ))
  -- the open set of parameters
  have hNk : IsEmbeddedSubmanifold (n := n) k N := isEmbeddedSubmanifold_relInt hne htc hcpt
  have hQ : IsEmbeddedSubmanifold (n := n) k (N ∩ Y) :=
    isEmbeddedSubmanifold_of_local fun y hy ↦ ⟨N, Y, hYo, hy.2, hNk, by rw [inter_assoc, inter_self]⟩
  have hW' : IsEmbeddedSubmanifold (n := n) k (ψ '' Wb) := fun q _ ↦ ⟨univ, Wb, ψ, hl, mem_univ _⟩
  have hQW : N ∩ Y ⊆ ψ '' Wb := fun y hy ↦ hCU ⟨relInt_subset (n := n) C hy.1, hy.2.2⟩
  set O : Set (𝔼 k) := Wb ∩ ψ ⁻¹' (N ∩ Y) with hO
  have hOopen : IsOpen O := by
    rw [isOpen_iff_mem_nhds]
    rintro ξ₀ ⟨hξ₀W, hξ₀⟩
    obtain ⟨U'', hU'', hψU'', hsub⟩ :=
      exists_isOpen_inter_subset_of_isEmbeddedSubmanifold hQ hW' hQW hξ₀
    have : Wb ∩ ψ ⁻¹' U'' ∈ 𝓝 ξ₀ :=
      (hψcont.isOpen_inter_preimage hWb hU'').mem_nhds ⟨hξ₀W, hψU''⟩
    filter_upwards [this] with ξ hξ
    exact ⟨hξ.1, hsub ⟨mem_image_of_mem ψ hξ.1, hξ.2⟩⟩
  have hexpΦ : ∀ ξ ∈ O, expMap (E := 𝔼 n) p (Φ ξ) = ψ ξ := fun ξ hξ ↦ hYr _ hξ.2.2
  -- `Φ` takes values in `E_p` on `O`
  have hΦE : ∀ ξ ∈ O, Φ ξ ∈ E := by
    intro ξ hξ
    by_cases h0 : Φ ξ = 0
    · rw [h0]; exact E.zero_mem
    · refine Submodule.subset_span ⟨h0, 1, one_pos, ?_⟩
      rw [one_smul, hexpΦ ξ hξ]; exact hξ.2.1
  -- the differential of `Φ`
  have hdψ : ∀ ξ ∈ O, mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ψ ξ =
      (dExp (E := 𝔼 n) p (Φ ξ)).comp (fderiv ℝ Φ ξ) := by
    intro ξ hξ
    have hexpd : HasMFDerivAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (fun v : 𝔼 n ↦ expMap (E := 𝔼 n) p v) (Φ ξ)
        (dExp (E := 𝔼 n) p (Φ ξ)) :=
      hasMFDerivAt_expMap_fiber (mem_expDomain_of_completeSpace (E := 𝔼 n) p (Φ ξ))
    have hΦd : HasMFDerivAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) Φ ξ (fderiv ℝ Φ ξ) :=
      hasMFDerivAt_iff_hasFDerivAt.2 ((hΦat ξ hξ.1 hξ.2.2).differentiableAt (by simp)).hasFDerivAt
    have hcomp := hexpd.comp ξ hΦd
    have hev : ψ =ᶠ[𝓝 ξ] (fun v : 𝔼 n ↦ expMap (E := 𝔼 n) p v) ∘ Φ := by
      filter_upwards [hOopen.mem_nhds hξ] with ξ' hξ'
      exact (hexpΦ ξ' hξ').symm
    exact (hcomp.congr_of_eventuallyEq hev).mfderiv
  have hFinj : ∀ ξ ∈ O, Injective (fderiv ℝ Φ ξ) := by
    intro ξ hξ x y hxy
    have h1 : mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ψ ξ x = mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ψ ξ y := by
      rw [hdψ ξ hξ]
      exact congrArg (dExp (E := 𝔼 n) p (Φ ξ)) hxy
    exact hl.2.2.2.1 ξ hξ.1 h1
  have hFE : ∀ ξ ∈ O, ∀ x, fderiv ℝ Φ ξ x ∈ E := fun ξ hξ x ↦
    fderiv_apply_mem_of_eventually_mem ((hΦat ξ hξ.1 hξ.2.2).differentiableAt (by simp))
      (Submodule.closed_of_finiteDimensional E) (Filter.mem_of_superset (hOopen.mem_nhds hξ) hΦE) x
  -- a continuous linear retraction onto `E_p`
  obtain ⟨Pr, hPr⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    (f := E.subtypeL) (Submodule.injective_subtype E)
  have hPrv : ∀ v : 𝔼 n, (hv : v ∈ E) → Pr v = ⟨v, hv⟩ := fun v hv ↦ hPr ⟨v, hv⟩
  set g : (𝔼 k) → E := fun ξ ↦ Pr (Φ ξ) with hg
  have hgv : ∀ ξ ∈ O, ((g ξ : E) : 𝔼 n) = Φ ξ := fun ξ hξ ↦ by
    rw [hg]; simp only; rw [hPrv _ (hΦE ξ hξ)]
  have hfin : Module.finrank ℝ (𝔼 k) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hE, finrank_relTangent hne htc hcpt hp]
  -- openness of `Φ(O)` in `E_p`
  have hGopen : IsOpen {v : E | (v : 𝔼 n) ∈ Φ '' O} := by
    rw [isOpen_iff_mem_nhds]
    rintro v₀ ⟨ξ₀, hξ₀, hΦξ₀⟩
    have hΦ₀ : ContDiffAt ℝ ∞ Φ ξ₀ := hΦat ξ₀ hξ₀.1 hξ₀.2.2
    have hgc : ContDiffAt ℝ ∞ g ξ₀ := Pr.contDiff.contDiffAt.comp ξ₀ hΦ₀
    set A : (𝔼 k) →L[ℝ] E := fderiv ℝ g ξ₀ with hA
    have hAeq : A = Pr.comp (fderiv ℝ Φ ξ₀) :=
      (Pr.hasFDerivAt.comp ξ₀ (hΦ₀.differentiableAt (by simp)).hasFDerivAt).fderiv
    have hAinj : Injective A := by
      intro x y hxy
      rw [hAeq] at hxy
      have h2 : Pr (fderiv ℝ Φ ξ₀ x) = Pr (fderiv ℝ Φ ξ₀ y) := hxy
      rw [hPrv _ (hFE ξ₀ hξ₀ x), hPrv _ (hFE ξ₀ hξ₀ y)] at h2
      exact hFinj ξ₀ hξ₀ (congrArg Subtype.val h2)
    have hAsurj : Surjective A :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin (f := A.toLinearMap)).1 hAinj
    let Aeq : (𝔼 k) ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective A
      (LinearMap.ker_eq_bot.2 hAinj) (LinearMap.range_eq_top.2 hAsurj)
    have hAeq' : ((Aeq : (𝔼 k) ≃L[ℝ] E) : (𝔼 k) →L[ℝ] E) = A :=
      ContinuousLinearEquiv.coe_ofBijective A (LinearMap.ker_eq_bot.2 hAinj)
        (LinearMap.range_eq_top.2 hAsurj)
    have hstrict : HasStrictFDerivAt g ((Aeq : (𝔼 k) ≃L[ℝ] E) : (𝔼 k) →L[ℝ] E) ξ₀ := by
      rw [hAeq']; exact hgc.hasStrictFDerivAt_fderiv (by simp)
    have hmap : Filter.map g (𝓝 ξ₀) = 𝓝 (g ξ₀) := hstrict.map_nhds_eq_of_equiv
    have h3 : g '' O ∈ 𝓝 (g ξ₀) := by
      have : g '' O ∈ Filter.map g (𝓝 ξ₀) := image_mem_map (hOopen.mem_nhds hξ₀)
      rwa [hmap] at this
    have hgv₀ : g ξ₀ = v₀ := Subtype.ext ((hgv ξ₀ hξ₀).trans hΦξ₀)
    rw [hgv₀] at h3
    refine Filter.mem_of_superset h3 ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    exact ⟨ξ, hξ, (hgv ξ hξ).symm⟩
  -- the identification of the set
  have hset : {v : E | (v : 𝔼 n) ∈ P ∧ expMap (E := 𝔼 n) p (v : 𝔼 n) ∈ N} =
      {v : E | (v : 𝔼 n) ∈ P} ∩ {v : E | (v : 𝔼 n) ∈ Φ '' O} := by
    ext v
    constructor
    · rintro ⟨hvP, hvN⟩
      obtain ⟨hvY, hvV⟩ := hPsub _ hvP
      have hvψ : expMap (E := 𝔼 n) p (v : 𝔼 n) ∈ ψ '' Wb := hCU ⟨relInt_subset (n := n) C hvN, hvY.2⟩
      obtain ⟨ξ, hξW, hξ⟩ := hvψ
      have hξO : ξ ∈ O := ⟨hξW, by show ψ ξ ∈ N ∩ Y; rw [hξ]; exact ⟨hvN, hvY⟩⟩
      refine ⟨hvP, ξ, hξO, ?_⟩
      show V (ψ ξ) = (v : 𝔼 n)
      rw [hξ]; exact hvV
    · rintro ⟨hvP, ξ, hξO, hξ⟩
      refine ⟨hvP, ?_⟩
      rw [← hξ, hexpΦ ξ hξO]
      exact hξO.2.1
  rw [hset]
  exact (hPo.preimage continuous_subtype_val).inter hGopen

end RicciGeometry
