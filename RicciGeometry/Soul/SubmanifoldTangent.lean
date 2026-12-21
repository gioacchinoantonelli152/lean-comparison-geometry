module

public import RicciGeometry.Soul.Submanifold

/-!
# Tangent spaces and locality of embedded submanifolds (soul theorem, Lecture 13)

* `IsLocalParam.restrict_of_inter_eq` -- a parametrization of `N` near `p` restricts to a
  parametrization of any `Q` that agrees with `N` on an open set;
* `isEmbeddedSubmanifold_of_local`, `submanifoldTangent_congr_of_inter_eq` -- locality;
* `mfderiv_range_subset_of_isLocalParam` -- two parametrizations of `N` at the same point have the same
  differential range;
* `submanifoldTangent_eq_range` -- `T_pN` is the range of `dφ` for any parametrization `φ` through `p`;
* `exists_submodule_submanifoldTangent` -- `T_pN` is a `k`-dimensional linear subspace of `𝔼 n`.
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

/-- A parametrization of `N` restricts to a parametrization of any `Q` with `N ∩ U = Q ∩ U`, `U`
open. -/
theorem IsLocalParam.restrict_of_inter_eq {k : ℕ} {N Q U₁ U : Set M} {W : Set (𝔼 k)}
    {φ : (𝔼 k) → M} (h : IsLocalParam (n := n) k N U₁ W φ) (hU : IsOpen U)
    (hNQ : N ∩ U = Q ∩ U) :
    IsLocalParam (n := n) k Q (U₁ ∩ U) (W ∩ φ ⁻¹' U) φ := by
  obtain ⟨hU₁, hW, hφ, hinj, himg, hemb⟩ := h
  refine ⟨hU₁.inter hU, hφ.continuousOn.isOpen_inter_preimage hW hU,
    hφ.mono inter_subset_left, fun w hw ↦ hinj w hw.1, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨w, ⟨hwW, hwU⟩, rfl⟩
      have h1 : φ w ∈ N ∩ U₁ := himg ▸ ⟨w, hwW, rfl⟩
      have h2 : φ w ∈ N ∩ U := ⟨h1.1, hwU⟩
      rw [hNQ] at h2
      exact ⟨h2.1, h1.2, hwU⟩
    · rintro ⟨hxQ, hxU₁, hxU⟩
      have h1 : x ∈ N ∩ U := by rw [hNQ]; exact ⟨hxQ, hxU⟩
      have h2 : x ∈ φ '' W := himg ▸ ⟨h1.1, hxU₁⟩
      obtain ⟨w, hwW, rfl⟩ := h2
      exact ⟨w, ⟨hwW, hxU⟩, rfl⟩
  · have : (W ∩ φ ⁻¹' U).domRestrict φ =
        (W.domRestrict φ) ∘ (Set.inclusion (inter_subset_left : W ∩ φ ⁻¹' U ⊆ W)) := rfl
    rw [this]
    exact hemb.comp (IsEmbedding.inclusion _)

/-- Embedded submanifolds are a local notion: if near each point of `N` the set `N` agrees with an
embedded `k`-submanifold, then `N` is an embedded `k`-submanifold. -/
theorem isEmbeddedSubmanifold_of_local {k : ℕ} {N : Set M}
    (h : ∀ p ∈ N, ∃ (Q U : Set M), IsOpen U ∧ p ∈ U ∧ IsEmbeddedSubmanifold (n := n) k Q ∧
      N ∩ U = Q ∩ U) : IsEmbeddedSubmanifold (n := n) k N := by
  intro p hp
  obtain ⟨Q, U, hU, hpU, hQ, hNQ⟩ := h p hp
  have hpQ : p ∈ Q := (show p ∈ Q ∩ U from hNQ ▸ ⟨hp, hpU⟩).1
  obtain ⟨U₁, W, φ, hl, hpU₁⟩ := hQ p hpQ
  exact ⟨U₁ ∩ U, W ∩ φ ⁻¹' U, φ, hl.restrict_of_inter_eq hU hNQ.symm, hpU₁, hpU⟩

/-- Locally equal sets have equal tangent sets. -/
theorem submanifoldTangent_congr_of_inter_eq {k : ℕ} {N Q U : Set M} (hU : IsOpen U) {p : M}
    (hp : p ∈ U) (hNQ : N ∩ U = Q ∩ U) :
    submanifoldTangent (n := n) k N p = submanifoldTangent (n := n) k Q p := by
  have key : ∀ {N Q : Set M}, N ∩ U = Q ∩ U →
      submanifoldTangent (n := n) k N p ⊆ submanifoldTangent (n := n) k Q p := by
    intro N Q hNQ v hv
    obtain ⟨U₁, W, φ, hl, w, hw, hφw, ξ, hξ⟩ := hv
    exact ⟨U₁ ∩ U, W ∩ φ ⁻¹' U, φ, hl.restrict_of_inter_eq hU hNQ, w,
      ⟨hw, by rw [mem_preimage, hφw]; exact hp⟩, hφw, ξ, hξ⟩
  exact Subset.antisymm (key hNQ) (key hNQ.symm)

/-- A parametrization `φ₁` of `Q ⊆ N` factors through a parametrization `φ₂` of `N` near a common
point through a `C^∞` map `χ` of `𝔼 k` (this is where the embedding property is used). -/
theorem exists_factor_of_isLocalParam {k : ℕ} {N Q U₁ U₂ : Set M} {W₁ W₂ : Set (𝔼 k)}
    {φ₁ φ₂ : (𝔼 k) → M} (h₁ : IsLocalParam (n := n) k Q U₁ W₁ φ₁)
    (h₂ : IsLocalParam (n := n) k N U₂ W₂ φ₂) (hQN : Q ⊆ N) {w₁ w₂ : 𝔼 k} (hw₁ : w₁ ∈ W₁)
    (hw₂ : w₂ ∈ W₂) (hp : φ₁ w₁ = φ₂ w₂) :
    ∃ χ : (𝔼 k) → (𝔼 k), ContDiffAt ℝ ∞ χ w₁ ∧ χ w₁ = w₂ ∧ φ₁ =ᶠ[𝓝 w₁] φ₂ ∘ χ := by
  obtain ⟨hU₁, hW₁, hφ₁, hinj₁, himg₁, hemb₁⟩ := h₁
  obtain ⟨hU₂, hW₂, hφ₂, hinj₂, himg₂, hemb₂⟩ := h₂
  have hφ₂at : ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ φ₂ w₂ := hφ₂.contMDiffAt (hW₂.mem_nhds hw₂)
  have hφ₁at : ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ φ₁ w₁ := hφ₁.contMDiffAt (hW₁.mem_nhds hw₁)
  -- the chart `e` at `p = φ₂ w₂`
  set e : M → 𝔼 n := ⇑(extChartAt 𝓘(ℝ, 𝔼 n) (φ₂ w₂)) with he
  obtain ⟨hf₂, hD⟩ := hasFDerivAt_extChartAt_comp (n := n) hφ₂at
  have hf₁ : ContDiffAt ℝ ∞ (e ∘ φ₁) w₁ :=
    ((contMDiffAt_extChartAt' (I := 𝓘(ℝ, 𝔼 n)) (n := ∞) (x := φ₂ w₂)
      (by rw [← hp]; exact mem_chart_source _ _)).comp w₁ hφ₁at).contDiffAt
  -- a continuous left inverse `L` of the injective differential
  set D : (𝔼 k) →L[ℝ] (𝔼 n) :=
    (mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ₂ w₂ : (𝔼 k) →L[ℝ] (𝔼 n)) with hDdef
  have hDinj : Injective D := hinj₂ w₂ hw₂
  obtain ⟨g, hg⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hDinj)
  set L : (𝔼 n) →L[ℝ] (𝔼 k) := LinearMap.toContinuousLinearMap g with hLdef
  have hLD : ∀ x, L (D x) = x := fun x ↦ congr($hg x)
  -- `h = L ∘ e ∘ φ₂` has derivative the identity at `w₂`
  have hhc : ContDiffAt ℝ ∞ (fun w ↦ L (e (φ₂ w))) w₂ := L.contDiff.contDiffAt.comp w₂ hf₂
  have hhd : HasFDerivAt (fun w ↦ L (e (φ₂ w))) (L.comp D) w₂ := L.hasFDerivAt.comp w₂ hD
  have hLDid : L.comp D = ((ContinuousLinearEquiv.refl ℝ (𝔼 k) : (𝔼 k) ≃L[ℝ] (𝔼 k)) :
      (𝔼 k) →L[ℝ] (𝔼 k)) := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    exact hLD x
  rw [hLDid] at hhd
  set ginv : (𝔼 k) → (𝔼 k) := hhc.localInverse hhd (by simp) with hginvdef
  have hginvc : ContDiffAt ℝ ∞ ginv (L (e (φ₂ w₂))) := hhc.to_localInverse hhd (by simp)
  have hleft : ∀ᶠ w in 𝓝 w₂, ginv (L (e (φ₂ w))) = w :=
    (hhc.hasStrictFDerivAt hhd (by simp)).eventually_left_inverse
  have hginvw : ginv (L (e (φ₂ w₂))) = w₂ := hhc.localInverse_apply_image hhd (by simp)
  obtain ⟨V, hV, hVopen, hw₂V⟩ := _root_.eventually_nhds_iff.1 hleft
  -- the embedding property of `φ₂` gives an open `O` of `M` cutting out `V`
  obtain ⟨O, hOopen, hO⟩ := hemb₂.isInducing.isOpen_iff.1
    (hVopen.preimage (continuous_subtype_val : Continuous ((↑) : W₂ → 𝔼 k)))
  have hpO : φ₂ w₂ ∈ O := by
    have : (⟨w₂, hw₂⟩ : W₂) ∈ (W₂.domRestrict φ₂) ⁻¹' O := by rw [hO]; exact hw₂V
    exact this
  have hpU₂ : φ₂ w₂ ∈ U₂ := (show φ₂ w₂ ∈ N ∩ U₂ from himg₂ ▸ mem_image_of_mem φ₂ hw₂).2
  have ev1 : ∀ᶠ w in 𝓝 w₁, w ∈ W₁ := hW₁.mem_nhds hw₁
  have ev2 : ∀ᶠ w in 𝓝 w₁, φ₁ w ∈ O ∩ U₂ :=
    hφ₁at.continuousAt.eventually_mem
      ((hOopen.inter hU₂).mem_nhds (by rw [hp]; exact ⟨hpO, hpU₂⟩))
  set χ : (𝔼 k) → (𝔼 k) := fun w ↦ ginv (L (e (φ₁ w))) with hχdef
  have heq : φ₁ =ᶠ[𝓝 w₁] φ₂ ∘ χ := by
    filter_upwards [ev1, ev2] with w hwW hwOU
    have h1 : φ₁ w ∈ N ∩ U₂ :=
      ⟨hQN (show φ₁ w ∈ Q ∩ U₁ from himg₁ ▸ mem_image_of_mem φ₁ hwW).1, hwOU.2⟩
    rw [← himg₂] at h1
    obtain ⟨w', hw'W, hw'eq⟩ := h1
    have hw'V : w' ∈ V := by
      have : (⟨w', hw'W⟩ : W₂) ∈ (W₂.domRestrict φ₂) ⁻¹' O := by
        show φ₂ w' ∈ O
        rw [hw'eq]; exact hwOU.1
      rw [hO] at this
      exact this
    have h2 := hV w' hw'V
    have h3 : ginv (L (e (φ₁ w))) = w' := by
      rw [← hw'eq]; exact h2
    show φ₁ w = φ₂ (ginv (L (e (φ₁ w))))
    rw [h3, hw'eq]
  have hpt : L (e (φ₁ w₁)) = L (e (φ₂ w₂)) := by rw [hp]
  refine ⟨χ, ?_, ?_, heq⟩
  · have h1 : ContDiffAt ℝ ∞ ginv (L (e (φ₁ w₁))) := by rw [hpt]; exact hginvc
    exact h1.comp w₁ (L.contDiff.contDiffAt.comp w₁ hf₁)
  · show ginv (L (e (φ₁ w₁))) = w₂
    rw [hpt]; exact hginvw

/-- Chain rule for a factorization `φ₁ = φ₂ ∘ χ` near `w₁`, with `χ w₁ = w₂`. -/
theorem mfderiv_factor {k : ℕ} {φ₁ φ₂ : (𝔼 k) → M} {χ : (𝔼 k) → (𝔼 k)} {w₁ w₂ : 𝔼 k}
    (hφ₂ : ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ φ₂ w₂) (hχc : ContDiffAt ℝ ∞ χ w₁)
    (hχw : χ w₁ = w₂) (heq : φ₁ =ᶠ[𝓝 w₁] φ₂ ∘ χ) (ξ : 𝔼 k) :
    mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ₁ w₁ ξ =
      mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ₂ w₂ (fderiv ℝ χ w₁ ξ) := by
  have hmd₂ : MDifferentiableAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ₂ w₂ := hφ₂.mdifferentiableAt (by simp)
  have hχd : DifferentiableAt ℝ χ w₁ := hχc.differentiableAt (by simp)
  have hmdχ : MDifferentiableAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 k) χ w₁ := hχd.mdifferentiableAt
  have hmd₂' : MDifferentiableAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ₂ (χ w₁) := by
    rw [hχw]; exact hmd₂
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, 𝔼 k)) (I' := 𝓘(ℝ, 𝔼 k)) (I'' := 𝓘(ℝ, 𝔼 n)) w₁
    (g := φ₂) (f := χ) hmd₂' hmdχ
  have hχm : mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 k) χ w₁ = fderiv ℝ χ w₁ :=
    hχd.hasFDerivAt.hasMFDerivAt.mfderiv
  have hsame : ∀ c : 𝔼 k, c = w₂ → ∀ ζ : 𝔼 k,
      mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ₂ c ζ = mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ₂ w₂ ζ := by
    rintro c rfl ζ; rfl
  have hE : mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ₁ w₁ ξ =
      mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) (φ₂ ∘ χ) w₁ ξ :=
    DFunLike.congr_fun heq.mfderiv_eq ξ
  rw [hE, hcomp]
  have h2 := hsame _ hχw (fderiv ℝ χ w₁ ξ)
  have h3 : mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ₂ (χ w₁) (mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 k) χ w₁ ξ) =
      mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ₂ (χ w₁) (fderiv ℝ χ w₁ ξ) :=
    congrArg (mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ₂ (χ w₁)) (DFunLike.congr_fun hχm ξ)
  exact h3.trans h2

/-- Two parametrizations through the same point have comparable differentials: the range of
`dφ₁(w₁)` lies in the range of `dφ₂(w₂)`. -/
theorem mfderiv_range_subset_of_isLocalParam {k : ℕ} {N Q U₁ U₂ : Set M} {W₁ W₂ : Set (𝔼 k)}
    {φ₁ φ₂ : (𝔼 k) → M} (h₁ : IsLocalParam (n := n) k Q U₁ W₁ φ₁)
    (h₂ : IsLocalParam (n := n) k N U₂ W₂ φ₂) (hQN : Q ⊆ N) {w₁ w₂ : 𝔼 k} (hw₁ : w₁ ∈ W₁)
    (hw₂ : w₂ ∈ W₂) (hp : φ₁ w₁ = φ₂ w₂) (ξ : 𝔼 k) :
    ∃ η : 𝔼 k, mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ₂ w₂ η =
      mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ₁ w₁ ξ := by
  obtain ⟨χ, hχc, hχw, heq⟩ := exists_factor_of_isLocalParam h₁ h₂ hQN hw₁ hw₂ hp
  have hφ₂at : ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ φ₂ w₂ :=
    h₂.2.2.1.contMDiffAt (h₂.2.1.mem_nhds hw₂)
  exact ⟨fderiv ℝ χ w₁ ξ, (mfderiv_factor hφ₂at hχc hχw heq ξ).symm⟩

/-- The embedding property: an open subset `V` of the parameter domain is cut out by an open subset
of `M`. -/
theorem exists_isOpen_of_isLocalParam {k : ℕ} {N U : Set M} {W : Set (𝔼 k)} {φ : (𝔼 k) → M}
    (h : IsLocalParam (n := n) k N U W φ) {V : Set (𝔼 k)} (hV : IsOpen V) :
    ∃ O : Set M, IsOpen O ∧ ∀ w ∈ W, φ w ∈ O ↔ w ∈ V := by
  obtain ⟨O, hO, hOeq⟩ := h.2.2.2.2.2.isInducing.isOpen_iff.1
    (hV.preimage (continuous_subtype_val : Continuous ((↑) : W → 𝔼 k)))
  refine ⟨O, hO, fun w hw ↦ ?_⟩
  have := Set.ext_iff.1 hOeq ⟨w, hw⟩
  simpa using this

/-- `T_pN` is the range of `dφ(w)` for any parametrization `φ` of `N` with `φ w = p`
(independence of `φ`). -/
theorem submanifoldTangent_eq_range {k : ℕ} {N U : Set M} {W : Set (𝔼 k)} {φ : (𝔼 k) → M}
    (h : IsLocalParam (n := n) k N U W φ) {w : 𝔼 k} (hw : w ∈ W) :
    submanifoldTangent (n := n) k N (φ w) =
      Set.range (mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ w : (𝔼 k) →L[ℝ] (𝔼 n)) := by
  ext v
  constructor
  · rintro ⟨U₂, W₂, φ₂, h₂, w₂, hw₂, hφ₂, ξ, hξ⟩
    obtain ⟨η, hη⟩ := mfderiv_range_subset_of_isLocalParam h₂ h subset_rfl hw₂ hw hφ₂ ξ
    exact ⟨η, hη.trans hξ⟩
  · rintro ⟨ξ, rfl⟩
    exact ⟨U, W, φ, h, w, hw, rfl, ξ, rfl⟩

/-- `T_pN` is a `k`-dimensional linear subspace of `T_pM = 𝔼 n`. -/
theorem exists_submodule_submanifoldTangent {k : ℕ} {N : Set M}
    (hN : IsEmbeddedSubmanifold (n := n) k N) {p : M} (hp : p ∈ N) :
    ∃ E : Submodule ℝ (𝔼 n), (E : Set (𝔼 n)) = submanifoldTangent (n := n) k N p ∧
      Module.finrank ℝ E = k := by
  obtain ⟨U, W, φ, hl, hpU⟩ := hN p hp
  obtain ⟨-, -, -, hinj, himg, -⟩ := id hl
  have hmem : p ∈ φ '' W := himg ▸ ⟨hp, hpU⟩
  obtain ⟨w, hwW, rfl⟩ := hmem
  let D : (𝔼 k) →L[ℝ] (𝔼 n) := mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ w
  have hD : Injective D := hinj w hwW
  refine ⟨LinearMap.range D.toLinearMap, ?_, ?_⟩
  · rw [LinearMap.coe_range, submanifoldTangent_eq_range hl hwW]
    rfl
  · rw [LinearMap.finrank_range_of_inj hD]
    simp

end RicciGeometry
