module

public import RicciGeometry.Soul.SubmanifoldTangent

/-!
# Openness of full-dimensional and relatively open submanifolds (soul theorem, Lecture 13)

* `isOpen_of_isEmbeddedSubmanifold_dim` -- an `n`-dimensional embedded submanifold is open
  (inverse function theorem);
* `setDim_lt_of_interior_eq_empty` -- empty interior implies `dim C < n`;
* `exists_isOpen_inter_subset_of_isEmbeddedSubmanifold` -- a `k`-submanifold contained in a
  `k`-submanifold is relatively open in it.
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

/-- An `n`-dimensional embedded submanifold is open (supporting; inverse function theorem). -/
theorem isOpen_of_isEmbeddedSubmanifold_dim [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] {Q : Set M}
    (h : IsEmbeddedSubmanifold (n := n) n Q) : IsOpen Q := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨U, W, φ, ⟨hU, hW, hφ, hinj, himg, -⟩, hpU⟩ := h p hp
  have hmem : p ∈ φ '' W := himg ▸ ⟨hp, hpU⟩
  obtain ⟨w, hwW, rfl⟩ := hmem
  have hφat : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ φ w := hφ.contMDiffAt (hW.mem_nhds hwW)
  obtain ⟨hψc, hψd⟩ := hasFDerivAt_extChartAt_comp (n := n) hφat
  set e : M → 𝔼 n := ⇑(extChartAt 𝓘(ℝ, 𝔼 n) (φ w)) with he
  set D : (𝔼 n) →L[ℝ] (𝔼 n) := (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) φ w : (𝔼 n) →L[ℝ] (𝔼 n)) with hD
  have hDinj : Injective D := hinj w hwW
  have hDsurj : Surjective D := (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hDinj
  let Deq : (𝔼 n) ≃L[ℝ] (𝔼 n) := ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.2 hDinj) (LinearMap.range_eq_top.2 hDsurj)
  have hDeq : ((Deq : (𝔼 n) ≃L[ℝ] (𝔼 n)) : (𝔼 n) →L[ℝ] (𝔼 n)) = D :=
    ContinuousLinearEquiv.coe_ofBijective D (LinearMap.ker_eq_bot.2 hDinj)
      (LinearMap.range_eq_top.2 hDsurj)
  have hstrict : HasStrictFDerivAt (e ∘ φ) ((Deq : (𝔼 n) ≃L[ℝ] (𝔼 n)) : (𝔼 n) →L[ℝ] (𝔼 n)) w :=
    hψc.hasStrictFDerivAt (by rw [hDeq]; exact hψd) (by simp)
  have hmap : Filter.map (e ∘ φ) (𝓝 w) = 𝓝 ((e ∘ φ) w) := hstrict.map_nhds_eq_of_equiv
  have hsrc : (extChartAt 𝓘(ℝ, 𝔼 n) (φ w)).source ∈ 𝓝 (φ w) := extChartAt_source_mem_nhds _
  set W' : Set (𝔼 n) := W ∩ φ ⁻¹' (extChartAt 𝓘(ℝ, 𝔼 n) (φ w)).source with hW'
  have hW'mem : W' ∈ 𝓝 w :=
    inter_mem (hW.mem_nhds hwW) (hφat.continuousAt.preimage_mem_nhds hsrc)
  have hA : (e ∘ φ) '' W' ∈ 𝓝 (e (φ w)) := by
    have : (e ∘ φ) '' W' ∈ Filter.map (e ∘ φ) (𝓝 w) := image_mem_map hW'mem
    rwa [hmap] at this
  have hB : e ⁻¹' ((e ∘ φ) '' W') ∈ 𝓝 (φ w) :=
    (continuousAt_extChartAt (I := 𝓘(ℝ, 𝔼 n)) (φ w)).preimage_mem_nhds hA
  have hC : φ '' W ∈ 𝓝 (φ w) := by
    refine Filter.mem_of_superset (inter_mem hB hsrc) ?_
    rintro x ⟨⟨w', hw'W', hw'x⟩, hxsrc⟩
    have hw' : φ w' ∈ (extChartAt 𝓘(ℝ, 𝔼 n) (φ w)).source := hw'W'.2
    have : x = φ w' :=
      (extChartAt 𝓘(ℝ, 𝔼 n) (φ w)).injOn hxsrc hw' hw'x.symm
    exact ⟨w', hw'W'.1, this.symm⟩
  rw [himg] at hC
  exact Filter.mem_of_superset hC inter_subset_left

/-- Empty interior ⇒ `dim C < n` (supporting; p. 78 step 1). -/
theorem setDim_lt_of_interior_eq_empty [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] {C : Set M}
    (hC : C.Nonempty) (hint : interior C = ∅) : setDim (n := n) C < n := by
  refine lt_of_le_of_ne (setDim_le C) fun hn ↦ ?_
  obtain ⟨Q, hQC, hQ, hQsub⟩ := exists_of_setDim (n := n) hC
  rw [hn] at hQsub
  have hopen : IsOpen Q := isOpen_of_isEmbeddedSubmanifold_dim hQsub
  have : Q ⊆ interior C := interior_maximal hQC hopen
  rw [hint] at this
  obtain ⟨q, hq⟩ := hQ
  exact (this hq).elim

/-- A `k`-submanifold `Q ⊆ N` of a `k`-submanifold `N` is relatively open: near each point `p` of `Q`
the set `N` is contained in `Q`. -/
theorem exists_isOpen_inter_subset_of_isEmbeddedSubmanifold {k : ℕ} {Q N : Set M}
    (hQ : IsEmbeddedSubmanifold (n := n) k Q) (hN : IsEmbeddedSubmanifold (n := n) k N)
    (hQN : Q ⊆ N) {p : M} (hp : p ∈ Q) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ N ∩ U ⊆ Q := by
  obtain ⟨U₁, W₁, φ₁, h₁, hpU₁⟩ := hQ p hp
  obtain ⟨U₂, W₂, φ₂, h₂, hpU₂⟩ := hN p (hQN hp)
  obtain ⟨-, hW₁, hφ₁, hinj₁, himg₁, -⟩ := id h₁
  obtain ⟨-, hW₂, hφ₂, hinj₂, himg₂, -⟩ := id h₂
  obtain ⟨w₁, hw₁W, hw₁p⟩ : p ∈ φ₁ '' W₁ := himg₁ ▸ ⟨hp, hpU₁⟩
  obtain ⟨w₂, hw₂W, hw₂p⟩ : p ∈ φ₂ '' W₂ := himg₂ ▸ ⟨hQN hp, hpU₂⟩
  have hp12 : φ₁ w₁ = φ₂ w₂ := hw₁p.trans hw₂p.symm
  obtain ⟨χ, hχc, hχw, heq⟩ := exists_factor_of_isLocalParam h₁ h₂ hQN hw₁W hw₂W hp12
  have hφ₂at : ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ φ₂ w₂ := hφ₂.contMDiffAt (hW₂.mem_nhds hw₂W)
  -- `dχ(w₁)` is injective, hence invertible
  set A : (𝔼 k) →L[ℝ] (𝔼 k) := fderiv ℝ χ w₁ with hA
  have hAinj : Injective A := by
    intro ξ η hξη
    have h1 := mfderiv_factor hφ₂at hχc hχw heq ξ
    have h2 := mfderiv_factor hφ₂at hχc hχw heq η
    have h3 : mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ₁ w₁ ξ = mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ₁ w₁ η := by
      rw [h1, h2]
      exact congrArg (mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ₂ w₂) hξη
    exact hinj₁ w₁ hw₁W h3
  have hAsurj : Surjective A := (LinearMap.injective_iff_surjective (f := A.toLinearMap)).1 hAinj
  let Aeq : (𝔼 k) ≃L[ℝ] (𝔼 k) := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.2 hAinj) (LinearMap.range_eq_top.2 hAsurj)
  have hAeq : ((Aeq : (𝔼 k) ≃L[ℝ] (𝔼 k)) : (𝔼 k) →L[ℝ] (𝔼 k)) = A :=
    ContinuousLinearEquiv.coe_ofBijective A (LinearMap.ker_eq_bot.2 hAinj)
      (LinearMap.range_eq_top.2 hAsurj)
  have hstrict : HasStrictFDerivAt χ ((Aeq : (𝔼 k) ≃L[ℝ] (𝔼 k)) : (𝔼 k) →L[ℝ] (𝔼 k)) w₁ := by
    rw [hAeq]; exact hχc.hasStrictFDerivAt_fderiv (by simp)
  have hmap : Filter.map χ (𝓝 w₁) = 𝓝 (χ w₁) := hstrict.map_nhds_eq_of_equiv
  -- `χ` maps a neighbourhood of `w₁` onto a neighbourhood of `w₂`, on which `φ₁ = φ₂ ∘ χ`
  have hS : {w | w ∈ W₁ ∧ φ₁ w = φ₂ (χ w)} ∈ 𝓝 w₁ :=
    inter_mem (hW₁.mem_nhds hw₁W) heq
  have hT : χ '' {w | w ∈ W₁ ∧ φ₁ w = φ₂ (χ w)} ∈ 𝓝 w₂ := by
    have : χ '' {w | w ∈ W₁ ∧ φ₁ w = φ₂ (χ w)} ∈ Filter.map χ (𝓝 w₁) := image_mem_map hS
    rwa [hmap, hχw] at this
  obtain ⟨V, hVsub, hVopen, hw₂V⟩ := _root_.mem_nhds_iff.1 (inter_mem hT (hW₂.mem_nhds hw₂W))
  obtain ⟨O, hOopen, hO⟩ := exists_isOpen_of_isLocalParam h₂ hVopen
  refine ⟨O ∩ U₂, hOopen.inter h₂.1, ⟨(hO w₂ hw₂W).2 hw₂V |> fun h ↦ ?_, hpU₂⟩, ?_⟩
  · rw [← hw₂p]; exact h
  · rintro x ⟨hxN, hxO, hxU₂⟩
    have hx : x ∈ φ₂ '' W₂ := himg₂ ▸ ⟨hxN, hxU₂⟩
    obtain ⟨w', hw'W, rfl⟩ := hx
    have hw'V : w' ∈ V := (hO w' hw'W).1 hxO
    obtain ⟨⟨s, ⟨hsW, hsφ⟩, rfl⟩, -⟩ := hVsub hw'V
    have : φ₁ s ∈ Q ∩ U₁ := himg₁ ▸ mem_image_of_mem φ₁ hsW
    rw [← hsφ]
    exact this.1

end RicciGeometry
