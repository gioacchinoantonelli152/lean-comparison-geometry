module

public import RicciGeometry.Covering.RiemannianCover
public import RicciGeometry.Covering.LengthLemma
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Deck isometries of a simply connected Riemannian cover

If `pr : M' → M` is a Riemannian covering with `M'` simply connected, then any two points of a fibre
are exchanged by a deck transformation which is an isometry of `M'`.  The lifting criterion gives a
continuous deck map `T` with `T e₁ = e₂`; locally `T = (local inverse of pr) ∘ pr`, so `T` is smooth
with isometric differential; the length lemma for `T` and its inverse gives an isometry.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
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

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M']
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M'] in
/-- Existence of a deck map with prescribed value, smooth with isometric differential. -/
theorem IsRiemannianCover.exists_deck_aux [SimplyConnectedSpace M'] {pr : M' → M}
    (hpr : IsRiemannianCover (n := n) pr) {e₁ e₂ : M'} (h : pr e₁ = pr e₂) :
    ∃ T : M' → M', Continuous T ∧ (∀ x, pr (T x) = pr x) ∧ T e₁ = e₂ ∧ CMDiff ∞ T ∧
      ∀ (x : M') (v w : TangentSpace 𝓘(ℝ, 𝔼 n) x),
        @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (T x)) _ (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) T x v)
          (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) T x w) = @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v w := by
  have : LocallyPathConnectedSpace M' := locallyPathConnectedSpace_of_euclidean (n := n) M'
  have hc : Continuous pr := hpr.isCoveringMap.continuous
  obtain ⟨F, ⟨hF0, hFp⟩, -⟩ := IsCoveringMap.existsUnique_continuousMap_lifts hpr.isCoveringMap
    (⟨pr, hc⟩ : C(M', M)) e₁ e₂ h.symm
  have hFx : ∀ x, pr (F x) = pr x := fun x ↦ congrFun hFp x
  have hsm : ∀ x, CMDiffAt ∞ F x := by
    intro x
    have hl := hpr.isLocalDiffeomorph (F x)
    have h1 : CMDiffAt ∞ hl.localInverse (pr x) := by
      have := hl.contMDiffAt_localInverse
      rwa [hFx x] at this
    have h2 : CMDiffAt ∞ (hl.localInverse ∘ pr) x := h1.comp x
      (hpr.isLocalDiffeomorph.contMDiff x)
    refine h2.congr_of_eventuallyEq ?_
    have hmem : ∀ᶠ y in 𝓝 x, F y ∈ hl.localInverse.target :=
      F.continuous.continuousAt.eventually (hl.localInverse.open_target.mem_nhds
        hl.localInverse_mem_target)
    filter_upwards [hmem] with y hy
    simp only [Function.comp]
    rw [← hFx y, hl.localInverse_left_inv hy]
  have hsmooth : CMDiff ∞ F := fun x ↦ (hsm x)
  refine ⟨F, F.continuous, hFx, hF0, hsmooth, fun x v w ↦ ?_⟩
  have key : ∀ f : M' → M, f = pr → ∀ (x : M') (v w : TangentSpace 𝓘(ℝ, 𝔼 n) x),
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (f x)) _ (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f x v)
        (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f x w) = @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v w := by
    intro f hf
    subst hf
    exact hpr.inner_mfderiv
  have hprF : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) pr (F x) :=
    (hpr.isLocalDiffeomorph.contMDiff (F x)).mdifferentiableAt (by simp)
  have hFd : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) F x := (hsm x).mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (pr ∘ F) x =
      (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) pr (F x)).comp (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) F x) :=
    mfderiv_comp x hprF hFd
  have h1 := key (pr ∘ F) (funext hFx) x v w
  rw [hcomp] at h1
  simp only [ContinuousLinearMap.comp_apply] at h1
  exact (hpr.inner_mfderiv (F x) _ _).symm.trans h1

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M']
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
/-- **Deck isometries.**  If `pr : M' → M` is a Riemannian covering with `M'` simply connected, any
two points of a fibre are exchanged by a deck transformation which is an isometry of `M'`. -/
theorem IsRiemannianCover.exists_deck_isometryEquiv [SimplyConnectedSpace M'] {pr : M' → M}
    (hpr : IsRiemannianCover (n := n) pr) {e₁ e₂ : M'} (h : pr e₁ = pr e₂) :
    ∃ T : M' ≃ᵢ M', (∀ x, pr (T x) = pr x) ∧ T e₁ = e₂ := by
  obtain ⟨T, hTc, hTp, hT1, hTs, hTi⟩ := hpr.exists_deck_aux h
  obtain ⟨S, hSc, hSp, hS1, hSs, hSi⟩ := hpr.exists_deck_aux h.symm
  have hconn : PreconnectedSpace M' := inferInstance
  have hc : Continuous pr := hpr.isCoveringMap.continuous
  have hST : ∀ x, S (T x) = x := by
    have := IsCoveringMap.eq_of_comp_eq hpr.isCoveringMap (g₁ := S ∘ T) (g₂ := id) (hSc.comp hTc)
      continuous_id (funext fun x ↦ by simp [hSp, hTp]) e₁ (by simp [hT1, hS1])
    exact fun x ↦ congrFun this x
  have hTS : ∀ x, T (S x) = x := by
    have := IsCoveringMap.eq_of_comp_eq hpr.isCoveringMap (g₁ := T ∘ S) (g₂ := id) (hTc.comp hSc)
      continuous_id (funext fun x ↦ by simp [hSp, hTp]) e₂ (by simp [hT1, hS1])
    exact fun x ↦ congrFun this x
  have hlT := fun a b ↦ edist_le_of_inner_mfderiv (hTs.of_le (by exact_mod_cast le_top)) hTi a b
  have hlS := fun a b ↦ edist_le_of_inner_mfderiv (hSs.of_le (by exact_mod_cast le_top)) hSi a b
  refine ⟨⟨⟨T, S, hST, hTS⟩, fun a b ↦ le_antisymm (hlT a b) ?_⟩, hTp, hT1⟩
  have := hlS (T a) (T b)
  simpa [hST] using this

end RicciGeometry
