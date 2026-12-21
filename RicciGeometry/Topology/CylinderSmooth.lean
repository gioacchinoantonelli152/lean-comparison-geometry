module

public import RicciGeometry.Topology.Cylinder
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Smoothness on the cylinder `ℝ × M` (CM-1b)

For the cylinder `Cyl M` of `RicciGeometry/Topology/Cylinder.lean`, charted over `𝔼 (1 + n)`:

* `cyl_contMDiffWithinAt_iff`, `cyl_contMDiffAt_iff`, `cyl_contMDiffOn_iff`, `cyl_contMDiff_iff` --
  a map `f : ℝ × M → F` into a normed space is `C^∞` on `Cyl M` exactly when it is `C^∞` for the
  product structure of `ℝ × M` (model `𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)`);
* `contMDiff_cyl_fst`, `cyl_contMDiffOn_chart_snd` -- the time coordinate and `chartAt q ∘ snd`;
* `cylLinear_symm_norm_sq`, `le_norm_cylLinear_symm_fst`, `le_norm_cylLinear_symm_snd`,
  `cylLinear_symm_sub` -- norm facts for `cylLinear n`;
* `cyl_mfderiv_surjective_of_eventuallyEq_affine` -- a map that near `(t₀, q)` is an affine
  isomorphism of the chart at `(t₀, q)` has surjective `mfderiv` there.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

section Norms

/-- `‖cylLinear⁻¹ (a, b)‖ ^ 2 = a ^ 2 + ‖b‖ ^ 2`. -/
theorem cylLinear_symm_norm_sq (n : ℕ) (a : ℝ) (b : 𝔼 n) :
    ‖(cylLinear n).symm (a, b)‖ ^ 2 = a ^ 2 + ‖b‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
  simp [cylLinear, EuclideanSpace.norm_sq_eq]

/-- `|a| ≤ ‖cylLinear⁻¹ (a, b)‖`. -/
theorem le_norm_cylLinear_symm_fst (n : ℕ) (a : ℝ) (b : 𝔼 n) :
    |a| ≤ ‖(cylLinear n).symm (a, b)‖ := by
  have h := cylLinear_symm_norm_sq n a b
  refine (sq_le_sq₀ (abs_nonneg a) (norm_nonneg _)).1 ?_
  rw [sq_abs, h]
  nlinarith [sq_nonneg ‖b‖]

/-- `‖b‖ ≤ ‖cylLinear⁻¹ (a, b)‖`. -/
theorem le_norm_cylLinear_symm_snd (n : ℕ) (a : ℝ) (b : 𝔼 n) :
    ‖b‖ ≤ ‖(cylLinear n).symm (a, b)‖ := by
  have h := cylLinear_symm_norm_sq n a b
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [h]
  nlinarith [sq_nonneg a]

/-- `cylLinear⁻¹ (a, b) - cylLinear⁻¹ (a', b') = cylLinear⁻¹ (a - a', b - b')`. -/
theorem cylLinear_symm_sub (n : ℕ) (a a' : ℝ) (b b' : 𝔼 n) :
    (cylLinear n).symm (a, b) - (cylLinear n).symm (a', b') =
      (cylLinear n).symm (a - a', b - b') := by
  rw [← map_sub]
  rfl

end Norms

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (𝔼 n) M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]

/-- A map `f : ℝ × M → F` into a normed space is `C^∞` within `s` at `p` for the cylinder structure
(model `𝔼 (1 + n)`) iff it is so for the product structure. -/
theorem cyl_contMDiffWithinAt_iff (f : ℝ × M → F) (s : Set (ℝ × M)) (p : Cyl M) :
    ContMDiffWithinAt 𝓘(ℝ, 𝔼 (1 + n)) 𝓘(ℝ, F) ∞ (fun x : Cyl M ↦ f x) s p ↔
      ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ, F) ∞ f s p := by
  refine (contMDiffWithinAt_iff_of_mem_source (x := p) (y := f p)
      (mem_chart_source _ _) (by simp)).trans (Iff.trans ?_
      (contMDiffWithinAt_iff_of_mem_source (x := (@id (ℝ × M) p)) (y := f p)
        (mem_chart_source _ _) (by simp)).symm)
  refine and_congr Iff.rfl ?_
  have hs : ⇑(extChartAt 𝓘(ℝ, 𝔼 (1 + n)) p).symm =
      (Prod.map id (⇑(extChartAt 𝓘(ℝ, 𝔼 n) p.2).symm)) ∘ (cylLinear n) := rfl
  have hs' : ⇑(extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) (@id (ℝ × M) p)).symm =
      Prod.map id (⇑(extChartAt 𝓘(ℝ, 𝔼 n) p.2).symm) := by
    rw [extChartAt_prod]
    funext x
    simp
    rfl
  have hp : (extChartAt 𝓘(ℝ, 𝔼 (1 + n)) p) p =
      (cylLinear n).symm ((@id (ℝ × M) p).1, extChartAt 𝓘(ℝ, 𝔼 n) p.2 p.2) := rfl
  have hp' : (extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) (@id (ℝ × M) p)) (@id (ℝ × M) p) =
      ((@id (ℝ × M) p).1, extChartAt 𝓘(ℝ, 𝔼 n) p.2 p.2) := by
    rw [extChartAt_prod]
    simp
    rfl
  rw [hs, hs', hp, hp']
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, ModelWithCorners.range_eq_univ,
    inter_univ, Function.id_comp]
  exact (cylLinear n).contDiffWithinAt_comp_iff (𝕜 := ℝ) (n := ∞)
    (f := f ∘ Prod.map id (⇑(extChartAt 𝓘(ℝ, 𝔼 n) p.2).symm))
    (s := Prod.map id (⇑(extChartAt 𝓘(ℝ, 𝔼 n) p.2).symm) ⁻¹' s)
    (x := ((@id (ℝ × M) p).1, extChartAt 𝓘(ℝ, 𝔼 n) p.2 p.2))

/-- `C^∞` at a point: cylinder structure versus product structure. -/
theorem cyl_contMDiffAt_iff (f : ℝ × M → F) (p : Cyl M) :
    ContMDiffAt 𝓘(ℝ, 𝔼 (1 + n)) 𝓘(ℝ, F) ∞ (fun x : Cyl M ↦ f x) p ↔
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ, F) ∞ f p := by
  simp only [← contMDiffWithinAt_univ]
  exact cyl_contMDiffWithinAt_iff f univ p

/-- `C^∞` on a set: cylinder structure versus product structure. -/
theorem cyl_contMDiffOn_iff (f : ℝ × M → F) (s : Set (ℝ × M)) :
    ContMDiffOn 𝓘(ℝ, 𝔼 (1 + n)) 𝓘(ℝ, F) ∞ (fun x : Cyl M ↦ f x) s ↔
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ, F) ∞ f s :=
  forall₂_congr fun p _ ↦ cyl_contMDiffWithinAt_iff f s p

/-- `C^∞` everywhere: cylinder structure versus product structure. -/
theorem cyl_contMDiff_iff (f : ℝ × M → F) :
    ContMDiff 𝓘(ℝ, 𝔼 (1 + n)) 𝓘(ℝ, F) ∞ (fun x : Cyl M ↦ f x) ↔
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ, F) ∞ f :=
  forall_congr' fun p ↦ cyl_contMDiffAt_iff f p

/-- The time coordinate is smooth on the cylinder. -/
theorem contMDiff_cyl_fst :
    ContMDiff 𝓘(ℝ, 𝔼 (1 + n)) 𝓘(ℝ, ℝ) ∞ (fun p : Cyl M ↦ p.1) :=
  (cyl_contMDiff_iff (n := n) (M := M) (Prod.fst : ℝ × M → ℝ)).2 contMDiff_fst

/-- `chartAt q ∘ snd` is smooth on the cylinder over the chart source. -/
theorem cyl_contMDiffOn_chart_snd (q : M) :
    ContMDiffOn 𝓘(ℝ, 𝔼 (1 + n)) 𝓘(ℝ, 𝔼 n) ∞ (fun p : Cyl M ↦ chartAt (𝔼 n) q p.2)
      {p : Cyl M | p.2 ∈ (chartAt (𝔼 n) q).source} := by
  refine (cyl_contMDiffOn_iff (n := n) (M := M)
    (fun p : ℝ × M ↦ chartAt (𝔼 n) q p.2) {p : ℝ × M | p.2 ∈ (chartAt (𝔼 n) q).source}).2 ?_
  exact (contMDiffOn_chart (I := 𝓘(ℝ, 𝔼 n)) (x := q)).comp
    (contMDiff_snd.contMDiffOn) (fun p hp ↦ hp)

/-- If near `(t₀, q)` the map `u` equals `(t, m) ↦ L⁻¹ (t, c • (chartAt q m - y₀))` with `c ≠ 0`,
then `mfderiv u (t₀, q)` is surjective. -/
theorem cyl_mfderiv_surjective_of_eventuallyEq_affine {u : Cyl M → (𝔼 (1 + n))} (t₀ : ℝ) (q : M)
    (y₀ : 𝔼 n) {c : ℝ} (hc : c ≠ 0)
    (hu : u =ᶠ[𝓝 ((t₀, q) : Cyl M)]
      fun p : Cyl M ↦ (cylLinear n).symm (p.1, c • (chartAt (𝔼 n) q p.2 - y₀))) :
    Function.Surjective
      (mfderiv 𝓘(ℝ, 𝔼 (1 + n)) 𝓘(ℝ, 𝔼 (1 + n)) u ((t₀, q) : Cyl M)) := by
  have key : ∀ (a : ℝ) (b : 𝔼 n), (cylLinear n).symm (a, c • (b - y₀)) =
      (cylLinear n).symm (a, c • b) - (cylLinear n).symm (0, c • y₀) := by
    intro a b
    rw [cylLinear_symm_sub, sub_zero, smul_sub]
  set L := cylLinear n with hL
  set p₀ : Cyl M := (t₀, q) with hp₀
  -- the linear part
  let T : (𝔼 (1 + n)) →L[ℝ] 𝔼 (1 + n) :=
    (L.symm : ℝ × (𝔼 n) →L[ℝ] 𝔼 (1 + n)).comp
      (((ContinuousLinearMap.fst ℝ ℝ (𝔼 n)).comp (L : (𝔼 (1 + n)) →L[ℝ] ℝ × (𝔼 n))).prod
        (c • (ContinuousLinearMap.snd ℝ ℝ (𝔼 n)).comp (L : (𝔼 (1 + n)) →L[ℝ] ℝ × (𝔼 n))))
  have hT : ∀ w, T w = L.symm ((L w).1, c • (L w).2) := fun w ↦ rfl
  have hTsurj : Function.Surjective T := by
    intro y
    refine ⟨L.symm ((L y).1, c⁻¹ • (L y).2), ?_⟩
    rw [hT]
    simp [smul_smul, mul_inv_cancel₀ hc]
  let A : (𝔼 (1 + n)) → 𝔼 (1 + n) := fun w ↦ T w - L.symm (0, c • y₀)
  have hA : HasFDerivAt A T (extChartAt 𝓘(ℝ, 𝔼 (1 + n)) p₀ p₀) :=
    T.hasFDerivAt.sub_const _
  have hv : (fun p : Cyl M ↦ L.symm (p.1, c • (chartAt (𝔼 n) q p.2 - y₀))) =
      A ∘ extChartAt 𝓘(ℝ, 𝔼 (1 + n)) p₀ := by
    funext p
    have h1 : extChartAt 𝓘(ℝ, 𝔼 (1 + n)) p₀ p = L.symm (p.1, chartAt (𝔼 n) q p.2) := rfl
    simp only [Function.comp, h1, A, hT, ContinuousLinearEquiv.apply_symm_apply]
    exact key _ _
  have hmd : MDifferentiableAt 𝓘(ℝ, 𝔼 (1 + n)) 𝓘(ℝ, 𝔼 (1 + n)) A
      (extChartAt 𝓘(ℝ, 𝔼 (1 + n)) p₀ p₀) := mdifferentiableAt_iff_differentiableAt.2 hA.differentiableAt
  have hext : MDifferentiableAt 𝓘(ℝ, 𝔼 (1 + n)) 𝓘(ℝ, 𝔼 (1 + n))
      (extChartAt 𝓘(ℝ, 𝔼 (1 + n)) p₀) p₀ :=
    mdifferentiableAt_extChartAt (mem_chart_source _ _)
  obtain ⟨e, he⟩ := isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, 𝔼 (1 + n)))
    (x := p₀) (y := p₀) (mem_extChartAt_source p₀)
  have hcomp := hA.hasMFDerivAt.comp p₀ hext.hasMFDerivAt
  have hu' : u =ᶠ[𝓝 p₀] A ∘ extChartAt 𝓘(ℝ, 𝔼 (1 + n)) p₀ := hu.trans (EventuallyEq.of_eq hv)
  have hfin := hcomp.congr_of_eventuallyEq hu'
  rw [hfin.mfderiv, ← he]
  exact hTsurj.comp e.surjective

end RicciGeometry
