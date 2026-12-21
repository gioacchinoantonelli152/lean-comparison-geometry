module

public import RicciGeometry.Covering.UniversalCoverRiemannianAux
public import RicciGeometry.Covering.RiemannianCover

/-!
# Universal cover: the pulled-back Riemannian metric

Let `M` be a connected `C^∞` manifold modelled on `𝔼 n` whose tangent bundle carries a Riemannian
metric.  On `UCover n M x₀` the tangent space `T_z` is definitionally `𝔼 n = T_{pr z}`, and we
define the inner product at `z` to be that of `M` at `pr z`:

* `UCover.riemannianMetric` and the global instance
  `RiemannianBundle (fun z : UCover n M x₀ ↦ TangentSpace 𝓘(ℝ, 𝔼 n) z)`;
* `UCover.inner_eq` (`⟪v, w⟫_z = ⟪v, w⟫_{pr z}`, by `rfl`) and `UCover.inner_mfderiv_pr`: the
  differential of `pr` is isometric (the third field of `IsRiemannianCover`);
* `IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun z : UCover n M x₀ ↦ TangentSpace 𝓘(ℝ, 𝔼 n) z)`
  whenever the metric of `M` is `C^∞`: the tangent-bundle trivializations of `UCover` are those of
  `M` (`UCover.inCoordinates_bilin_eq`), as for open subsets.

The `RiemannianBundle` instance is genuine data (the metric of `M` read at `pr z`); there is no
fallback branch.
-/

@[expose] public section

noncomputable section

open Set Function Topology Filter Bundle Manifold ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace UCover

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M] [ChartedSpace (𝔼 n) M]
  {x₀ : M} [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [hM : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

variable (n M x₀) in
/-- The Riemannian metric of `M` pulled back to `UCover n M x₀`: at `z` it is the inner product of `M`
at `pr z` (on `TangentSpace 𝓘(ℝ, 𝔼 n) z = 𝔼 n = TangentSpace 𝓘(ℝ, 𝔼 n) (pr z)`). -/
def riemannianMetric : RiemannianMetric (fun z : UCover n M x₀ ↦ TangentSpace 𝓘(ℝ, 𝔼 n) z) where
  inner z := hM.g.inner (pr n M x₀ z)
  symm z := hM.g.symm (pr n M x₀ z)
  pos z := hM.g.pos (pr n M x₀ z)
  continuousAt z := hM.g.continuousAt (pr n M x₀ z)
  isVonNBounded z := hM.g.isVonNBounded (pr n M x₀ z)

/-- The tangent bundle of `UCover n M x₀` carries the pulled-back metric. -/
instance instRiemannianBundle :
    RiemannianBundle (fun z : UCover n M x₀ ↦ TangentSpace 𝓘(ℝ, 𝔼 n) z) :=
  ⟨riemannianMetric n M x₀⟩

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] in
/-- **Characterizing lemma.** The inner product on `T_z` is the inner product on `T_{pr z} M`. -/
theorem inner_eq (z : UCover n M x₀) (v w : TangentSpace 𝓘(ℝ, 𝔼 n) z) :
    inner ℝ v w =
      inner ℝ (v : TangentSpace 𝓘(ℝ, 𝔼 n) (pr n M x₀ z)) (w : TangentSpace 𝓘(ℝ, 𝔼 n) (pr n M x₀ z)) :=
  rfl

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] in
/-- The norm on `T_z` is the norm on `T_{pr z} M`. -/
theorem norm_eq (z : UCover n M x₀) (v : TangentSpace 𝓘(ℝ, 𝔼 n) z) :
    ‖v‖ = ‖(v : TangentSpace 𝓘(ℝ, 𝔼 n) (pr n M x₀ z))‖ := by
  rw [norm_eq_sqrt_real_inner]

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] in
/-- The differential of `pr` is isometric: `⟪d pr v, d pr w⟫ = ⟪v, w⟫` (the third field of
`IsRiemannianCover`). -/
theorem inner_mfderiv_pr (z : UCover n M x₀) (v w : TangentSpace 𝓘(ℝ, 𝔼 n) z) :
    @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (pr n M x₀ z)) _
        (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (pr n M x₀) z v)
        (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (pr n M x₀) z w) =
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _ v w := by
  rw [mfderiv_pr_apply, mfderiv_pr_apply]
  rfl

/-- If the metric of `M` is `C^∞`, so is the pulled-back metric on `UCover n M x₀`. -/
instance instIsContMDiffRiemannianBundle
    [hs : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] :
    IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n)
      (fun z : UCover n M x₀ ↦ TangentSpace 𝓘(ℝ, 𝔼 n) z) := by
  obtain ⟨g, hg, hinner⟩ := hs.exists_contMDiff
  refine ⟨fun z ↦ g (pr n M x₀ z), fun x₁ ↦ ?_, fun z v w ↦ hinner (pr n M x₀ z) v w⟩
  have hM0 := hg (pr n M x₀ x₁)
  have hpr : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ (pr n M x₀) x₁ :=
    (isLocalDiffeomorph_pr n M x₀).contMDiff.contMDiffAt
  rw [contMDiffAt_hom_bundle] at hM0 ⊢
  refine ⟨contMDiffAt_id, ?_⟩
  have h2 := hM0.2.comp x₁ hpr
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (𝔼 n) x₁).open_source.mem_nhds (mem_chart_source (𝔼 n) x₁)] with x hx
  exact inCoordinates_bilin_eq hx (g (pr n M x₀ x))

end UCover

end RicciGeometry
