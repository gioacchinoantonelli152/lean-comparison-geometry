module

public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The Lie bracket acts on functions as the commutator of derivations

For a boundaryless manifold `M` modelled on a normed space `E`, a function `f : M → ℝ` that is
`C²` at `x` and vector fields `X Y` differentiable at `x`,
`X (Y f) - Y (X f) = [X, Y] f` at `x`.

Proof: in the chart `φ = extChartAt 𝓘(ℝ, E) x`, the functions `y ↦ d f_y (V y)` agree near `x`
with `(z ↦ D f' z (V' z)) ∘ φ`, where `f' = f ∘ φ⁻¹` and `V'` is the chart pullback used in the
definition of `mlieBracket`; conclude with the vector-space identity
`VectorField.fderiv_apply_lieBracket`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter VectorField
open scoped Manifold ContDiff Topology

namespace IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 2 M]

omit [CompleteSpace E] [IsManifold 𝓘(ℝ, E) 2 M] in
/-- `mvfderiv` of a real function respects eventual equality. -/
lemma mvfderiv_congr_of_eventuallyEq {g g' : M → ℝ} {y : M} (h : g =ᶠ[𝓝 y] g')
    (v : TangentSpace 𝓘(ℝ, E) y) :
    mvfderiv 𝓘(ℝ, E) g y v = mvfderiv 𝓘(ℝ, E) g' y v := by
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g y v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g' y v
  rw [h.mfderiv_eq, ContinuousLinearMap.comp_apply]
  rfl

omit [CompleteSpace E] in
set_option backward.isDefEq.respectTransparency false in
/-- Derivative of `G ∘ φ` for `G` differentiable on the model space. -/
lemma mvfderiv_comp_extChartAt {G : E → ℝ} {x y : M} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).source)
    (hG : DifferentiableAt ℝ G (extChartAt 𝓘(ℝ, E) x y)) (v : TangentSpace 𝓘(ℝ, E) y) :
    mvfderiv 𝓘(ℝ, E) (G ∘ extChartAt 𝓘(ℝ, E) x) y v =
      fderiv ℝ G (extChartAt 𝓘(ℝ, E) x y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) y v) := by
  have hφy : MDiffAt (extChartAt 𝓘(ℝ, E) x) y :=
    mdifferentiableAt_extChartAt (by simpa using hy)
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (G ∘ extChartAt 𝓘(ℝ, E) x) y v = _
  have h1 := mfderiv_comp_apply (g := G) y hG.mdifferentiableAt hφy v
  rw [hG.hasFDerivAt.hasMFDerivAt.mfderiv] at h1
  exact h1

omit [CompleteSpace E] in
set_option backward.isDefEq.respectTransparency false in
/-- In the chart at `x`, the derivative of `f` along `V` near `x` is the derivative of
`f ∘ φ⁻¹` along the chart pullback of `V`. -/
lemma eventuallyEq_mvfderiv_chart {f : M → ℝ} {x : M} (hf : CMDiffAt 2 f x)
    (V : Π y : M, TangentSpace 𝓘(ℝ, E) y) :
    (fun y ↦ mvfderiv 𝓘(ℝ, E) f y (V y)) =ᶠ[𝓝 x]
      (fun z ↦ fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) z
        (mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm V
          (range 𝓘(ℝ, E)) z)) ∘ extChartAt 𝓘(ℝ, E) x := by
  have hfe := (contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by simp)).mp hf
  have hV := eventuallyEq_mpullback_mpullbackWithin_extChartAt (s := univ) (x := x) V
  rw [nhdsWithin_univ] at hV
  have hsrc : (extChartAt 𝓘(ℝ, E) x).source ∈ 𝓝 x := extChartAt_source_mem_nhds x
  filter_upwards [hfe, hV, hsrc] with y hfy hVy hy
  have htgt : extChartAt 𝓘(ℝ, E) x y ∈ (extChartAt 𝓘(ℝ, E) x).target :=
    (extChartAt 𝓘(ℝ, E) x).map_source hy
  have hsymm : MDiffAt (extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x y) := by
    have h1 := (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := 1) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds htgt)
    exact h1.mdifferentiableAt one_ne_zero
  have hfy' : MDiffAt f ((extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x y)) := by
    rw [(extChartAt 𝓘(ℝ, E) x).left_inv hy]; exact hfy.mdifferentiableAt two_ne_zero
  have hf' : DifferentiableAt ℝ (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x y) :=
    mdifferentiableAt_iff_differentiableAt.mp (hfy'.comp _ hsymm)
  have hloc : f =ᶠ[𝓝 y] (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) ∘ extChartAt 𝓘(ℝ, E) x := by
    filter_upwards [(isOpen_extChartAt_source x).mem_nhds hy] with z hz
    show f z = f ((extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x z))
    rw [(extChartAt 𝓘(ℝ, E) x).left_inv hz]
  have hinv := isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, E)) (x := x) hy
  simp only [Function.comp_apply]
  rw [hVy, mpullback_apply, mvfderiv_congr_of_eventuallyEq hloc,
    mvfderiv_comp_extChartAt hy hf', hinv.self_apply_inverse]

set_option backward.isDefEq.respectTransparency false in
/-- **Lie bracket on functions.** For `f : M → ℝ` that is `C²` at `x` and vector fields `X Y`
differentiable at `x`: `X (Y f) - Y (X f) = [X, Y] f` at `x`. -/
theorem mvfderiv_mvfderiv_sub_eq_mlieBracket {f : M → ℝ}
    {X Y : Π y : M, TangentSpace 𝓘(ℝ, E) y} {x : M}
    (hf : CMDiffAt 2 f x) (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    mvfderiv 𝓘(ℝ, E) (fun y ↦ mvfderiv 𝓘(ℝ, E) f y (Y y)) x (X x)
      - mvfderiv 𝓘(ℝ, E) (fun y ↦ mvfderiv 𝓘(ℝ, E) f y (X y)) x (Y x)
      = mvfderiv 𝓘(ℝ, E) f x (mlieBracket 𝓘(ℝ, E) X Y x) := by
  have hrange : range 𝓘(ℝ, E) = univ := ModelWithCorners.range_eq_univ _
  have hx : x ∈ (extChartAt 𝓘(ℝ, E) x).source := mem_extChartAt_source x
  have htgt : extChartAt 𝓘(ℝ, E) x x ∈ (extChartAt 𝓘(ℝ, E) x).target := mem_extChartAt_target x
  have hinv := isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, E)) (x := x) hx
  have hrn : range 𝓘(ℝ, E) ∈ 𝓝 (extChartAt 𝓘(ℝ, E) x x) := by rw [hrange]; exact univ_mem
  -- smoothness of `f' = f ∘ φ⁻¹`
  have hf'2 : ContDiffAt ℝ 2 (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) := by
    have h1 := (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := 2) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds htgt)
    have h2 : CMDiffAt 2 (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) :=
      ContMDiffAt.comp_of_eq hf h1 ((extChartAt 𝓘(ℝ, E) x).left_inv hx)
    exact contMDiffAt_iff_contDiffAt.mp h2
  -- differentiability of the chart pullbacks
  have hdX : DifferentiableAt ℝ
      (mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm X (range 𝓘(ℝ, E)))
      (extChartAt 𝓘(ℝ, E) x x) := by
    have := (hX.mdifferentiableWithinAt (s := univ)).differentiableWithinAt_mpullbackWithin_vectorField
    simp only [preimage_univ, univ_inter] at this
    exact this.differentiableAt hrn
  have hdY : DifferentiableAt ℝ
      (mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm Y (range 𝓘(ℝ, E)))
      (extChartAt 𝓘(ℝ, E) x x) := by
    have := (hY.mdifferentiableWithinAt (s := univ)).differentiableWithinAt_mpullbackWithin_vectorField
    simp only [preimage_univ, univ_inter] at this
    exact this.differentiableAt hrn
  -- the pullbacks at the base point
  have hVx : ∀ V : Π y : M, TangentSpace 𝓘(ℝ, E) y,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) x (V x) =
        mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm V (range 𝓘(ℝ, E))
          (extChartAt 𝓘(ℝ, E) x x) := by
    intro V
    have h := (eventuallyEq_mpullback_mpullbackWithin_extChartAt (s := univ) (x := x) V)
    rw [nhdsWithin_univ] at h
    rw [h.self_of_nhds, mpullback_apply, hinv.self_apply_inverse]
  have hdf' : DifferentiableAt ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) x).symm))
      (extChartAt 𝓘(ℝ, E) x x) :=
    (hf'2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  -- the bracket at `x`
  have hbr : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) x (mlieBracket 𝓘(ℝ, E) X Y x) =
      lieBracket ℝ
        (mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm X (range 𝓘(ℝ, E)))
        (mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm Y (range 𝓘(ℝ, E)))
        (extChartAt 𝓘(ℝ, E) x x) := by
    rw [← mlieBracketWithin_univ, mlieBracketWithin_apply, hinv.self_apply_inverse,
      preimage_univ, univ_inter, lieBracketWithin_of_mem_nhds hrn]
  have hloc : f =ᶠ[𝓝 x] (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) ∘ extChartAt 𝓘(ℝ, E) x := by
    filter_upwards [(isOpen_extChartAt_source x).mem_nhds hx] with z hz
    show f z = f ((extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x z))
    rw [(extChartAt 𝓘(ℝ, E) x).left_inv hz]
  rw [mvfderiv_congr_of_eventuallyEq (eventuallyEq_mvfderiv_chart hf Y),
    mvfderiv_congr_of_eventuallyEq (eventuallyEq_mvfderiv_chart hf X),
    mvfderiv_comp_extChartAt hx (hdf'.clm_apply hdY),
    mvfderiv_comp_extChartAt hx (hdf'.clm_apply hdX),
    mvfderiv_congr_of_eventuallyEq hloc,
    mvfderiv_comp_extChartAt hx (hf'2.differentiableAt two_ne_zero),
    hVx, hVx, hbr,
    fderiv_apply_lieBracket hf'2 (by simp [minSmoothness_of_isRCLikeNormedField]) hdY hdX]

end IntermediateCurvature
