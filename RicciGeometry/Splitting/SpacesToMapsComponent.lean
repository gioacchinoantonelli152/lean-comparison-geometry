module

public import RicciGeometry.Manifold.OpenCurvature
public import RicciGeometry.Manifold.OpenVolume
public import RicciGeometry.Analysis.Poincare
public import IntermediateCurvature.Analysis.BochnerPointwise

/-!
# Gradient, Hessian and Laplacian on an open subset, and extension by zero

Support for Theorem 16.17 (lecture notes, p. 100): the splitting map is built on the connected
component `C` of `p` (a complete connected Riemannian manifold, `RicciGeometry.OpenSubset`) and
transported back to `M` (no connectedness hypothesis).

For an open subset `U` of `M` (restricted charts and metric) and `f : M → ℝ` smooth near `x.1`:

* `rgrad_comp_subtypeVal'`: `∇(f ∘ val)(x) = ∇f(x.1)`;
* `rhess_comp_subtypeVal`: `∇²(f ∘ val)(x) = ∇²f(x.1)` (the Levi-Civita connection of `U` is the
  restriction of that of `M`, `OpenSubset.leviCivitaConnection_restrictSection`);
* `rlap_comp_subtypeVal`, `hsNormSq_rhess_comp_subtypeVal`;
* `extendOpens U w`: the extension by `0` of `w : U → ℝ` to `M`; `extendOpens_comp`
  (`extendOpens U w ∘ val = w`) and `contMDiffAt_extendOpens`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

open Classical in
/-- The extension by `0` of a function on an open subset `U` to `M`. -/
def extendOpens (U : Opens M) (w : U → ℝ) : M → ℝ := fun y ↦ if h : y ∈ U then w ⟨y, h⟩ else 0

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem extendOpens_comp (U : Opens M) (w : U → ℝ) : (fun y : U ↦ extendOpens U w y) = w :=
  funext fun y ↦ by simp [extendOpens, y.2]

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem contMDiffAt_extendOpens {U : Opens M} {w : U → ℝ} {x : U}
    (hw : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ w x) :
    ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (extendOpens U w) x := by
  rw [← contMDiffAt_subtype_iff, extendOpens_comp]
  exact hw

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- The gradient on an open subset is the gradient on `M`. -/
theorem rgrad_comp_subtypeVal' {U : Opens M} {f : M → ℝ} (x : U) (hf : MDiffAt f (x : M)) :
    rgrad (E := 𝔼 n) (fun y : U ↦ f y) x = rgrad (E := 𝔼 n) f x := by
  refine (eq_rgrad_iff.2 fun v ↦ ?_).symm
  rw [mvfderiv_comp_subtypeVal x hf]
  exact inner_rgrad f (x : M) v

/-- The Hessian on an open subset is the Hessian on `M`. -/
theorem rhess_comp_subtypeVal {U : Opens M} {f : M → ℝ} {W : Set M} (hW : IsOpen W)
    (hf : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f W) (x : U) (hx : (x : M) ∈ W) :
    rhess (𝔼 n) (fun y : U ↦ f y) x = rhess (𝔼 n) f x := by
  have hf2 : ∀ y ∈ W, CMDiffAt 2 f y := fun y hy ↦
    (hf.contMDiffAt (hW.mem_nhds hy)).of_le (by simp)
  have hev : rgrad (E := 𝔼 n) (fun y : U ↦ f y) =ᶠ[𝓝 x]
      restrictSection U (rgrad (E := 𝔼 n) f) := by
    have : (Subtype.val ⁻¹' W : Set U) ∈ 𝓝 x := (hW.preimage continuous_subtype_val).mem_nhds hx
    filter_upwards [this] with y hy
    exact rgrad_comp_subtypeVal' y ((hf2 y hy).mdifferentiableAt (by simp))
  have hcomp : CMDiffAt 2 (fun y : U ↦ f y) x :=
    (hf2 x hx).comp x (contMDiff_subtype_val x)
  have hX : MDiffAt (T% (rgrad (E := 𝔼 n) (fun y : U ↦ f y))) x := mdifferentiableAt_rgrad hcomp
  have hY : MDiffAt (T% (restrictSection U (rgrad (E := 𝔼 n) f))) x :=
    (mdifferentiableAt_restrict_section_iff _ x).2 (mdifferentiableAt_rgrad (hf2 x hx))
  have h1M : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  ext a
  rw [rhess_apply, cov_congr hX hY hev]
  exact leviCivitaConnection_restrictSection x (mdifferentiableAt_rgrad (hf2 x hx)) a

/-- The Laplacian on an open subset is the Laplacian on `M`. -/
theorem rlap_comp_subtypeVal {U : Opens M} {f : M → ℝ} {W : Set M} (hW : IsOpen W)
    (hf : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f W) (x : U) (hx : (x : M) ∈ W) :
    rlap (𝔼 n) (fun y : U ↦ f y) x = rlap (𝔼 n) f x := by
  rw [rlap_eq_trace_rhess, rlap_eq_trace_rhess, rhess_comp_subtypeVal hW hf x hx]
  rfl

/-- The Hessian norm on an open subset is the Hessian norm on `M`. -/
theorem hsNormSq_rhess_comp_subtypeVal {U : Opens M} {f : M → ℝ} {W : Set M} (hW : IsOpen W)
    (hf : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f W) (x : U) (hx : (x : M) ∈ W) :
    hsNormSq (rhess (𝔼 n) (fun y : U ↦ f y) x) = hsNormSq (rhess (𝔼 n) f x) := by
  rw [rhess_comp_subtypeVal hW hf x hx]
  rfl

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- Inner products of gradients on an open subset are those on `M`. -/
theorem inner_rgrad_comp_subtypeVal {U : Opens M} {f g : M → ℝ} (x : U) (hf : MDiffAt f (x : M))
    (hg : MDiffAt g (x : M)) :
    ⟪rgrad (E := 𝔼 n) (fun y : U ↦ f y) x, rgrad (E := 𝔼 n) (fun y : U ↦ g y) x⟫ =
      ⟪rgrad (E := 𝔼 n) f x, rgrad (E := 𝔼 n) g x⟫ := by
  rw [rgrad_comp_subtypeVal' x hf, rgrad_comp_subtypeVal' x hg]
  rfl

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- Norms of gradients on an open subset are those on `M`. -/
theorem norm_rgrad_comp_subtypeVal' {U : Opens M} {f : M → ℝ} (x : U) (hf : MDiffAt f (x : M)) :
    ‖rgrad (E := 𝔼 n) (fun y : U ↦ f y) x‖ = ‖rgrad (E := 𝔼 n) f x‖ := by
  rw [rgrad_comp_subtypeVal' x hf]
  rfl

end RicciGeometry
