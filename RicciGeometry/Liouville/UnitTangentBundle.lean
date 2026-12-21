module

public import RicciGeometry.Liouville.SphereMeasure
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The unit tangent sphere bundle and the fibrewise normalized sphere measures

Infrastructure for Lemma 17.4 (Colding 1997). Setting: `M` modelled on `𝔼 n` with the Riemannian metric
given by `[RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]` (the convention of the
intermediate-curvature source: the norm of `v ∈ T_qM` is the fibre norm `‖v‖ = √g_q(v, v)` of
this bundle instance), varying smoothly.

* `Liouville.tangentSpaceMeasurableSpace`, `Liouville.tangentSpaceBorelSpace` (scoped): the
  measurable structure of `𝔼 n` on each `T_qM` (Borel);
* `fibreSphereMeasure q`: the normalized surface measure `σ_q` on the unit sphere of `(T_qM, g_q)`;
* `fibreSphereMeasure_eq_map`: for **every** linear isometry `L : 𝔼 n ≃ₗᵢ T_qM`, `σ_q` is the
  push-forward under `L` of the normalized `Measure.toSphere` of Lebesgue measure on `𝔼 n`
  (so the push-forward does not depend on `L`); `exists_linearIsometryEquiv_tangentSpace`;
* `fibreSphereMeasure_univ`: `σ_q` has total mass `1` for `n ≥ 1`;
* `UnitTangentBundle n M` (`SM`): the unit vectors of the tangent bundle, with the subspace
  topology and its Borel σ-algebra; `continuous_norm_tangentBundle`;
* `sphereIncl q`: the (continuous) inclusion of the unit sphere of `T_qM` into `SM`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Measure Bundle Manifold
open scoped ENNReal Manifold ContDiff Topology RealInnerProductSpace

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

namespace Liouville

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (𝔼 n) M]

/-- The measurable structure of a tangent space `T_qM` (definitionally `𝔼 n`): Mathlib's
measurable structure of `𝔼 n`, which is Borel. Scoped (`open scoped RicciGeometry.Liouville`) to
avoid instance diamonds for importers. -/
scoped instance tangentSpaceMeasurableSpace (q : M) :
    MeasurableSpace (TangentSpace 𝓘(ℝ, 𝔼 n) q) :=
  inferInstanceAs (MeasurableSpace (𝔼 n))

scoped instance tangentSpaceBorelSpace (q : M) : BorelSpace (TangentSpace 𝓘(ℝ, 𝔼 n) q) :=
  inferInstanceAs (BorelSpace (𝔼 n))

end Liouville

open scoped Liouville

section Fibre

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (𝔼 n) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]


variable (n) in
/-- The **normalized surface measure** `σ_q` on the unit sphere of `(T_qM, g_q)`. -/
def fibreSphereMeasure (q : M) : Measure (sphere (0 : TangentSpace 𝓘(ℝ, 𝔼 n) q) 1) :=
  unitSphereMeasure (TangentSpace 𝓘(ℝ, 𝔼 n) q)

/-- `σ_q` is the push-forward of the normalized sphere measure `(ν.toSphere univ)⁻¹ • ν.toSphere`
of Lebesgue measure `ν` on `𝔼 n` under **any** linear isometry `L : 𝔼 n ≃ₗᵢ T_qM`. -/
theorem fibreSphereMeasure_eq_map {q : M} (L : (𝔼 n) ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, 𝔼 n) q) :
    fibreSphereMeasure n q =
      (((volume : Measure (𝔼 n)).toSphere univ)⁻¹ • (volume : Measure (𝔼 n)).toSphere).map
        (sphereMap L) := by
  rw [fibreSphereMeasure, ← map_unitSphereMeasure L,
    unitSphereMeasure_eq_smul_toSphere (volume : Measure (𝔼 n))]

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem finrank_tangentSpace (q : M) : Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) q) = n :=
  finrank_euclideanSpace_fin

/-- Linear isometries `𝔼 n ≃ T_qM` exist (orthonormal bases of `(T_qM, g_q)`). -/
theorem exists_linearIsometryEquiv_tangentSpace (q : M) :
    Nonempty ((𝔼 n) ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, 𝔼 n) q) :=
  ⟨((stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) q)).reindex
    (finCongr (finrank_tangentSpace q))).repr.symm⟩

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem nontrivial_tangentSpace (hn : n ≠ 0) (q : M) : Nontrivial (TangentSpace 𝓘(ℝ, 𝔼 n) q) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_tangentSpace]; omega)

/-- `σ_q` is a probability measure for `n ≥ 1`. -/
theorem fibreSphereMeasure_univ (hn : n ≠ 0) (q : M) : fibreSphereMeasure n q univ = 1 := by
  have := nontrivial_tangentSpace hn q
  exact unitSphereMeasure_univ

end Fibre

section Bundle

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

variable (n M) in
/-- The **unit tangent (sphere) bundle** `SM = {(q, w) : w ∈ T_qM, ‖w‖ = 1}`, the norm being the
Riemannian fibre norm. -/
def UnitTangentBundle : Type _ := {v : TangentBundle 𝓘(ℝ, 𝔼 n) M // ‖v.2‖ = 1}

/-- `SM` carries the subspace topology of the tangent bundle. -/
instance : TopologicalSpace (UnitTangentBundle n M) := instTopologicalSpaceSubtype

/-- `SM` carries the Borel σ-algebra of its topology. -/
instance : MeasurableSpace (UnitTangentBundle n M) := borel _

instance : BorelSpace (UnitTangentBundle n M) := ⟨rfl⟩

/-- The underlying tangent vector of a point of `SM`. -/
def UnitTangentBundle.val (w : UnitTangentBundle n M) : TangentBundle 𝓘(ℝ, 𝔼 n) M :=
  Subtype.val w

/-- The base point of a point of `SM`. -/
def UnitTangentBundle.proj (w : UnitTangentBundle n M) : M := w.val.proj

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] in
theorem UnitTangentBundle.norm_val (w : UnitTangentBundle n M) : ‖w.val.2‖ = 1 := w.2

theorem UnitTangentBundle.continuous_val :
    Continuous (UnitTangentBundle.val : UnitTangentBundle n M → TangentBundle 𝓘(ℝ, 𝔼 n) M) :=
  continuous_subtype_val

theorem UnitTangentBundle.continuous_proj :
    Continuous (UnitTangentBundle.proj : UnitTangentBundle n M → M) :=
  (FiberBundle.continuous_proj (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n))).comp continuous_val

variable (n) in
/-- The inclusion of the unit sphere of `T_qM` into `SM`. -/
def sphereIncl (q : M) (v : sphere (0 : TangentSpace 𝓘(ℝ, 𝔼 n) q) 1) : UnitTangentBundle n M :=
  ⟨⟨q, v⟩, mem_sphere_zero_iff_norm.1 v.2⟩

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] in
@[simp] theorem sphereIncl_proj (q : M) (v : sphere (0 : TangentSpace 𝓘(ℝ, 𝔼 n) q) 1) :
    (sphereIncl n q v).proj = q := rfl

theorem continuous_sphereIncl (q : M) : Continuous (sphereIncl n q) :=
  ((FiberBundle.continuous_totalSpaceMk (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) q).comp
    continuous_subtype_val).subtype_mk _

theorem measurable_sphereIncl (q : M) : Measurable (sphereIncl n q) :=
  (continuous_sphereIncl q).measurable

/-- A smooth Riemannian metric is continuous. -/
theorem isContinuousRiemannianBundle_tangent
    [h : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] :
    IsContinuousRiemannianBundle (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) := by
  obtain ⟨g, hg, hgi⟩ := h.exists_contMDiff
  exact ⟨⟨g, hg.continuous, hgi⟩⟩

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- The fibre norm is continuous on the tangent bundle. -/
theorem continuous_norm_tangentBundle :
    Continuous (fun v : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ ‖v.2‖) := by
  have := isContinuousRiemannianBundle_tangent (n := n) (M := M)
  have h : Continuous (fun v : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ ⟪v.2, v.2⟫) :=
    Continuous.inner_bundle (F := 𝔼 n) (b := TotalSpace.proj) (v := fun v ↦ v.2)
      (w := fun v ↦ v.2) continuous_id continuous_id
  exact h.sqrt.congr fun v ↦ (norm_eq_sqrt_real_inner v.2).symm

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- Fibrewise scalar multiplication by a continuous function is continuous on the tangent
bundle. -/
theorem continuous_smul_tangentBundle {X : Type*} [TopologicalSpace X]
    {f : X → TangentBundle 𝓘(ℝ, 𝔼 n) M} (hf : Continuous f) {c : X → ℝ} (hc : Continuous c) :
    Continuous (fun x ↦ (⟨(f x).proj, c x • (f x).2⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) := by
  refine continuous_iff_continuousAt.2 fun x ↦ (FiberBundle.continuousAt_totalSpace (𝔼 n) _).2
    ⟨((FiberBundle.continuous_proj (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n))).comp hf).continuousAt, ?_⟩
  set e := trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) (f x).proj
  have hx : f x ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
  have hc' : ContinuousAt (fun y ↦ c y • (e (f y)).2) x :=
    hc.continuousAt.smul ((e.continuousAt hx).comp hf.continuousAt).snd
  refine hc'.congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hx)] with y hy
  exact (e.linear ℝ (e.mem_source.1 hy)).map_smul (c y) (f y).2

/-- The normalization `(q, v) ↦ (q, v / ‖v‖)` of nonzero tangent vectors. -/
def normalizeTangent (z : {z : TangentBundle 𝓘(ℝ, 𝔼 n) M // 0 < ‖z.2‖}) :
    UnitTangentBundle n M :=
  ⟨⟨z.1.proj, ‖z.1.2‖⁻¹ • z.1.2⟩, by
    show ‖‖z.1.2‖⁻¹ • z.1.2‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ z.2.ne']⟩

theorem continuous_normalizeTangent :
    Continuous (normalizeTangent : {z : TangentBundle 𝓘(ℝ, 𝔼 n) M // 0 < ‖z.2‖} → _) :=
  (continuous_smul_tangentBundle continuous_subtype_val
    ((continuous_norm_tangentBundle.comp continuous_subtype_val).inv₀ fun z ↦ z.2.ne')).subtype_mk _

end Bundle

end RicciGeometry
