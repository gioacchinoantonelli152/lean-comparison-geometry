module

public import RicciGeometry.Liouville.UnitTangentBundle
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The Liouville measure on the unit tangent bundle

Infrastructure for Lemma 17.4 (Colding 1997).

* `liouvilleKernel n q`: the normalized sphere measure `σ_q` of `T_qM`, as a measure on `SM`;
* `measurable_liouvilleKernel`: `q ↦ σ_q` is a measurable kernel (`M` second countable). Proof:
  over the base set of a bundle trivialization, `σ_q(A_q) = Leb(cone(A)_q) / Leb(B_q)` (the cone
  formula of `unitSphereMeasure_apply` for the Haar measure transported by the trivialization),
  and these slice measures are measurable by Tonelli; a countable cover by base sets concludes;
* `liouvilleMeasure n μ := μ.bind (liouvilleKernel n)`: the **Liouville measure**
  `λ = ∫ σ_q dμ(q)` on `SM`;
* `lintegral_liouvilleMeasure`: `∫ F dλ = ∫_M ∫_{S_q} F dσ_q dμ(q)` for measurable `F ≥ 0`;
* `liouvilleMeasure_proj_preimage`: `λ(π⁻¹ B) = μ(B)` for measurable `B` (`n ≥ 1`),
  in particular `λ(SB_r(p)) = Vol(B_r(p))` (`liouvilleMeasure_sphereBall`).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Measure Bundle Manifold
open scoped ENNReal Manifold ContDiff Topology Pointwise

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- A function that agrees, near every point, with a measurable function is measurable (second
countable domain). -/
theorem measurable_of_locally_eqOn {X β : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace β] {f : X → β}
    (h : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ g : X → β, Measurable g ∧ EqOn f g U) :
    Measurable f := by
  choose U hU hxU g hg hfg using h
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
  intro B hB
  have hpre : f ⁻¹' B = ⋃ x ∈ T, U x ∩ g x ⁻¹' B := by
    ext y
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, exists_prop]
    constructor
    · intro hy
      have hy' : y ∈ ⋃ x ∈ T, U x := by rw [hT]; exact mem_iUnion.2 ⟨y, hxU y⟩
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy'
      exact ⟨x, hx, hyx, hfg x hyx ▸ hy⟩
    · rintro ⟨x, -, hyx, hy⟩
      rw [hfg x hyx]; exact hy
  rw [hpre]
  exact MeasurableSet.biUnion hTc fun x _ ↦ (hU x).measurableSet.inter (hg x hB)

namespace Liouville

/-- The Borel σ-algebra on the tangent bundle (scoped: `open scoped RicciGeometry.Liouville`). -/
scoped instance tangentBundleMeasurableSpace {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] :
    MeasurableSpace (TangentBundle 𝓘(ℝ, 𝔼 n) M) :=
  borel _

scoped instance tangentBundleBorelSpace {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] :
    BorelSpace (TangentBundle 𝓘(ℝ, 𝔼 n) M) :=
  ⟨rfl⟩

end Liouville

open scoped Liouville

section Liouville

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]


/-! ### Cones and balls in the tangent bundle -/

/-- The open cone `{t w : 0 < t < 1, w ∈ A}` over a set `A ⊆ SM`, as a subset of `TM`. -/
def coneSet (A : Set (UnitTangentBundle n M)) : Set (TangentBundle 𝓘(ℝ, 𝔼 n) M) :=
  Subtype.val '' ({z | ‖z.1.2‖ < 1} ∩ normalizeTangent ⁻¹' A)

/-- The open unit ball bundle `{(q, v) : ‖v‖ < 1}`. -/
def unitBallSet (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (𝔼 n) M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] :
    Set (TangentBundle 𝓘(ℝ, 𝔼 n) M) :=
  {z | ‖z.2‖ < 1}

theorem measurableSet_coneSet {A : Set (UnitTangentBundle n M)} (hA : MeasurableSet A) :
    MeasurableSet (coneSet A) :=
  (MeasurableEmbedding.subtype_coe (isOpen_lt continuous_const
    continuous_norm_tangentBundle).measurableSet).measurableSet_image.2
    ((isOpen_lt (continuous_norm_tangentBundle.comp continuous_subtype_val)
      continuous_const).measurableSet.inter (continuous_normalizeTangent.measurable hA))

theorem measurableSet_unitBallSet : MeasurableSet (unitBallSet n M) :=
  (isOpen_lt continuous_norm_tangentBundle continuous_const).measurableSet

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem mem_coneSet_iff {A : Set (UnitTangentBundle n M)} {q : M}
    {v : TangentSpace 𝓘(ℝ, 𝔼 n) q} :
    (⟨q, v⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈ coneSet A ↔
      ∃ h : 0 < ‖v‖, ‖v‖ < 1 ∧ normalizeTangent ⟨⟨q, v⟩, h⟩ ∈ A := by
  constructor
  · rintro ⟨⟨z, hz⟩, ⟨h1, h2⟩, hzq⟩
    simp only at hzq
    subst hzq
    exact ⟨hz, h1, h2⟩
  · rintro ⟨h, h1, h2⟩
    exact ⟨⟨⟨q, v⟩, h⟩, ⟨h1, h2⟩, rfl⟩

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- The fibre of the cone over `A` at `q` is the cone `(0,1) • A_q` in `T_qM`. -/
theorem Ioo_smul_image_sphereIncl_preimage (A : Set (UnitTangentBundle n M)) (q : M) :
    Ioo (0 : ℝ) 1 • ((↑) '' (sphereIncl n q ⁻¹' A)) =
      {v : TangentSpace 𝓘(ℝ, 𝔼 n) q | (⟨q, v⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈ coneSet A} := by
  ext v
  change v ∈ Ioo (0 : ℝ) 1 • _ ↔ (⟨q, v⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈ coneSet A
  rw [mem_coneSet_iff, Set.mem_smul]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, _, ⟨s, hs, rfl⟩, rfl⟩
    have hsn : ‖(s : TangentSpace 𝓘(ℝ, 𝔼 n) q)‖ = 1 := mem_sphere_zero_iff_norm.1 s.2
    have hv : ‖t • (s : TangentSpace 𝓘(ℝ, 𝔼 n) q)‖ = t := by
      rw [norm_smul, hsn, mul_one, Real.norm_of_nonneg ht0.le]
    refine ⟨by rw [hv]; exact ht0, by rw [hv]; exact ht1, ?_⟩
    have heq : normalizeTangent (n := n) (M := M)
        ⟨⟨q, t • (s : TangentSpace 𝓘(ℝ, 𝔼 n) q)⟩, by rw [hv]; exact ht0⟩ = sphereIncl n q s := by
      apply Subtype.ext
      show (⟨q, ‖t • (s : TangentSpace 𝓘(ℝ, 𝔼 n) q)‖⁻¹ • t • (s : TangentSpace 𝓘(ℝ, 𝔼 n) q)⟩ :
        TangentBundle 𝓘(ℝ, 𝔼 n) M) = ⟨q, s⟩
      rw [hv, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
    rw [heq]
    exact hs
  · rintro ⟨h, h1, h2⟩
    refine ⟨‖v‖, ⟨h, h1⟩, _, ⟨⟨‖v‖⁻¹ • v, ?_⟩, h2, rfl⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h.ne']
    · show ‖v‖ • ‖v‖⁻¹ • v = v
      rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]

/-! ### Slices through a trivialization -/

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem preimage_symm_slice (q₀ : M) {q : M}
    (hq : q ∈ (trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) q₀).baseSet)
    (C : Set (TangentBundle 𝓘(ℝ, 𝔼 n) M)) :
    ((trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) q₀).continuousLinearEquivAt ℝ q hq).symm ⁻¹'
        {v | (⟨q, v⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈ C} =
      Prod.mk q ⁻¹' ((trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) q₀).target ∩
        (trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) q₀).toOpenPartialHomeomorph.symm ⁻¹' C) := by
  ext u
  simp only [mem_preimage, Set.mem_ofPred_eq, mem_inter_iff, Trivialization.mem_target, hq, true_and,
    Trivialization.continuousLinearEquivAt_symm_apply]
  rw [Trivialization.mk_symm _ hq u]

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem measurableSet_target_inter_preimage [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] (q₀ : M) {C : Set (TangentBundle 𝓘(ℝ, 𝔼 n) M)}
    (hC : MeasurableSet C) :
    MeasurableSet ((trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) q₀).target ∩
      (trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) q₀).toOpenPartialHomeomorph.symm ⁻¹' C) := by
  set e := trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) q₀
  have hc : Continuous (e.target.domRestrict e.toOpenPartialHomeomorph.symm) :=
    continuousOn_iff_continuous_domRestrict.1 e.toOpenPartialHomeomorph.continuousOn_symm
  rw [← Subtype.image_preimage_coe]
  exact (MeasurableEmbedding.subtype_coe e.open_target.measurableSet).measurableSet_image.2
    (hc.measurable hC)

/-! ### The kernel `q ↦ σ_q` -/

variable (n) in
/-- The normalized sphere measure `σ_q` of `T_qM`, as a measure on `SM` (concentrated on the
fibre over `q`). -/
def liouvilleKernel (q : M) : Measure (UnitTangentBundle n M) :=
  (fibreSphereMeasure n q).map (sphereIncl n q)

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem liouvilleKernel_apply {A : Set (UnitTangentBundle n M)} (hA : MeasurableSet A) (q : M) :
    liouvilleKernel n q A = fibreSphereMeasure n q (sphereIncl n q ⁻¹' A) :=
  map_apply (measurable_sphereIncl q) hA

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- **Cone formula in a trivialization**: over the base set of a bundle trivialization `e`,
`σ_q(A_q) = Leb((e(cone A))_q) / Leb((e(B))_q)`. -/
theorem liouvilleKernel_apply_eq_slice (hn : n ≠ 0) {A : Set (UnitTangentBundle n M)}
    (hA : MeasurableSet A) (q₀ : M) {q : M}
    (hq : q ∈ (trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) q₀).baseSet) :
    liouvilleKernel n q A =
      volume (Prod.mk q ⁻¹' ((trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) q₀).target ∩
        (trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) q₀).toOpenPartialHomeomorph.symm ⁻¹'
          coneSet A)) /
      volume (Prod.mk q ⁻¹' ((trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) q₀).target ∩
        (trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) q₀).toOpenPartialHomeomorph.symm ⁻¹'
          unitBallSet n M)) := by
  have := nontrivial_tangentSpace hn q
  set L := (trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) q₀).continuousLinearEquivAt ℝ q hq
  have : ((volume : Measure (𝔼 n)).map L.symm).IsAddHaarMeasure :=
    L.symm.isAddHaarMeasure_map _
  have hE : MeasurableEmbedding L.symm := L.symm.toHomeomorph.measurableEmbedding
  rw [liouvilleKernel_apply hA, fibreSphereMeasure,
    unitSphereMeasure_apply ((volume : Measure (𝔼 n)).map L.symm) (measurable_sphereIncl q hA),
    Ioo_smul_image_sphereIncl_preimage, hE.map_apply, hE.map_apply,
    show ball (0 : TangentSpace 𝓘(ℝ, 𝔼 n) q) 1 =
      {v | (⟨q, v⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈ unitBallSet n M} from by
        ext v; simp [unitBallSet],
    preimage_symm_slice, preimage_symm_slice]

/-- **Measurability of the kernel** `q ↦ σ_q` (for second countable `M`). -/
theorem measurable_liouvilleKernel [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] :
    Measurable (liouvilleKernel n : M → Measure (UnitTangentBundle n M)) := by
  rcases eq_or_ne n 0 with hn | hn
  · have h0 : ∀ q : M, liouvilleKernel n q = 0 := fun q ↦ by
      have : Subsingleton (TangentSpace 𝓘(ℝ, 𝔼 n) q) :=
        Module.finrank_zero_iff.1 ((finrank_tangentSpace q).trans hn)
      have := isEmpty_sphere_of_subsingleton (V := TangentSpace 𝓘(ℝ, 𝔼 n) q)
      rw [liouvilleKernel, Measure.eq_zero_of_isEmpty (fibreSphereMeasure n q), Measure.map_zero]
    have h0' : (liouvilleKernel n : M → Measure (UnitTangentBundle n M)) = fun _ ↦ 0 := funext h0
    rw [h0']
    exact measurable_const
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ measurable_of_locally_eqOn fun q₀ ↦ ?_
  refine ⟨_, (trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) q₀).open_baseSet,
    FiberBundle.mem_baseSet_trivializationAt' q₀, _, ?_,
    fun q hq ↦ liouvilleKernel_apply_eq_slice hn hA q₀ hq⟩
  exact (measurable_measure_prodMk_left (measurableSet_target_inter_preimage q₀
    (measurableSet_coneSet hA))).div (measurable_measure_prodMk_left
      (measurableSet_target_inter_preimage q₀ measurableSet_unitBallSet))

/-! ### The Liouville measure -/

variable (n) in
/-- The **Liouville measure** `λ = ∫ σ_q dμ(q)` on the unit tangent bundle `SM`: the product of the
measure `μ` on `M` (the Riemannian volume, in applications) with the normalized surface measures
`σ_q` on the unit spheres of the tangent spaces. It is only defined for second countable `M`
with its Borel σ-algebra, where the kernel `q ↦ σ_q` is measurable (`measurable_liouvilleKernel`;
complete connected Riemannian manifolds are second countable, being proper); the
characterization is `lintegral_liouvilleMeasure`. -/
def liouvilleMeasure [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (μ : Measure M) : Measure (UnitTangentBundle n M) :=
  μ.bind (liouvilleKernel n)

/-- **Characterization of the Liouville measure**:
`∫ F dλ = ∫_M ∫_{S_q} F dσ_q dμ(q)` for every measurable `F : SM → [0, ∞]`. -/
theorem lintegral_liouvilleMeasure [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (μ : Measure M) {F : UnitTangentBundle n M → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F w ∂liouvilleMeasure n μ =
      ∫⁻ q, ∫⁻ v, F (sphereIncl n q v) ∂fibreSphereMeasure n q ∂μ := by
  rw [liouvilleMeasure, lintegral_bind measurable_liouvilleKernel.aemeasurable hF.aemeasurable]
  refine lintegral_congr fun q ↦ ?_
  rw [liouvilleKernel, lintegral_map hF (measurable_sphereIncl q)]

/-- `λ(A) = ∫_M σ_q(A_q) dμ(q)` for measurable `A ⊆ SM`. -/
theorem liouvilleMeasure_apply [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (μ : Measure M) {A : Set (UnitTangentBundle n M)} (hA : MeasurableSet A) :
    liouvilleMeasure n μ A = ∫⁻ q, fibreSphereMeasure n q (sphereIncl n q ⁻¹' A) ∂μ := by
  rw [liouvilleMeasure, bind_apply hA measurable_liouvilleKernel.aemeasurable]
  exact lintegral_congr fun q ↦ liouvilleKernel_apply hA q

/-- **Item (e)**: `λ(π⁻¹ B) = μ(B)` for every measurable `B ⊆ M` (`n ≥ 1`). -/
theorem liouvilleMeasure_proj_preimage [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] (hn : n ≠ 0) (μ : Measure M) {B : Set M} (hB : MeasurableSet B) :
    liouvilleMeasure n μ (UnitTangentBundle.proj ⁻¹' B) = μ B := by
  rw [liouvilleMeasure_apply μ (UnitTangentBundle.continuous_proj.measurable hB),
    ← lintegral_indicator_one hB]
  refine lintegral_congr fun q ↦ ?_
  by_cases hq : q ∈ B
  · have : sphereIncl n q ⁻¹' (UnitTangentBundle.proj ⁻¹' B) = univ := by
      ext v; simp [hq]
    rw [this, fibreSphereMeasure_univ hn, indicator_of_mem hq, Pi.one_apply]
  · have : sphereIncl n q ⁻¹' (UnitTangentBundle.proj ⁻¹' B) = ∅ := by
      ext v; simp [hq]
    rw [this, measure_empty, indicator_of_notMem hq]

end Liouville

section Ball

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

variable (n) in
/-- `SB_r(p) = {(q, w) ∈ SM : q ∈ B_r(p)}`, the part of the unit tangent bundle over the open ball
`B_r(p)` (extended radius `r`). -/
def sphereBall (p : M) (r : ℝ≥0∞) : Set (UnitTangentBundle n M) :=
  UnitTangentBundle.proj ⁻¹' eball p r

/-- **Item (e)**: `λ(SB_r(p)) = Vol(B_r(p))` (`n ≥ 1`, `μ` any measure on `M`, e.g. the Riemannian
volume). -/
theorem liouvilleMeasure_sphereBall [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (hn : n ≠ 0) (μ : Measure M) (p : M) (r : ℝ≥0∞) :
    liouvilleMeasure n μ (sphereBall n p r) = μ (eball p r) :=
  liouvilleMeasure_proj_preimage hn μ isOpen_eball.measurableSet

end Ball

end RicciGeometry
