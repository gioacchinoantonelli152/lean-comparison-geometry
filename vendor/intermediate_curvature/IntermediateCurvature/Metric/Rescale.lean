module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Riemannian rescaling `g ↦ c² g` (blueprint C.10.2, metric part)

For `c > 0` (a `Fact (0 < c)` instance) and a manifold `M` with an extended distance and a
Riemannian metric `g` on its tangent bundle, `Rescale c M` is the type synonym of `M` carrying

* the same charts (`ChartedSpace`, `IsManifold`), the same topology, uniformity, measurable
  structure (so `ConnectedSpace`, `CompleteSpace`, `BorelSpace` are inherited);
* the extended distance `c · d` (`edist_toRescale`);
* the Riemannian metric `c² g` (`inner_rescale`, `norm_rescale`), which is `C^k` whenever `g` is
  (`IsContMDiffRiemannianBundle`).

Main results:
* `riemannianEDist_rescale`: the Riemannian distance of `c² g` is `c` times that of `g`;
* hence `IsRiemannianManifold I (Rescale c M)` whenever `IsRiemannianManifold I M`;
* balls: `B̄^{c²g}_{c r}(x) = B̄^g_r(x)` and the same for open balls
  (`toRescale_preimage_closedEBall`, `toRescale_preimage_eball`).
-/

@[expose] public section

open Set Manifold Filter Bornology
open scoped ENNReal Manifold ContDiff Topology Uniformity

noncomputable section

universe u

namespace IntermediateCurvature

/-- The type synonym of `M` carrying the rescaled structure `g ↦ c² g` (distance `c · d`). -/
def Rescale (c : ℝ) (M : Type u) : Type u := M

namespace Rescale

variable {c : ℝ} {M : Type u}

/-- The identity `M → Rescale c M`. -/
def toRescale (c : ℝ) (x : M) : Rescale c M := x

/-- The identity `Rescale c M → M`. -/
def ofRescale (x : Rescale c M) : M := x

@[simp] theorem toRescale_ofRescale (x : Rescale c M) : toRescale c (ofRescale x) = x := rfl

@[simp] theorem ofRescale_toRescale (x : M) : ofRescale (toRescale c x) = x := rfl

theorem toRescale_bijective : Function.Bijective (toRescale (M := M) c) :=
  ⟨fun _ _ h ↦ h, fun x ↦ ⟨ofRescale x, rfl⟩⟩

/-! ### The extended metric `c · d` -/

section EMetric

variable [hc : Fact (0 < c)]

theorem ofReal_ne_zero : ENNReal.ofReal c ≠ 0 := by
  simpa using hc.out

theorem ofReal_ne_top : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top

variable (c M) in
/-- The scaled uniformity identity: `𝓤 M = ⨅ ε > 0, 𝓟 {p | c · d(p) < ε}`. -/
theorem uniformity_eq_scaled [PseudoEMetricSpace M] :
    𝓤 M = ⨅ ε > 0, 𝓟 {p : M × M | ENNReal.ofReal c * edist p.1 p.2 < ε} := by
  rw [uniformity_pseudoedist]
  refine le_antisymm (le_iInf₂ fun ε hε ↦ ?_) (le_iInf₂ fun ε hε ↦ ?_)
  · refine iInf₂_le_of_le (ε / ENNReal.ofReal c)
      (ENNReal.div_pos hε.ne' ofReal_ne_top) (principal_mono.2 fun p hp ↦ ?_)
    simp only [mem_ofPred_eq] at hp ⊢
    rw [mul_comm]
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl ofReal_ne_zero) (Or.inl ofReal_ne_top)).1 hp
  · refine iInf₂_le_of_le (ENNReal.ofReal c * ε)
      (ENNReal.mul_pos ofReal_ne_zero hε.ne') (principal_mono.2 fun p hp ↦ ?_)
    simp only [mem_ofPred_eq] at hp ⊢
    exact (ENNReal.mul_lt_mul_iff_right ofReal_ne_zero ofReal_ne_top).1 hp

instance [EMetricSpace M] : EMetricSpace (Rescale c M) where
  edist x y := ENNReal.ofReal c * edist (ofRescale x) (ofRescale y)
  edist_self x := by rw [edist_self (ofRescale x), mul_zero]
  edist_comm x y := by rw [edist_comm]
  edist_triangle x y z := by
    rw [← mul_add]; gcongr; exact edist_triangle _ _ _
  toUniformSpace := (inferInstance : UniformSpace M)
  uniformity_edist := uniformity_eq_scaled c M
  eq_of_edist_eq_zero {x y} h := by
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h ofReal_ne_zero
    · exact (eq_of_edist_eq_zero h : ofRescale x = ofRescale y)

variable [EMetricSpace M]

theorem edist_toRescale (x y : M) :
    edist (toRescale c x) (toRescale c y) = ENNReal.ofReal c * edist x y := rfl

theorem edist_rescale (x y : Rescale c M) :
    edist x y = ENNReal.ofReal c * edist (ofRescale x) (ofRescale y) := rfl

theorem toRescale_preimage_closedEBall (x : M) (r : ℝ≥0∞) :
    toRescale c ⁻¹' Metric.closedEBall (toRescale c x) (ENNReal.ofReal c * r) =
      Metric.closedEBall x r := by
  ext y
  simp only [mem_preimage, Metric.mem_closedEBall, edist_toRescale]
  exact ENNReal.mul_le_mul_iff_right ofReal_ne_zero ofReal_ne_top

theorem toRescale_preimage_eball (x : M) (r : ℝ≥0∞) :
    toRescale c ⁻¹' Metric.eball (toRescale c x) (ENNReal.ofReal c * r) =
      Metric.eball x r := by
  ext y
  simp only [mem_preimage, Metric.mem_eball, edist_toRescale]
  exact ENNReal.mul_lt_mul_iff_right ofReal_ne_zero ofReal_ne_top

/-- Real radii: `B̄^{c²g}_{c r}(x) = B̄^g_r(x)`. -/
theorem toRescale_preimage_closedEBall_ofReal (x : M) (r : ℝ) :
    toRescale c ⁻¹' Metric.closedEBall (toRescale c x) (ENNReal.ofReal (c * r)) =
      Metric.closedEBall x (ENNReal.ofReal r) := by
  rw [ENNReal.ofReal_mul hc.out.le, toRescale_preimage_closedEBall]

/-- Real radii: `B^{c²g}_{c r}(x) = B^g_r(x)`. -/
theorem toRescale_preimage_eball_ofReal (x : M) (r : ℝ) :
    toRescale c ⁻¹' Metric.eball (toRescale c x) (ENNReal.ofReal (c * r)) =
      Metric.eball x (ENNReal.ofReal r) := by
  rw [ENNReal.ofReal_mul hc.out.le, toRescale_preimage_eball]

/-- The open-ball identity for the measure-theoretic images. -/
theorem image_toRescale_eq_preimage_ofRescale (s : Set M) :
    toRescale c '' s = ofRescale ⁻¹' s := by
  ext y; exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ hx, fun h ↦ ⟨ofRescale y, h, rfl⟩⟩

instance [ConnectedSpace M] : ConnectedSpace (Rescale c M) :=
  inferInstanceAs (ConnectedSpace M)

instance [CompleteSpace M] : CompleteSpace (Rescale c M) :=
  inferInstanceAs (CompleteSpace M)

instance [MeasurableSpace M] : MeasurableSpace (Rescale c M) :=
  inferInstanceAs (MeasurableSpace M)

instance [MeasurableSpace M] [BorelSpace M] : BorelSpace (Rescale c M) :=
  inferInstanceAs (BorelSpace M)

theorem continuous_toRescale : Continuous (toRescale (M := M) c) := continuous_id

theorem continuous_ofRescale : Continuous (ofRescale (c := c) (M := M)) := continuous_id

theorem measurable_toRescale [MeasurableSpace M] : Measurable (toRescale (M := M) c) :=
  measurable_id

theorem measurable_ofRescale [MeasurableSpace M] : Measurable (ofRescale (c := c) (M := M)) :=
  measurable_id

end EMetric

/-! ### Charts and the Riemannian metric `c² g` -/

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [hc : Fact (0 < c)] [EMetricSpace M] [ChartedSpace H M]

instance : ChartedSpace H (Rescale c M) := inferInstanceAs (ChartedSpace H M)

instance {k : WithTop ℕ∞} [IsManifold I k M] : IsManifold I k (Rescale c M) :=
  inferInstanceAs (IsManifold I k M)

/-- Smoothness of a constant multiple of a fibrewise bilinear form, transported from `M` to
`Rescale c M` (stated with the plain fibre instances of the tangent bundle, without the scoped
Riemannian instances, so that the two sides are cheaply definitionally equal). -/
theorem contMDiff_smul_bilin_rescale {k : WithTop ℕ∞} [IsManifold I 1 M]
    (g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) k
      (fun b ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) b (g b))) (a : ℝ) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) k
      (fun b : Rescale c M ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun b : Rescale c M ↦ TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] ℝ) b
        (a • (g (ofRescale b) : TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] ℝ))) := by
  have h : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) k
      (fun b : Rescale c M ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun b : Rescale c M ↦ TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] ℝ) b
        (g (ofRescale b) : TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] ℝ)) := hg
  exact h.const_smul_section

open Bundle

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The identity `T_x(Rescale c M) → T_x M` (same vector, original metric). -/
def tangentOf {x : Rescale c M} (v : TangentSpace I x) : TangentSpace I (ofRescale x) := v

/-- The metric `g` of `M`, read on the fibres of `Rescale c M`. -/
def baseInner (x : Rescale c M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).inner (ofRescale x)

theorem baseInner_symm (x : Rescale c M) (v w : TangentSpace I x) :
    baseInner x v w = baseInner x w v :=
  (RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).symm (ofRescale x) v w

theorem baseInner_smul (x : Rescale c M) (a : ℝ) (v : TangentSpace I x) :
    baseInner x (a • v) (a • v) = a ^ 2 * baseInner x v v := by
  rw [map_smul, map_smul]
  simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
  ring

/-- The Riemannian metric `c² g` on the tangent bundle of `Rescale c M`. -/
def rescaleMetric : RiemannianMetric (fun x : Rescale c M ↦ TangentSpace I x) where
  inner x := (c ^ 2) • baseInner x
  symm x v w := by
    show c ^ 2 * baseInner x v w = c ^ 2 * baseInner x w v
    rw [baseInner_symm]
  pos x v hv := by
    show 0 < c ^ 2 * baseInner x v v
    exact mul_pos (pow_pos hc.out 2)
      ((RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).pos (ofRescale x) v hv)
  continuousAt x := by
    show ContinuousAt (fun v ↦ c ^ 2 * baseInner x v v) 0
    exact ((RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).continuousAt
      (ofRescale x)).const_mul _
  isVonNBounded x := by
    have h0 := (RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).isVonNBounded
      (ofRescale x)
    let L : TangentSpace I (ofRescale x) →L[ℝ] TangentSpace I x :=
      c⁻¹ • ContinuousLinearMap.id ℝ (TangentSpace I (ofRescale x))
    refine (h0.image L).subset ?_
    intro v hv
    refine ⟨c • v, ?_, ?_⟩
    · have hv' : c ^ 2 * baseInner x v v < 1 := hv
      show baseInner x (c • v) (c • v) < 1
      rw [baseInner_smul]
      exact hv'
    · show c⁻¹ • c • v = v
      rw [smul_smul, inv_mul_cancel₀ hc.out.ne', one_smul]

instance : RiemannianBundle (fun x : Rescale c M ↦ TangentSpace I x) :=
  ⟨rescaleMetric⟩

/-- The inner product of `c² g`. -/
theorem inner_rescale (x : Rescale c M) (v w : TangentSpace I x) :
    inner ℝ v w = c ^ 2 * inner ℝ (tangentOf v) (tangentOf w) := rfl

/-- The norm of `c² g` is `c` times the norm of `g`. -/
theorem norm_rescale (x : Rescale c M) (v : TangentSpace I x) :
    ‖v‖ = c * ‖tangentOf v‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner (tangentOf v), inner_rescale, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.out.le]

theorem enorm_rescale (x : Rescale c M) (v : TangentSpace I x) :
    ‖v‖ₑ = ENNReal.ofReal c * ‖tangentOf v‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, norm_rescale, ENNReal.ofReal_mul hc.out.le]

omit hc [EMetricSpace M] in
/-- The smooth representative of a `C^k` bundle metric, with smoothness stated with the plain fibre
instances (auxiliary, to keep kernel definitional unfolding cheap). -/
theorem exists_contMDiff_plain {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
    [IsManifold I 1 M'] [RiemannianBundle (fun x : M' ↦ TangentSpace I x)] {k : WithTop ℕ∞}
    [h : IsContMDiffRiemannianBundle I k E (fun x : M' ↦ TangentSpace I x)] :
    ∃ g : Π x : M', TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ,
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) k
        (fun b ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun b : M' ↦ TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] ℝ) b (g b)) ∧
      ∀ (x : M') (v w : TangentSpace I x), inner ℝ v w = g x v w := by
  obtain ⟨g, hg, hgi⟩ := h.exists_contMDiff
  exact ⟨g, hg, hgi⟩

omit hc [EMetricSpace M] in
/-- Converse of `exists_contMDiff_plain`. -/
theorem isContMDiffRiemannianBundle_of_plain {M' : Type*} [TopologicalSpace M']
    [ChartedSpace H M'] [IsManifold I 1 M'] [RiemannianBundle (fun x : M' ↦ TangentSpace I x)]
    {k : WithTop ℕ∞} (g : Π x : M', TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) k
      (fun b ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun b : M' ↦ TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] ℝ) b (g b)))
    (hgi : ∀ (x : M') (v w : TangentSpace I x), inner ℝ v w = g x v w) :
    IsContMDiffRiemannianBundle I k E (fun x : M' ↦ TangentSpace I x) :=
  ⟨g, hg, hgi⟩

theorem inner_rescale_eq_smul (g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hgi : ∀ (x : M) (v w : TangentSpace I x), inner ℝ v w = g x v w)
    (x : Rescale c M) (v w : TangentSpace I x) :
    inner ℝ v w = ((c ^ 2) • (g (ofRescale x) :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) v w := by
  rw [inner_rescale, hgi]; rfl

instance {k : WithTop ℕ∞} [IsManifold I 1 M]
    [IsContMDiffRiemannianBundle I k E (fun x : M ↦ TangentSpace I x)] :
    IsContMDiffRiemannianBundle I k E (fun x : Rescale c M ↦ TangentSpace I x) := by
  obtain ⟨g, hg, hgi⟩ := exists_contMDiff_plain (I := I) (M' := M) (k := k)
  exact isContMDiffRiemannianBundle_of_plain _ (contMDiff_smul_bilin_rescale g hg (c ^ 2))
    (inner_rescale_eq_smul g hgi)

/-- **Scaling of the Riemannian distance**: `d_{c²g} = c · d_g`. -/
theorem riemannianEDist_rescale (x y : Rescale c M) :
    riemannianEDist I x y = ENNReal.ofReal c * riemannianEDist I (ofRescale x) (ofRescale y) := by
  rw [riemannianEDist_def, riemannianEDist_def]
  simp_rw [enorm_rescale, MeasureTheory.lintegral_const_mul' _ _ ofReal_ne_top,
    ENNReal.mul_iInf_of_ne ofReal_ne_zero ofReal_ne_top]
  rfl

instance [IsRiemannianManifold I M] : IsRiemannianManifold I (Rescale c M) :=
  ⟨fun x y ↦ by
    rw [edist_rescale, riemannianEDist_rescale, IsRiemannianManifold.out (I := I)]⟩

end Manifold

end Rescale

end IntermediateCurvature
