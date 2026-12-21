module

public import RicciGeometry.Liouville.GeodesicEstimate
public import IntermediateCurvature.Geometry.ConjugateSymm

/-!
# The geodesic flow on the unit tangent bundle

Infrastructure for Lemma 17.4 (Colding 1997). On a
complete Riemannian manifold `M` (modelled on `𝔼 n`), the source's geodesic flow
`IntermediateCurvature.geodesicFlow ξ t = (γ_ξ(t), γ̇_ξ(t))` on `TM` is defined for all times.

* `geodesicFlow_zero`, `geodesicFlow_smul` (`Φ_s(c v) = c Φ_{cs}(v)` fibrewise);
* `continuous_geodesicFlow_uncurry`: `(ξ, t) ↦ Φ_t ξ` is jointly continuous on `TM × ℝ`
  (for `t ≠ 0` by the scaling identity `Φ_t ξ = t⁻¹ Φ_1(t ξ)`, in general by the flow property);
* `UnitTangentBundle.flow t : SM → SM` (`φ_t`), with `flow_zero`, `flow_add`, `flow_neg_flow`,
  `proj_flow` (`π (φ_t w) = γ_w(t)`), `continuous_flow_uncurry`, `continuous_flow`,
  `measurable_flow`, `measurable_proj_flow_uncurry`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Measure Bundle Manifold IntermediateCurvature Filter
open scoped ENNReal Manifold ContDiff Topology

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- Fibrewise scalar multiplication by a function continuous at a point, `ContinuousAt`
version of `continuous_smul_tangentBundle`. -/
theorem continuousAt_smul_tangentBundle {X : Type*} [TopologicalSpace X]
    {f : X → TangentBundle 𝓘(ℝ, 𝔼 n) M} {c : X → ℝ} {x : X} (hf : ContinuousAt f x)
    (hc : ContinuousAt c x) :
    ContinuousAt (fun x ↦ (⟨(f x).proj, c x • (f x).2⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) x := by
  refine (FiberBundle.continuousAt_totalSpace (𝔼 n) _).2 ⟨?_, ?_⟩
  · show ContinuousAt (fun y ↦ (f y).proj) x
    exact (FiberBundle.continuous_proj (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n))).continuousAt.comp hf
  set e := trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) (f x).proj
  have hx : f x ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
  have hc' : ContinuousAt (fun y ↦ c y • (e (f y)).2) x :=
    hc.smul ((e.continuousAt hx).comp hf).snd
  refine hc'.congr_of_eventuallyEq ?_
  filter_upwards [hf.preimage_mem_nhds (e.open_source.mem_nhds hx)] with y hy
  exact (e.linear ℝ (e.mem_source.1 hy)).map_smul (c y) (f y).2

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

local notation "TM" => TangentBundle 𝓘(ℝ, 𝔼 n) M

/-! ### The geodesic flow on `TM` -/

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] in
/-- `Φ_0 = id`. -/
theorem geodesicFlow_zero (ξ : TM) : geodesicFlow ξ 0 = ξ := by
  have h1 := (isGeodesicOn_geodesic ξ.1 ξ.2).hasMFDerivAt (zero_mem_geodesicDomain ξ.1 ξ.2)
  have h2 := (isGeodesicFrom_geodesic ξ.1 ξ.2).hasMFDerivAt
  have h3 := DFunLike.congr_fun (h1.mfderiv.symm.trans h2.mfderiv) (1 : ℝ)
  refine tangentBundle_mk_congr (geodesic_zero ξ.1 ξ.2) ?_
  have hA : (curveVel (𝔼 n) (geodesic ξ.1 ξ.2) 0 : 𝔼 n) =
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (curveVel (𝔼 n) (geodesic ξ.1 ξ.2) 0 : 𝔼 n)) 1 := by simp
  have hB : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ξ.2 : 𝔼 n)) 1 = ξ.2 := by simp
  exact hA.trans (h3.trans hB)

/-- **Scaling**: `Φ_s(p, c v) = (π Φ_{cs}(p, v), c · Φ_{cs}(p, v))`. -/
theorem geodesicFlow_smul (p : M) (v : 𝔼 n) (c s : ℝ) :
    geodesicFlow (⟨p, c • v⟩ : TM) s =
      ⟨(geodesicFlow (⟨p, v⟩ : TM) (c * s)).1, c • (geodesicFlow (⟨p, v⟩ : TM) (c * s)).2⟩ := by
  refine tangentBundle_mk_congr (geodesic_smul (mem_geodesicDomain_univ p v _)) ?_
  show (curveVel (𝔼 n) (geodesic p (c • v)) s : 𝔼 n) =
    c • (curveVel (𝔼 n) (geodesic p v) (c * s) : 𝔼 n)
  rw [curveVel_geodesic_eq_dExp, curveVel_geodesic_eq_dExp, smul_smul, mul_comm s c]
  exact (dExp p ((c * s) • v)).map_smul c v

/-- The geodesic flow as a function on `TM × ℝ`. -/
def geodesicFlowUncurry (x : TM × ℝ) : TM := geodesicFlow x.1 x.2

theorem continuous_geodesicFlow (t : ℝ) : Continuous (fun ξ : TM ↦ geodesicFlow ξ t) :=
  (contMDiff_geodesicFlow t).continuous

omit [CompleteSpace M] in
theorem geodesicFlow_add [CompleteSpace M] (ξ : TM) (s t : ℝ) :
    geodesicFlow (geodesicFlow ξ s) t = geodesicFlow ξ (s + t) :=
  geodesicFlow_geodesicFlow (mem_geodesicDomain_univ _ _ _) (mem_geodesicDomain_univ _ _ _)

/-- Joint continuity at times `t₀ ≠ 0`, from `Φ_t ξ = t⁻¹ Φ_1(t ξ)`. -/
theorem continuousAt_geodesicFlowUncurry_of_ne {x₀ : TM × ℝ} (hx₀ : x₀.2 ≠ 0) :
    ContinuousAt (geodesicFlowUncurry (n := n) (M := M)) x₀ := by
  set g : TM × ℝ → TM := fun x ↦ geodesicFlow (⟨x.1.proj, x.2 • x.1.2⟩ : TM) 1 with hg
  have hgc : Continuous g := (continuous_geodesicFlow 1).comp
    (continuous_smul_tangentBundle continuous_fst continuous_snd)
  have hh : ContinuousAt (fun x : TM × ℝ ↦ (⟨(g x).proj, x.2⁻¹ • (g x).2⟩ : TM)) x₀ :=
    continuousAt_smul_tangentBundle hgc.continuousAt (continuousAt_snd.inv₀ hx₀)
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hx₀)]
    with x hx
  have hx' : x.2 ≠ 0 := hx
  have key := geodesicFlow_smul x.1.proj x.1.2 x.2 1
  rw [mul_one] at key
  have hF := congrArg (fun G : TM ↦ (⟨G.proj, x.2⁻¹ • G.2⟩ : TM)) key
  refine Eq.trans ?_ hF.symm
  refine (tangentBundle_mk_congr rfl ?_).symm
  show x.2⁻¹ • x.2 • ((geodesicFlow (⟨x.1.proj, x.1.2⟩ : TM) x.2).2 : 𝔼 n) =
    (geodesicFlow x.1 x.2).2
  rw [smul_smul, inv_mul_cancel₀ hx', one_smul]

/-- **Joint continuity of the geodesic flow** `(ξ, t) ↦ Φ_t ξ` on `TM × ℝ` (complete `M`). -/
theorem continuous_geodesicFlowUncurry : Continuous (geodesicFlowUncurry (n := n) (M := M)) := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  set c : ℝ := |x₀.2| + 1 with hc
  set k : TM × ℝ → TM × ℝ := fun x ↦ (geodesicFlow x.1 (-c), x.2 + c) with hk
  have hkc : Continuous k :=
    ((continuous_geodesicFlow (-c)).comp continuous_fst).prodMk
      (continuous_snd.add continuous_const)
  have hne : (k x₀).2 ≠ 0 := by
    simp only [hk]
    have := neg_abs_le x₀.2
    intro h; linarith
  have h := (continuousAt_geodesicFlowUncurry_of_ne hne).comp hkc.continuousAt
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  simp only [Function.comp_apply, hk, geodesicFlowUncurry, geodesicFlow_add]
  congr 1; ring

/-! ### The geodesic flow on `SM` -/

/-- The **geodesic flow** `φ_t : SM → SM`, `φ_t(w) = (γ_w(t), γ̇_w(t))` (complete `M`). -/
def UnitTangentBundle.flow (t : ℝ) (w : UnitTangentBundle n M) : UnitTangentBundle n M :=
  ⟨geodesicFlow w.val t, (tnorm_geodesicFlow (E := 𝔼 n) w.proj w.val.2 t).trans w.norm_val⟩

namespace UnitTangentBundle

@[simp] theorem val_flow (t : ℝ) (w : UnitTangentBundle n M) :
    (flow t w).val = geodesicFlow w.val t := rfl

/-- `π(φ_t w) = γ_w(t) = exp_{π w}(t w)`. -/
theorem proj_flow (t : ℝ) (w : UnitTangentBundle n M) : (flow t w).proj = w.geodesic t :=
  (expMap_smul (mem_geodesicDomain_univ (E := 𝔼 n) w.proj w.val.2 t)).symm

theorem flow_zero (w : UnitTangentBundle n M) : flow 0 w = w :=
  Subtype.ext (geodesicFlow_zero w.val)

theorem flow_add (s t : ℝ) (w : UnitTangentBundle n M) : flow t (flow s w) = flow (s + t) w :=
  Subtype.ext (geodesicFlow_add w.val s t)

theorem flow_neg_flow (t : ℝ) (w : UnitTangentBundle n M) : flow (-t) (flow t w) = w := by
  rw [flow_add, add_neg_cancel, flow_zero]

theorem flow_flow_neg (t : ℝ) (w : UnitTangentBundle n M) : flow t (flow (-t) w) = w := by
  rw [flow_add, neg_add_cancel, flow_zero]

/-- `(w, t) ↦ φ_t w` is jointly continuous. -/
theorem continuous_flow_uncurry :
    Continuous (fun x : UnitTangentBundle n M × ℝ ↦ flow x.2 x.1) :=
  (continuous_geodesicFlowUncurry.comp
    ((continuous_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _

theorem continuous_flow (t : ℝ) : Continuous (flow (n := n) (M := M) t) :=
  continuous_flow_uncurry.comp (continuous_id.prodMk continuous_const)

theorem measurable_flow (t : ℝ) : Measurable (flow (n := n) (M := M) t) :=
  (continuous_flow t).measurable

/-- `φ_t` as a homeomorphism of `SM` (inverse `φ_{-t}`). -/
def flowHomeomorph (t : ℝ) : UnitTangentBundle n M ≃ₜ UnitTangentBundle n M where
  toFun := flow t
  invFun := flow (-t)
  left_inv := flow_neg_flow t
  right_inv := flow_flow_neg t
  continuous_toFun := continuous_flow t
  continuous_invFun := continuous_flow (-t)

/-- `(w, t) ↦ γ_w(t)` is continuous. -/
theorem continuous_geodesic_uncurry :
    Continuous (fun x : UnitTangentBundle n M × ℝ ↦ x.1.geodesic x.2) := by
  refine (continuous_proj.comp continuous_flow_uncurry).congr fun x ↦ ?_
  exact proj_flow x.2 x.1

end UnitTangentBundle

end RicciGeometry
