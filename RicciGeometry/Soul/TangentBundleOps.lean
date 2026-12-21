module

public import IntermediateCurvature.Geometry.ChartMetric
public import IntermediateCurvature.Geometry.Gauss
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# Utilities on the tangent bundle `TM`

* `tangentSMul` -- the fibrewise scalar action `(c, v) ↦ ⟨π v, c • v⟩`, jointly smooth
  (`contMDiff_tangentSMul`);
* `contMDiff_norm_sq_tangent`, `continuous_norm_tangent` -- `v ↦ ‖v‖²_g` is smooth on `TM`;
* `exists_norm_coord_le` -- locally uniform comparison of a tangent trivialization with the
  Riemannian norm;
* `tendsto_tangent_zero_iff` -- `v_i → 0_x` iff `π v_i → x` and `‖v_i‖ → 0`;
* `isCompact_tangent_norm_le` -- `{v | π v ∈ K, ‖v‖ ≤ r}` is compact for compact `K`.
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

/-- The fibrewise scalar action on `TM`. -/
def tangentSMul (c : ℝ) (v : TangentBundle 𝓘(ℝ, 𝔼 n) M) : TangentBundle 𝓘(ℝ, 𝔼 n) M :=
  ⟨v.proj, c • v.2⟩

@[simp] theorem tangentSMul_proj (c : ℝ) (v : TangentBundle 𝓘(ℝ, 𝔼 n) M) :
    (tangentSMul c v).proj = v.proj := rfl

@[simp] theorem tangentSMul_snd (c : ℝ) (v : TangentBundle 𝓘(ℝ, 𝔼 n) M) :
    (tangentSMul c v).2 = c • v.2 := rfl

/-- The scalar action `ℝ × TM → TM` is `C^∞`. -/
theorem contMDiff_tangentSMul :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n).tangent) 𝓘(ℝ, 𝔼 n).tangent ∞
      (fun p : ℝ × TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ tangentSMul p.1 p.2) := by
  intro q
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨?_, ?_⟩
  · exact ((contMDiff_proj (TangentSpace 𝓘(ℝ, 𝔼 n)) (IB := 𝓘(ℝ, 𝔼 n)) (F := 𝔼 n)).comp
      contMDiff_snd) q
  · set e := trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) q.2.proj with he
    have hid : ContMDiffAt 𝓘(ℝ, 𝔼 n).tangent (𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)) ∞
        (id : TangentBundle 𝓘(ℝ, 𝔼 n) M → TangentBundle 𝓘(ℝ, 𝔼 n) M) q.2 := contMDiffAt_id
    have h2 := (contMDiffAt_totalSpace_iff.1 hid).2
    have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n).tangent) 𝓘(ℝ, 𝔼 n) ∞
        (fun p : ℝ × TangentBundle 𝓘(ℝ, 𝔼 n) M ↦
          p.1 • (e p.2).2) q :=
      contMDiffAt_fst.smul (h2.comp q contMDiffAt_snd)
    refine h3.congr_of_eventuallyEq ?_
    have hb : q.2.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
    have hopen : IsOpen {p : ℝ × TangentBundle 𝓘(ℝ, 𝔼 n) M | p.2.proj ∈ e.baseSet} :=
      e.open_baseSet.preimage
        ((FiberBundle.continuous_proj (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n))).comp continuous_snd)
    filter_upwards [hopen.mem_nhds hb] with p hp
    exact ((e.linear ℝ hp).map_smul p.1 p.2.2)

section Riem

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- `v ↦ ‖v‖²_g` is smooth on `TM`. -/
theorem contMDiff_norm_sq_tangent :
    ContMDiff 𝓘(ℝ, 𝔼 n).tangent 𝓘(ℝ, ℝ) ∞
      (fun v : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦
        @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 ^ 2) := by
  have hid : ContMDiff 𝓘(ℝ, 𝔼 n).tangent (𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)) ∞
      (fun v : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ (⟨v.proj, v.2⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) :=
    contMDiff_id
  have h := ContMDiff.inner_bundle (IM := 𝓘(ℝ, 𝔼 n).tangent)
    (b := fun v : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ v.proj)
    (v := fun v : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ v.2)
    (w := fun v : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ v.2) hid hid
  refine h.congr fun v ↦ ?_
  exact (real_inner_self_eq_norm_sq (v.2 : TangentSpace 𝓘(ℝ, 𝔼 n) v.proj)).symm

/-- `v ↦ ‖v‖_g` is continuous on `TM`. -/
theorem continuous_norm_tangent :
    Continuous (fun v : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2) := by
  have h := (contMDiff_norm_sq_tangent (n := n) (M := M)).continuous
  have := h.sqrt
  refine this.congr fun v ↦ ?_
  exact Real.sqrt_sq (norm_nonneg _)

local instance instNACGBilinOps : NormedAddCommGroup ((𝔼 n) →L[ℝ] (𝔼 n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- Locally uniform comparison of the tangent trivialization at `x₀` with the Riemannian norm. -/
theorem exists_norm_coord_le (x₀ : M) :
    ∃ c : ℝ, 0 < c ∧ ∃ W ∈ 𝓝 x₀, W ⊆ (chartAt (𝔼 n) x₀).source ∧
      ∀ v : TangentBundle 𝓘(ℝ, 𝔼 n) M, v.proj ∈ W →
        ‖(trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) x₀ v).2‖ ≤
          c * @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 := by
  set y₀ := extChartAt 𝓘(ℝ, 𝔼 n) x₀ x₀ with hy₀
  have hy₀t : y₀ ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := mem_extChartAt_target x₀
  -- a lower bound at the centre
  have hm : ∃ m : ℝ, 0 < m ∧ ∀ u : 𝔼 n, m * ‖u‖ ^ 2 ≤ chartMetric x₀ y₀ u u := by
    rcases subsingleton_or_nontrivial (𝔼 n) with hs | hnt
    · refine ⟨1, one_pos, fun u ↦ ?_⟩
      have : u = 0 := Subsingleton.elim _ _
      simp [this]
    · have hcont : Continuous (fun u : 𝔼 n ↦ chartMetric x₀ y₀ u u) :=
        (chartMetric x₀ y₀).continuous.clm_apply continuous_id
      obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : 𝔼 n) 1).exists_isMinOn
        (NormedSpace.sphere_nonempty.2 zero_le_one) hcont.continuousOn
      have hu₀ne : u₀ ≠ 0 := by
        intro h; rw [h] at hu₀; simp at hu₀
      refine ⟨chartMetric x₀ y₀ u₀ u₀, chartMetric_self_pos hy₀t hu₀ne, fun u ↦ ?_⟩
      by_cases hu : u = 0
      · simp [hu]
      · have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
        set u' : 𝔼 n := ‖u‖⁻¹ • u with hu'
        have hu'n : u' ∈ sphere (0 : 𝔼 n) 1 := by
          rw [mem_sphere_zero_iff_norm, hu', norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ hn]
        have h1 := isMinOn_iff.1 hmin u' hu'n
        have hu2 : u = ‖u‖ • u' := by
          rw [hu', smul_smul, mul_inv_cancel₀ hn, one_smul]
        calc chartMetric x₀ y₀ u₀ u₀ * ‖u‖ ^ 2
            ≤ chartMetric x₀ y₀ u' u' * ‖u‖ ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          _ = chartMetric x₀ y₀ u u := by
              conv_rhs => rw [hu2]
              simp only [map_smul, smul_apply, smul_eq_mul]
              ring
  obtain ⟨m, hm0, hmle⟩ := hm
  -- perturbation near the centre
  have hcont : ContinuousAt (chartMetric x₀) y₀ :=
    (contDiffAt_chartMetric hy₀t).continuousAt
  have hev : ∀ᶠ y in 𝓝 y₀, y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target ∧
      dist (chartMetric x₀ y) (chartMetric x₀ y₀) < m / 2 :=
    Filter.Eventually.and
      (show ∀ᶠ y in 𝓝 y₀, y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target from
        (isOpen_extChartAt_target x₀).mem_nhds hy₀t)
      (hcont.eventually (Metric.ball_mem_nhds _ (by positivity)))
  have hlow : ∀ y, dist (chartMetric x₀ y) (chartMetric x₀ y₀) < m / 2 →
      ∀ u : 𝔼 n, (m / 2) * ‖u‖ ^ 2 ≤ chartMetric x₀ y u u := by
    intro y hy u
    have h1 : |chartMetric x₀ y u u - chartMetric x₀ y₀ u u| ≤
        ‖chartMetric x₀ y - chartMetric x₀ y₀‖ * ‖u‖ * ‖u‖ := by
      have := (chartMetric x₀ y - chartMetric x₀ y₀).le_opNorm₂ u u
      simpa using this
    rw [dist_eq_norm] at hy
    have h2 : ‖chartMetric x₀ y - chartMetric x₀ y₀‖ * ‖u‖ * ‖u‖ ≤ (m / 2) * ‖u‖ ^ 2 := by
      have : ‖chartMetric x₀ y - chartMetric x₀ y₀‖ * ‖u‖ * ‖u‖ =
          ‖chartMetric x₀ y - chartMetric x₀ y₀‖ * ‖u‖ ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hy.le (sq_nonneg _)
    have := (abs_le.1 (h1.trans h2)).1
    nlinarith [hmle u]
  set c : ℝ := Real.sqrt (2 / m) with hc
  have hcpos : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hW : (extChartAt 𝓘(ℝ, 𝔼 n) x₀ ⁻¹' {y | y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target ∧
      dist (chartMetric x₀ y) (chartMetric x₀ y₀) < m / 2}) ∩ (chartAt (𝔼 n) x₀).source ∈
      𝓝 x₀ :=
    Filter.inter_mem ((continuousAt_extChartAt x₀).preimage_mem_nhds hev)
      ((chartAt (𝔼 n) x₀).open_source.mem_nhds (mem_chart_source _ _))
  refine ⟨c, hcpos, _, hW, inter_subset_right, fun v hv ↦ ?_⟩
  have hz : v.proj ∈ (chartAt (𝔼 n) x₀).source := hv.2
  have hy := hv.1.2
  have hinner := inner_eq_chartMetric (E := 𝔼 n) hz v.2 v.2
  have hnorm : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 ^ 2 =
      chartMetric x₀ (extChartAt 𝓘(ℝ, 𝔼 n) x₀ v.proj)
        (tangentCoordChange 𝓘(ℝ, 𝔼 n) v.proj x₀ v.proj v.2)
        (tangentCoordChange 𝓘(ℝ, 𝔼 n) v.proj x₀ v.proj v.2) := by
    rw [← hinner]; exact (real_inner_self_eq_norm_sq _).symm
  have hcoord : (trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) x₀ v).2 =
      tangentCoordChange 𝓘(ℝ, 𝔼 n) v.proj x₀ v.proj v.2 := rfl
  rw [hcoord]
  have hl := hlow _ hy (tangentCoordChange 𝓘(ℝ, 𝔼 n) v.proj x₀ v.proj v.2)
  rw [← hnorm] at hl
  have hsq : ‖tangentCoordChange 𝓘(ℝ, 𝔼 n) v.proj x₀ v.proj v.2‖ ^ 2 ≤
      (c * @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2) ^ 2 := by
    rw [mul_pow, hc, Real.sq_sqrt (by positivity)]
    have : (m / 2) * ‖tangentCoordChange 𝓘(ℝ, 𝔼 n) v.proj x₀ v.proj v.2‖ ^ 2 ≤
        @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 ^ 2 := hl
    field_simp
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- `v_i → 0_x` iff `π v_i → x` and `‖v_i‖ → 0`. -/
theorem tendsto_tangent_zero_iff {α : Type*} {l : Filter α}
    {f : α → TangentBundle 𝓘(ℝ, 𝔼 n) M} {x : M} :
    Tendsto f l (𝓝 (⟨x, (0 : TangentSpace 𝓘(ℝ, 𝔼 n) x)⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) ↔
      Tendsto (fun i ↦ (f i).proj) l (𝓝 x) ∧
        Tendsto (fun i ↦ @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (f i).proj) _ (f i).2) l (𝓝 0) := by
  constructor
  · intro h
    refine ⟨((FiberBundle.continuous_proj (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n))).tendsto _).comp h, ?_⟩
    have := ((continuous_norm_tangent (n := n) (M := M)).tendsto _).comp h
    simpa [Function.comp_def] using this
  · rintro ⟨h1, h2⟩
    set e := trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) x with he
    have hb : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
    have hz : (⟨x, (0 : TangentSpace 𝓘(ℝ, 𝔼 n) x)⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈ e.source :=
      e.mem_source.2 hb
    rw [e.tendsto_nhds_iff hz]
    refine ⟨h1, ?_⟩
    have h0 : (e ⟨x, (0 : TangentSpace 𝓘(ℝ, 𝔼 n) x)⟩).2 = 0 :=
      (e.linear ℝ hb).map_zero
    rw [h0]
    obtain ⟨c, hc, W, hW, -, hbound⟩ := exists_norm_coord_le (n := n) x
    refine squeeze_zero_norm' ?_ (by simpa using h2.const_mul c)
    filter_upwards [h1.eventually hW] with i hi
    simpa [he] using hbound (f i) hi

/-- `{v | π v ∈ K, ‖v‖ ≤ r}` is compact for compact `K`. -/
theorem isCompact_tangent_norm_le {K : Set M} (hK : IsCompact K) (r : ℝ) :
    IsCompact {v : TangentBundle 𝓘(ℝ, 𝔼 n) M | v.proj ∈ K ∧
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 ≤ r} := by
  -- the case of a compact set inside one good neighbourhood
  have hloc : ∀ (x : M) (c : ℝ) (W : Set M), 0 < c → W ⊆ (chartAt (𝔼 n) x).source →
      (∀ v : TangentBundle 𝓘(ℝ, 𝔼 n) M, v.proj ∈ W →
        ‖(trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) x v).2‖ ≤
          c * @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2) →
      ∀ K' : Set M, IsCompact K' → K' ⊆ W →
      IsCompact {v : TangentBundle 𝓘(ℝ, 𝔼 n) M | v.proj ∈ K' ∧
        @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 ≤ r} := by
    intro x c W hc hWs hbd K' hK' hK'W
    set e := trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) x with he
    have hclosed : IsClosed {v : TangentBundle 𝓘(ℝ, 𝔼 n) M | v.proj ∈ K' ∧
        @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 ≤ r} :=
      (hK'.isClosed.preimage (FiberBundle.continuous_proj (𝔼 n)
        (TangentSpace 𝓘(ℝ, 𝔼 n)))).inter
        (isClosed_le continuous_norm_tangent continuous_const)
    have hP : IsCompact (K' ×ˢ closedBall (0 : 𝔼 n) (c * r)) :=
      hK'.prod (isCompact_closedBall _ _)
    have hbase : ∀ b ∈ K', b ∈ e.baseSet := fun b hb ↦ hWs (hK'W hb)
    have himg : IsCompact (e.toOpenPartialHomeomorph.symm '' (K' ×ˢ closedBall (0 : 𝔼 n) (c * r))) := by
      refine hP.image_of_continuousOn (e.toOpenPartialHomeomorph.continuousOn_symm.mono ?_)
      rintro ⟨b, w⟩ ⟨hb, -⟩
      exact e.mem_target.2 (hbase b hb)
    refine himg.of_isClosed_subset hclosed ?_
    rintro v ⟨hv1, hv2⟩
    have hvs : v ∈ e.source := e.mem_source.2 (hbase _ hv1)
    refine ⟨e v, ⟨?_, ?_⟩, by rw [← e.coe_coe]; exact e.toOpenPartialHomeomorph.left_inv hvs⟩
    · rw [e.coe_fst hvs]; exact hv1
    · rw [mem_closedBall_zero_iff]
      exact (hbd v (hK'W hv1)).trans (mul_le_mul_of_nonneg_left hv2 hc.le)
  -- finite cover of `K`
  have hex : ∀ x : M, ∃ c : ℝ, 0 < c ∧ ∃ W ∈ 𝓝 x, W ⊆ (chartAt (𝔼 n) x).source ∧
      ∀ v : TangentBundle 𝓘(ℝ, 𝔼 n) M, v.proj ∈ W →
        ‖(trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) x v).2‖ ≤
          c * @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 := exists_norm_coord_le
  choose c hc W hW hWs hbd using hex
  obtain ⟨t, -, hKt⟩ := hK.elim_nhds_subcover (fun x ↦ interior (W x))
    (fun x _ ↦ interior_mem_nhds.2 (hW x))
  obtain ⟨K', hK'c, hK'sub, hKeq⟩ := hK.finite_compact_cover t (fun x ↦ interior (W x))
    (fun x _ ↦ isOpen_interior) hKt
  have : {v : TangentBundle 𝓘(ℝ, 𝔼 n) M | v.proj ∈ K ∧
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 ≤ r} =
      ⋃ x ∈ t, {v : TangentBundle 𝓘(ℝ, 𝔼 n) M | v.proj ∈ K' x ∧
        @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 ≤ r} := by
    ext v
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨h1, h2⟩
      rw [hKeq] at h1
      obtain ⟨x, hx, hxv⟩ := mem_iUnion₂.1 h1
      exact ⟨x, hx, hxv, h2⟩
    · rintro ⟨x, hx, h1, h2⟩
      refine ⟨?_, h2⟩
      rw [hKeq]; exact mem_iUnion₂.2 ⟨x, hx, h1⟩
  rw [this]
  exact t.isCompact_biUnion fun x _ ↦
    hloc x (c x) (W x) (hc x) (hWs x) (hbd x) (K' x) (hK'c x)
      ((hK'sub x).trans interior_subset)

end Riem

end RicciGeometry
