module

public import RicciGeometry.Soul.ScatteringAux
public import RicciGeometry.Soul.NormalBundle
public import IntermediateCurvature.Geometry.NormalNbhd

/-!
# The point tube

For `S = {x}` and an IC normal ball `IsNormalBall (𝔼 n) x r e` with `ε ≤ r`,
`V q := ⟨x, e.symm q⟩` gives `TubeData 0 {x} ε V` (`tubeData_point`). Also: `νS` for a point is
the whole fibre over `x` (`mk_mem_normalBundleSet_point`), and smoothness of the fibre component of a
smooth map into `TM` with constant base point (`contMDiff_fiber_component`).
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
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

variable {x : M}

/-- `T_x {x} = {0}`. -/
theorem eq_zero_of_mem_submanifoldTangent_point {w : 𝔼 n}
    (hw : w ∈ submanifoldTangent (n := n) 0 ({x} : Set M) x) : w = 0 := by
  obtain ⟨U, W, φ, -, w₀, -, -, ξ, hξ⟩ := hw
  have hξ0 : ξ = 0 := Subsingleton.elim ξ 0
  subst hξ0
  exact hξ.symm.trans (map_zero _)

/-- For a point, `νS` is the whole fibre over `x`. -/
theorem mk_mem_normalBundleSet_point (u : 𝔼 n) :
    (⟨x, u⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈ normalBundleSet (n := n) 0 ({x} : Set M) := by
  refine ⟨mem_singleton x, fun w hw ↦ ?_⟩
  have h0 := eq_zero_of_mem_submanifoldTangent_point hw
  subst h0
  exact @inner_zero_left ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ _ _ _

theorem eq_mk_of_proj_eq (z : TangentBundle 𝓘(ℝ, 𝔼 n) M) (hz : z.proj = x) :
    z = ⟨x, id (α := 𝔼 n) z.2⟩ := by
  obtain ⟨y, u⟩ := z
  have hy : y = x := hz
  subst hy
  rfl

/-- The fibre component of a smooth map into `TM` with constant base point is smooth. -/
theorem contMDiff_fiber_component {f : M → TangentBundle 𝓘(ℝ, 𝔼 n) M}
    (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n).tangent ∞ f) (hx : ∀ p, (f p).proj = x) :
    ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ (fun p ↦ id (α := 𝔼 n) (f p).2) := by
  intro p₀
  have h2 := (contMDiffAt_totalSpace_iff.1 (hf p₀)).2
  rw [hx p₀] at h2
  have key : ∀ z : TangentBundle 𝓘(ℝ, 𝔼 n) M, z.proj = x →
      id (α := 𝔼 n) z.2 = (trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) x z).2 := by
    rintro ⟨y, u⟩ rfl
    exact (tangentCoordChange_self (I := 𝓘(ℝ, 𝔼 n)) (mem_extChartAt_source y)).symm
  exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ key (f p) (hx p))

section Point

variable {r : ℝ} {e : OpenPartialHomeomorph (𝔼 n) M}

theorem mem_source_point_iff (he : IsNormalBall (𝔼 n) x r e) {u : 𝔼 n} :
    u ∈ e.source ↔ @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ u < r := by
  rw [he.source_eq]
  have h1 : u ∈ tangentBall (𝔼 n) x r ↔ @dist (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ u 0 < r := Iff.rfl
  rw [h1]
  exact Iff.of_eq (congrArg (· < r) (@dist_zero_right (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ u))

/-- Points of the tube `{d(·, x) < ε}` are `exp_x v` with `v` in the normal ball. -/
theorem exists_point_tube (he : IsNormalBall (𝔼 n) x r e) {ε : ℝ} (hε : 0 < ε) (hεr : ε ≤ r)
    {q : M} (hq : Metric.infEDist q ({x} : Set M) < ENNReal.ofReal ε) :
    ∃ v : 𝔼 n, v ∈ e.source ∧ e v = q ∧ e.symm q = v ∧ q ∈ e.target ∧
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v < ε ∧
      Metric.infEDist q ({x} : Set M) = ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v) := by
  obtain ⟨v, h1, h2, -⟩ := exists_expMap_eq_edist_of_completeSpace (E := 𝔼 n) x q
  have hd : Metric.infEDist q ({x} : Set M) = ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v) := by
    rw [Metric.infEDist_singleton, edist_comm]; exact h2
  rw [hd] at hq
  have hn : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v < ε := (ENNReal.ofReal_lt_ofReal_iff hε).1 hq
  have hv : v ∈ e.source := (mem_source_point_iff he).2 (lt_of_lt_of_le hn hεr)
  have hev : e v = q := (he.eq_expMap v hv).trans h1
  exact ⟨v, hv, hev, by rw [← hev]; exact e.left_inv hv, hev ▸ e.map_source hv, hn, hd⟩

/-- **The point tube** (G-5): tube data for `S = {x}` from an IC normal ball. -/
theorem tubeData_point (he : IsNormalBall (𝔼 n) x r e) {ε : ℝ} (hε : 0 < ε) (hεr : ε ≤ r) :
    TubeData (n := n) 0 ({x} : Set M) ε
      (fun q : M ↦ (⟨x, e.symm q⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) where
  pos := hε
  smoothOn := by
    have hsub : {q : M | Metric.infEDist q ({x} : Set M) < ENNReal.ofReal ε} ⊆ e.target :=
      fun q hq ↦ (exists_point_tube he hε hεr hq).choose_spec.2.2.2.1
    exact (contMDiff_tangentBundle_mk (E := 𝔼 n) (M := M) x).comp_contMDiffOn
      (he.contMDiffOn_symm.mono hsub)
  mem q _ := mk_mem_normalBundleSet_point _
  exp_eq q hq := by
    obtain ⟨v, hv, hev, hsv, -, -, -⟩ := exists_point_tube he hε hεr hq
    show expMap (E := 𝔼 n) x (e.symm q) = q
    rw [hsv, ← he.eq_expMap v hv]; exact hev
  dist_eq q hq := by
    obtain ⟨v, hv, hev, hsv, -, -, hd⟩ := exists_point_tube he hε hεr hq
    show _ = ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ (e.symm q))
    rw [hsv]; exact hd
  left_inv v hv hn := by
    obtain ⟨y, u, rfl⟩ : ∃ (y : M) (u : 𝔼 n), v = ⟨y, u⟩ := ⟨v.proj, v.2, rfl⟩
    have hy : y = x := hv.1
    subst hy
    have hu : u ∈ e.source := (mem_source_point_iff he).2 (lt_of_lt_of_le hn hεr)
    have : e.symm (expMap (E := 𝔼 n) y u) = u := by
      rw [← he.eq_expMap u hu]; exact e.left_inv hu
    exact congrArg (fun z : 𝔼 n ↦ (⟨y, z⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) this

end Point

end RicciGeometry
