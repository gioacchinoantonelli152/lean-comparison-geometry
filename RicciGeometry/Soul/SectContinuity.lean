module

public import RicciGeometry.Soul.ToponogovHinge
public import IntermediateCurvature.Analysis.CurvatureIdentity
public import IntermediateCurvature.Geometry.JacobiCurvature

/-!
# Continuity of the curvature along curves (Gromoll-Meyer support)

For tangent vectors depending continuously on a parameter, the quantities `⟨R(A, B)C, D⟩` and
`⟨A, B⟩` depend continuously on the parameter (the vectors are continuous sections along a
continuous map `γ : X → M`).  Proof: coordinates in the trivialization at one point; the
curvature of the coordinate fields is continuous (`curvVec_eq_curvField` and the continuity of
the Levi-Civita connection on `C²` fields), and the expansion is multilinear in a basis.

* `continuous_inner_curvVec_along` -- `x ↦ ⟨R(A x, B x) C x, D x⟩` is continuous;
* `continuous_inner_along` -- `x ↦ ⟨A x, B x⟩` is continuous.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric VectorField FiberBundle
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

section Cont

set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

theorem continuousAt_inner_curvVec_coordField (x₀ : M) {z : M} (hz : z ∈ (chartAt E x₀).source)
    (a b c d : E) :
    ContinuousAt (fun y : M ↦ ⟪curvVec y (chartCoordField x₀ a y) (chartCoordField x₀ b y)
      (chartCoordField x₀ c y), chartCoordField x₀ d y⟫) z := by
  have hsrc : ∀ᶠ y in 𝓝 z, y ∈ (chartAt E x₀).source := (chartAt E x₀).open_source.mem_nhds hz
  have hX : ∀ y ∈ (chartAt E x₀).source, ∀ a : E,
      CMDiffAt 2 (T% (chartCoordField x₀ a)) y := fun y hy a ↦
    (contMDiffAt_chartCoordField hy a).of_le (by simp)
  have heq : (fun y : M ↦ ⟪curvVec y (chartCoordField x₀ a y) (chartCoordField x₀ b y)
      (chartCoordField x₀ c y), chartCoordField x₀ d y⟫) =ᶠ[𝓝 z]
      fun y ↦ ⟪curvField M (chartCoordField x₀ a) (chartCoordField x₀ b) (chartCoordField x₀ c) y,
        chartCoordField x₀ d y⟫ := by
    filter_upwards [hsrc] with y hy
    rw [curvField_eq_curvVec (hX y hy a) (hX y hy b) (hX y hy c)]
  refine ContinuousAt.congr ?_ heq.symm
  simp only [curvField, inner_sub_left]
  have ha := hX z hz a
  have hb := hX z hz b
  have hc := hX z hz c
  have hd := hX z hz d
  have c1 := (contMDiffAt_inner_two (contMDiffAt_cov_zero (ha.of_le (by norm_num))
    (IsC2.cov hb hc)) (hd.of_le (by norm_num))).continuousAt
  have c2 := (contMDiffAt_inner_two (contMDiffAt_cov_zero (hb.of_le (by norm_num))
    (IsC2.cov ha hc)) (hd.of_le (by norm_num))).continuousAt
  have c3 := (contMDiffAt_inner_two (contMDiffAt_cov_zero (IsC2.bracket ha hb)
    (hc.of_le (by norm_num))) (hd.of_le (by norm_num))).continuousAt
  exact (c1.sub c2).sub c3


theorem continuousAt_finSum {X ι : Type*} [TopologicalSpace X] (s : Finset ι) {f : ι → X → ℝ}
    {x₀ : X} (h : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) x₀ := tendsto_finsetSum s h

theorem expand_inner_trilinear {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype ι] (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V) (L : E →ₗ[ℝ] V) (β : Module.Basis ι ℝ E)
    (a b c d : E) :
    ⟪R (L a) (L b) (L c), L d⟫ = ∑ l, ∑ k, ∑ j, ∑ i,
      β.coord i a * β.coord j b * β.coord k c * β.coord l d *
        ⟪R (L (β i)) (L (β j)) (L (β k)), L (β l)⟫ := by
  have ha := β.sum_repr a
  have hb := β.sum_repr b
  have hc := β.sum_repr c
  have hd := β.sum_repr d
  conv_lhs => rw [← ha, ← hb, ← hc, ← hd]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, Module.Basis.coord_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

theorem continuous_inner_curvVec_along {X : Type*} [TopologicalSpace X] (γ : X → M)
    (A B C D : (x : X) → TangentSpace 𝓘(ℝ, E) (γ x))
    (hA : Continuous fun x ↦ (⟨γ x, A x⟩ : TangentBundle 𝓘(ℝ, E) M))
    (hB : Continuous fun x ↦ (⟨γ x, B x⟩ : TangentBundle 𝓘(ℝ, E) M))
    (hC : Continuous fun x ↦ (⟨γ x, C x⟩ : TangentBundle 𝓘(ℝ, E) M))
    (hD : Continuous fun x ↦ (⟨γ x, D x⟩ : TangentBundle 𝓘(ℝ, E) M)) :
    Continuous fun x ↦ ⟪curvVec (γ x) (A x) (B x) (C x), D x⟫ := by
  rw [continuous_iff_continuousAt]
  intro x₀
  set z₀ : M := γ x₀ with hz₀
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) z₀ with he
  have hγ : Continuous γ := (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E) : M → Type _)).comp hA
  have hbase : ∀ᶠ x in 𝓝 x₀, γ x ∈ e.baseSet :=
    hγ.continuousAt.eventually (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ z₀))
  have hsrc : z₀ ∈ (chartAt E z₀).source := mem_chart_source E z₀
  have hbs : e.baseSet = (chartAt E z₀).source := by
    rw [he]; exact TangentBundle.trivializationAt_baseSet (I := 𝓘(ℝ, E)) z₀
  have hhat : ∀ (A : (x : X) → TangentSpace 𝓘(ℝ, E) (γ x)),
      (Continuous fun x ↦ (⟨γ x, A x⟩ : TangentBundle 𝓘(ℝ, E) M)) →
      ContinuousAt (fun x ↦ (e ⟨γ x, A x⟩).2) x₀ := by
    intro A hA'
    have h1 : ContinuousAt e ⟨γ x₀, A x₀⟩ :=
      e.continuousOn.continuousAt (e.open_source.mem_nhds (e.mem_source.2 (hbs ▸ hsrc)))
    have h2 : ContinuousAt (fun x ↦ e ⟨γ x, A x⟩) x₀ :=
      ContinuousAt.comp (f := fun x ↦ (⟨γ x, A x⟩ : TangentBundle 𝓘(ℝ, E) M)) h1 hA'.continuousAt
    exact continuous_snd.continuousAt.comp h2
  set β := Module.finBasis ℝ E with hβ
  have hcoord : ∀ i, Continuous (β.coord i) := fun i ↦
    (β.coord i).continuous_of_finiteDimensional
  have hrew : ∀ (A : (x : X) → TangentSpace 𝓘(ℝ, E) (γ x)) (x : X), γ x ∈ e.baseSet →
      A x = chartCoordField z₀ (e ⟨γ x, A x⟩).2 (γ x) := by
    intro A x hx
    refine Eq.symm ?_
    exact (e.symm_apply_apply_mk hx (A x))
  have hF : ∀ i j k l, ContinuousAt (fun x ↦ ⟪curvVec (γ x) (chartCoordField z₀ (β i) (γ x))
      (chartCoordField z₀ (β j) (γ x)) (chartCoordField z₀ (β k) (γ x)),
      chartCoordField z₀ (β l) (γ x)⟫) x₀ := fun i j k l ↦
    (continuousAt_inner_curvVec_coordField z₀ hsrc (β i) (β j) (β k) (β l)).comp hγ.continuousAt
  have hΨ : ContinuousAt (fun x ↦ ∑ l, ∑ k, ∑ j, ∑ i,
      β.coord i (e ⟨γ x, A x⟩).2 * β.coord j (e ⟨γ x, B x⟩).2 * β.coord k (e ⟨γ x, C x⟩).2 *
        β.coord l (e ⟨γ x, D x⟩).2 *
        ⟪curvVec (γ x) (chartCoordField z₀ (β i) (γ x))
      (chartCoordField z₀ (β j) (γ x)) (chartCoordField z₀ (β k) (γ x)),
      chartCoordField z₀ (β l) (γ x)⟫) x₀ := by
    refine continuousAt_finSum _ fun l _ ↦ continuousAt_finSum _ fun k _ ↦
      continuousAt_finSum _ fun j _ ↦ continuousAt_finSum _ fun i _ ↦ ?_
    exact ((((((hcoord i).continuousAt.comp (hhat A hA)).mul
      ((hcoord j).continuousAt.comp (hhat B hB))).mul
      ((hcoord k).continuousAt.comp (hhat C hC))).mul
      ((hcoord l).continuousAt.comp (hhat D hD))).mul (hF i j k l))
  refine hΨ.congr ?_
  filter_upwards [hbase] with x hx
  have hsym : ∀ a : E, e.symmL ℝ (γ x) a = chartCoordField z₀ a (γ x) := fun a ↦ e.symmL_apply hx a
  have h := expand_inner_trilinear (E := E) ((curvTensor (γ x)).toFun)
    (e.symmL ℝ (γ x) : E →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) (γ x)) β (e ⟨γ x, A x⟩).2 (e ⟨γ x, B x⟩).2
    (e ⟨γ x, C x⟩).2 (e ⟨γ x, D x⟩).2
  simp only [ContinuousLinearMap.coe_coe, hsym] at h
  rw [← hrew A x hx, ← hrew B x hx, ← hrew C x hx, ← hrew D x hx] at h
  exact h.symm


theorem expand_inner_bilinear {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype ι] (L : E →ₗ[ℝ] V) (β : Module.Basis ι ℝ E) (a b : E) :
    ⟪L a, L b⟫ = ∑ j, ∑ i, β.coord i a * β.coord j b * ⟪L (β i), L (β j)⟫ := by
  have ha := β.sum_repr a
  have hb := β.sum_repr b
  conv_lhs => rw [← ha, ← hb]
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    Module.Basis.coord_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem continuousAt_inner_coordField (x₀ : M) {z : M} (hz : z ∈ (chartAt E x₀).source)
    (a b : E) :
    ContinuousAt (fun y : M ↦ ⟪chartCoordField x₀ a y, chartCoordField x₀ b y⟫) z := by
  have h0 : ∀ a : E, CMDiffAt 0 (T% (chartCoordField x₀ a)) z := fun a ↦
    (contMDiffAt_chartCoordField hz a).of_le (by simp)
  exact (contMDiffAt_inner_two (h0 a) (h0 b)).continuousAt

theorem continuous_inner_along {X : Type*} [TopologicalSpace X] (γ : X → M)
    (A B : (x : X) → TangentSpace 𝓘(ℝ, E) (γ x))
    (hA : Continuous fun x ↦ (⟨γ x, A x⟩ : TangentBundle 𝓘(ℝ, E) M))
    (hB : Continuous fun x ↦ (⟨γ x, B x⟩ : TangentBundle 𝓘(ℝ, E) M)) :
    Continuous fun x ↦ ⟪A x, B x⟫ := by
  rw [continuous_iff_continuousAt]
  intro x₀
  set z₀ : M := γ x₀ with hz₀
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) z₀ with he
  have hγ : Continuous γ := (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E) : M → Type _)).comp hA
  have hbase : ∀ᶠ x in 𝓝 x₀, γ x ∈ e.baseSet :=
    hγ.continuousAt.eventually (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ z₀))
  have hsrc : z₀ ∈ (chartAt E z₀).source := mem_chart_source E z₀
  have hbs : e.baseSet = (chartAt E z₀).source := by
    rw [he]; exact TangentBundle.trivializationAt_baseSet (I := 𝓘(ℝ, E)) z₀
  have hhat : ∀ (A : (x : X) → TangentSpace 𝓘(ℝ, E) (γ x)),
      (Continuous fun x ↦ (⟨γ x, A x⟩ : TangentBundle 𝓘(ℝ, E) M)) →
      ContinuousAt (fun x ↦ (e ⟨γ x, A x⟩).2) x₀ := by
    intro A hA'
    have h1 : ContinuousAt e ⟨γ x₀, A x₀⟩ :=
      e.continuousOn.continuousAt (e.open_source.mem_nhds (e.mem_source.2 (hbs ▸ hsrc)))
    have h2 : ContinuousAt (fun x ↦ e ⟨γ x, A x⟩) x₀ :=
      ContinuousAt.comp (f := fun x ↦ (⟨γ x, A x⟩ : TangentBundle 𝓘(ℝ, E) M)) h1 hA'.continuousAt
    exact continuous_snd.continuousAt.comp h2
  set β := Module.finBasis ℝ E with hβ
  have hcoord : ∀ i, Continuous (β.coord i) := fun i ↦
    (β.coord i).continuous_of_finiteDimensional
  have hrew : ∀ (A : (x : X) → TangentSpace 𝓘(ℝ, E) (γ x)) (x : X), γ x ∈ e.baseSet →
      A x = chartCoordField z₀ (e ⟨γ x, A x⟩).2 (γ x) := by
    intro A x hx
    refine Eq.symm ?_
    exact (e.symm_apply_apply_mk hx (A x))
  have hF : ∀ i j, ContinuousAt (fun x ↦ ⟪chartCoordField z₀ (β i) (γ x),
      chartCoordField z₀ (β j) (γ x)⟫) x₀ := fun i j ↦
    (continuousAt_inner_coordField z₀ hsrc (β i) (β j)).comp hγ.continuousAt
  have hΨ : ContinuousAt (fun x ↦ ∑ j, ∑ i,
      β.coord i (e ⟨γ x, A x⟩).2 * β.coord j (e ⟨γ x, B x⟩).2 *
        ⟪chartCoordField z₀ (β i) (γ x), chartCoordField z₀ (β j) (γ x)⟫) x₀ := by
    refine continuousAt_finSum _ fun j _ ↦ continuousAt_finSum _ fun i _ ↦ ?_
    exact (((hcoord i).continuousAt.comp (hhat A hA)).mul
      ((hcoord j).continuousAt.comp (hhat B hB))).mul (hF i j)
  refine hΨ.congr ?_
  filter_upwards [hbase] with x hx
  have hsym : ∀ a : E, e.symmL ℝ (γ x) a = chartCoordField z₀ a (γ x) := fun a ↦ e.symmL_apply hx a
  have h := expand_inner_bilinear (E := E)
    (e.symmL ℝ (γ x) : E →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) (γ x)) β (e ⟨γ x, A x⟩).2 (e ⟨γ x, B x⟩).2
  simp only [ContinuousLinearMap.coe_coe, hsym] at h
  rw [← hrew A x hx, ← hrew B x hx] at h
  exact h.symm

end Cont

end RicciGeometry
