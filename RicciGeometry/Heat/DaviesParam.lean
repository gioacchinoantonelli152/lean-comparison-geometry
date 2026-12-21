module

public import RicciGeometry.Heat.HeatKernelBasic
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Smooth parametric integrals over a compact subset of a manifold

For `F : P → M → V` (`P`, `V` normed spaces, `M` a manifold modelled on `𝔼 n`), `SmoothFamily U F` says
that `F` is `C^∞` jointly in the parameter `p ∈ U` (open) and in the chart coordinate of the point
`z ∈ M` (read in `extChartAt z₀` for every `z₀`).  Then, for a set `A ⊆ k` of finite measure with `k`
compact:

* `SmoothFamily.contDiffOn_slice`, `SmoothFamily.continuousOn`, `SmoothFamily.fderiv`: slices are
  smooth, `F` is jointly continuous, and the family of parameter derivatives is again a smooth family;
* `SmoothFamily.hasFDerivAt_integral`: differentiation under the integral sign;
* `SmoothFamily.contDiffOn_integral`: `p ↦ ∫_A F p z dμ(z)` is `C^∞` on `U`.
-/

@[expose] public section

noncomputable section

open Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

section Generic

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `F` is a smooth family on the open parameter set `U`: jointly `C^∞` in the parameter and in
the chart coordinate of the point of `M`, in every preferred chart. -/
def SmoothFamily (n : ℕ) {M : Type u} [TopologicalSpace M] [ChartedSpace (𝔼 n) M]
    [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (U : Set P) (F : P → M → V) : Prop :=
  ∀ z₀ : M, ContDiffOn ℝ ∞
    (fun q : P × 𝔼 n ↦ F q.1 ((extChartAt 𝓘(ℝ, 𝔼 n) z₀).symm q.2))
    (U ×ˢ (extChartAt 𝓘(ℝ, 𝔼 n) z₀).target)

theorem SmoothFamily.contDiffOn_slice {U : Set P} {F : P → M → V} (hF : SmoothFamily n U F)
    (z : M) : ContDiffOn ℝ ∞ (fun p ↦ F p z) U := by
  have h := (hF z).comp (contDiffOn_id.prodMk (contDiffOn_const (c := extChartAt 𝓘(ℝ, 𝔼 n) z z)))
    (fun p hp ↦ ⟨hp, mem_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) z⟩)
  refine h.congr fun p _ ↦ ?_
  simp only [comp_apply, id_eq]
  rw [(extChartAt 𝓘(ℝ, 𝔼 n) z).left_inv (mem_extChartAt_source (I := 𝓘(ℝ, 𝔼 n)) z)]

theorem SmoothFamily.continuousOn {U : Set P} {F : P → M → V} (hF : SmoothFamily n U F) :
    ContinuousOn (fun q : P × M ↦ F q.1 q.2) (U ×ˢ univ) := by
  rintro ⟨p, z⟩ ⟨hp, -⟩
  set e := extChartAt 𝓘(ℝ, 𝔼 n) z with he
  have hG : ContinuousWithinAt (fun q : P × 𝔼 n ↦ F q.1 (e.symm q.2)) (U ×ˢ e.target) (p, e z) :=
    (hF z).continuousOn _ ⟨hp, mem_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) z⟩
  have hΦ : ContinuousAt (fun q : P × M ↦ (q.1, e q.2)) (p, z) :=
    continuousAt_fst.prodMk ((continuousAt_extChartAt (I := 𝓘(ℝ, 𝔼 n)) z).comp continuousAt_snd)
  have hmaps : MapsTo (fun q : P × M ↦ (q.1, e q.2)) (U ×ˢ e.source) (U ×ˢ e.target) :=
    fun q hq ↦ ⟨hq.1, e.map_source hq.2⟩
  have hc := ContinuousWithinAt.comp_of_eq (f := fun q : P × M ↦ (q.1, e q.2)) hG
    hΦ.continuousWithinAt hmaps rfl
  have hmem : U ×ˢ e.source ∈ 𝓝[U ×ˢ univ] (p, z) := by
    refine mem_nhdsWithin.2 ⟨univ ×ˢ e.source, isOpen_univ.prod (isOpen_extChartAt_source z),
      ⟨trivial, mem_extChartAt_source (I := 𝓘(ℝ, 𝔼 n)) z⟩, ?_⟩
    rintro q ⟨⟨-, h2⟩, h1, -⟩
    exact ⟨h1, h2⟩
  refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hmem
  refine hc.congr (fun q hq ↦ ?_) ?_
  · simp only [comp_apply]
    rw [e.left_inv hq.2]
  · simp only [comp_apply]
    rw [e.left_inv (mem_extChartAt_source (I := 𝓘(ℝ, 𝔼 n)) z)]

/-- The family of parameter derivatives of a smooth family is again a smooth family. -/
theorem SmoothFamily.fderivFamily {U : Set P} (hU : IsOpen U) {F : P → M → V} (hF : SmoothFamily n U F) :
    SmoothFamily n U (fun p z ↦ fderiv ℝ (fun p' ↦ F p' z) p) := by
  intro z₀
  have h : ContDiffOn ℝ ((∞ : ℕ∞ω) + 1)
      (Function.uncurry fun (x : P) (b : 𝔼 n) ↦ F x ((extChartAt 𝓘(ℝ, 𝔼 n) z₀).symm b))
      (U ×ˢ (extChartAt 𝓘(ℝ, 𝔼 n) z₀).target) := by
    exact (hF z₀).of_le (by simp)
  exact h.fderiv_left hU

end Generic

section Integral

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] {μ : Measure M}

theorem SmoothFamily.hasFDerivAt_integral {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set P} (hU : IsOpen U) {F : P → M → V} (hF : SmoothFamily n U F) {A k : Set M}
    (hk : IsCompact k) (hAk : A ⊆ k) (hA : μ A ≠ ⊤) {p₀ : P} (hp₀ : p₀ ∈ U) :
    HasFDerivAt (fun p ↦ ∫ z in A, F p z ∂μ)
      (∫ z in A, fderiv ℝ (fun p' ↦ F p' z) p₀ ∂μ) p₀ := by
  refine hasFDerivAt_integral_of_continuousOn_fderiv_of_t2Space (𝕜 := ℝ) (hU.mem_nhds hp₀) hk hA hAk
    (hF.continuousOn.mono (prod_mono_right (subset_univ k))) (fun a _ ↦
      (SmoothFamily.contDiffOn_slice hF a).differentiableOn (by simp)) ?_
  exact (SmoothFamily.fderivFamily hU hF).continuousOn.mono (prod_mono_right (subset_univ k))

theorem SmoothFamily.contDiffOn_integral_nat {U : Set P} (hU : IsOpen U) {A k : Set M} (hk : IsCompact k)
    (hAk : A ⊆ k) (hA : μ A ≠ ⊤) (m : ℕ) :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : P → M → V}, SmoothFamily n U F →
      ContDiffOn ℝ m (fun p ↦ ∫ z in A, F p z ∂μ) U := by
  induction m with
  | zero =>
    intro V _ _ F hF
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun p hp ↦ (SmoothFamily.hasFDerivAt_integral hU hF hk hAk hA hp).continuousAt.continuousWithinAt
  | succ m ih =>
    intro V _ _ F hF
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun p hp ↦ (SmoothFamily.hasFDerivAt_integral hU hF hk hAk hA hp).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    refine (ih (SmoothFamily.fderivFamily hU hF)).congr fun p hp ↦ ?_
    exact (SmoothFamily.hasFDerivAt_integral hU hF hk hAk hA hp).fderiv

/-- **Smoothness of parametric integrals over a compact set**: if `F` is a smooth family on the open
set `U` and `A ⊆ k` has finite measure with `k` compact, then `p ↦ ∫_A F p z dμ(z)` is `C^∞` on `U`. -/
theorem SmoothFamily.contDiffOn_integral {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set P} (hU : IsOpen U) {F : P → M → V} (hF : SmoothFamily n U F) {A k : Set M}
    (hk : IsCompact k) (hAk : A ⊆ k) (hA : μ A ≠ ⊤) :
    ContDiffOn ℝ ∞ (fun p ↦ ∫ z in A, F p z ∂μ) U :=
  contDiffOn_infty.2 fun m ↦ SmoothFamily.contDiffOn_integral_nat hU hk hAk hA m hF

end Integral

end RicciGeometry
