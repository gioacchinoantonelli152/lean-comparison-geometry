module

public import RicciGeometry.Liouville.Measure

/-!
# The Liouville measure on the tangent bundle and the cone formula

Part of the proof of Lemma 17.4: the measure
`m = ∫ Leb_{g_q} dμ(q)` on `TM` (`Leb_{g_q}` the Lebesgue measure of the inner product space
`(T_qM, g_q)`, Mathlib's `volume` of a finite-dimensional inner product space), and its relation
to the Liouville measure `λ` on `SM`: `λ(A) = ω⁻¹ m(cone A)` (`ω = Leb(B^n)`).

* `haar_apply_eq_mul_div`: `μ(A) = μ(B) ν(A) / ν(B)` for Haar measures `μ, ν` (`B` the unit ball);
* `fibreVolume_ball`: `Leb_{g_q}(B(0,1)) = ω_n := Leb(B^n)`;
* `tangentKernel q`, `measurable_tangentKernel`, `tangentMeasure n μ` (`m`),
  `tangentMeasure_apply`;
* **`liouvilleMeasure_eq_cone`**: `λ(A) = ω_n⁻¹ · m(cone A)` for measurable `A ⊆ SM`, `n ≥ 1`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Measure Bundle Manifold
open scoped ENNReal Manifold ContDiff Topology Pointwise

namespace RicciGeometry

open scoped Liouville

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Two Haar measures are proportional: `μ(A) = μ(B) · ν(A) / ν(B)`, `B` the unit ball. -/
theorem haar_apply_eq_mul_div {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (μ ν : Measure V) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] (A : Set V) :
    μ A = μ (ball 0 1) * ν A / ν (ball 0 1) := by
  have h := isAddLeftInvariant_eq_smul μ ν
  have h0 : ν (ball 0 1) ≠ 0 := (measure_ball_pos ν 0 one_pos).ne'
  have ht : ν (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  conv_lhs => rw [h]
  conv_rhs => rw [h]
  rw [smul_apply, smul_apply, nnreal_smul_coe_apply, nnreal_smul_coe_apply, mul_assoc,
    mul_comm (ν (ball 0 1)), ← mul_assoc, mul_div_assoc, ENNReal.div_self h0 ht, mul_one]

variable (n) in
/-- `ω_n`, the Lebesgue measure of the unit ball of `𝔼 n`. -/
def unitBallMeasureE : ℝ≥0∞ := volume (ball (0 : 𝔼 n) 1)

theorem unitBallMeasureE_ne_zero {n : ℕ} : unitBallMeasureE n ≠ 0 := (measure_ball_pos _ _ one_pos).ne'

theorem unitBallMeasureE_ne_top {n : ℕ} : unitBallMeasureE n ≠ ⊤ := measure_ball_lt_top.ne

section Fibre

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (𝔼 n) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

variable (n) in
/-- The Lebesgue measure `Leb_{g_q}` of the inner product space `(T_qM, g_q)`. -/
def fibreVolume (q : M) : Measure (TangentSpace 𝓘(ℝ, 𝔼 n) q) := volume

instance (q : M) : (fibreVolume n q).IsAddHaarMeasure := by
  unfold fibreVolume; infer_instance

/-- `Leb_{g_q}(B(0,1)) = ω_n`. -/
theorem fibreVolume_ball (q : M) : fibreVolume n q (ball 0 1) = unitBallMeasureE n := by
  obtain ⟨L⟩ := exists_linearIsometryEquiv_tangentSpace (n := n) q
  have h := L.measurePreserving.measure_preimage (s := ball (0 : TangentSpace 𝓘(ℝ, 𝔼 n) q) 1)
    measurableSet_ball.nullMeasurableSet
  rw [LinearIsometryEquiv.preimage_ball, map_zero] at h
  exact h.symm

end Fibre

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

variable (n) in
/-- The fibre Lebesgue measure `Leb_{g_q}` as a measure on `TM`. -/
def tangentKernel (q : M) : Measure (TangentBundle 𝓘(ℝ, 𝔼 n) M) :=
  (fibreVolume n q).map (TotalSpace.mk q)

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem tangentKernel_apply {A : Set (TangentBundle 𝓘(ℝ, 𝔼 n) M)} (hA : MeasurableSet A)
    (q : M) :
    tangentKernel n q A =
      fibreVolume n q {v : TangentSpace 𝓘(ℝ, 𝔼 n) q | (⟨q, v⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈ A} :=
  map_apply (FiberBundle.continuous_totalSpaceMk (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) q).measurable hA

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- Slice formula for `Leb_{g_q}` in a trivialization. -/
theorem tangentKernel_apply_eq_slice (hn : n ≠ 0) {A : Set (TangentBundle 𝓘(ℝ, 𝔼 n) M)}
    (hA : MeasurableSet A) (q₀ : M) {q : M}
    (hq : q ∈ (trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) q₀).baseSet) :
    tangentKernel n q A =
      unitBallMeasureE n *
        volume (Prod.mk q ⁻¹' ((trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) q₀).target ∩
          (trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) q₀).toOpenPartialHomeomorph.symm ⁻¹'
            A)) /
        volume (Prod.mk q ⁻¹' ((trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) q₀).target ∩
          (trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) q₀).toOpenPartialHomeomorph.symm ⁻¹'
            unitBallSet n M)) := by
  have := nontrivial_tangentSpace hn q
  set L := (trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) q₀).continuousLinearEquivAt ℝ q hq
  have : ((volume : Measure (𝔼 n)).map L.symm).IsAddHaarMeasure :=
    L.symm.isAddHaarMeasure_map _
  have hE : MeasurableEmbedding L.symm := L.symm.toHomeomorph.measurableEmbedding
  rw [tangentKernel_apply hA, haar_apply_eq_mul_div (fibreVolume n q)
    ((volume : Measure (𝔼 n)).map L.symm), fibreVolume_ball, hE.map_apply, hE.map_apply,
    show ball (0 : TangentSpace 𝓘(ℝ, 𝔼 n) q) 1 =
      {v | (⟨q, v⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈ unitBallSet n M} from by
        ext v; simp [unitBallSet],
    preimage_symm_slice, preimage_symm_slice]

/-- **Measurability of the kernel** `q ↦ Leb_{g_q}` (second countable `M`). -/
theorem measurable_tangentKernel [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] :
    Measurable (tangentKernel n : M → Measure (TangentBundle 𝓘(ℝ, 𝔼 n) M)) := by
  rcases eq_or_ne n 0 with hn | hn
  · -- `n = 0`: every fibre is a point, `Leb_{g_q} = δ_0`, and `q ↦ δ_{(q, 0)}` is measurable
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    have hsub : ∀ q : M, Subsingleton (TangentSpace 𝓘(ℝ, 𝔼 n) q) := fun q ↦
      Module.finrank_zero_iff.1 ((finrank_tangentSpace q).trans hn)
    have hconst : ∀ q : M, fibreVolume n q univ = unitBallMeasureE n := fun q ↦ by
      rw [← fibreVolume_ball q]
      congr 1
      ext v
      simp [Subsingleton.elim v 0]
    set S : Set M := (fun q : M ↦ (⟨q, 0⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) ⁻¹' A with hS
    have hval : (fun q ↦ tangentKernel n q A) = S.indicator (fun _ ↦ unitBallMeasureE n) := by
      funext q
      rw [tangentKernel_apply hA]
      by_cases hq : q ∈ S
      · rw [indicator_of_mem hq, ← hconst q]
        congr 1
        ext v
        rw [Subsingleton.elim v 0]
        exact iff_of_true hq trivial
      · rw [indicator_of_notMem hq]
        have : {v : TangentSpace 𝓘(ℝ, 𝔼 n) q | (⟨q, v⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈ A} = ∅ := by
          ext v
          rw [Subsingleton.elim v 0]
          exact iff_of_false hq (fun h ↦ h)
        rw [this, measure_empty]
    rw [hval]
    exact measurable_const.indicator
      ((Trivialization.continuous_zeroSection ℝ (F := 𝔼 n)
        (E := TangentSpace 𝓘(ℝ, 𝔼 n))).measurable hA)
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ measurable_of_locally_eqOn fun q₀ ↦ ?_
  refine ⟨_, (trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) q₀).open_baseSet,
    FiberBundle.mem_baseSet_trivializationAt' q₀, _, ?_,
    fun q hq ↦ tangentKernel_apply_eq_slice hn hA q₀ hq⟩
  exact ((measurable_measure_prodMk_left (measurableSet_target_inter_preimage q₀ hA)).const_mul
    _).div (measurable_measure_prodMk_left
      (measurableSet_target_inter_preimage q₀ measurableSet_unitBallSet))

variable (n) in
/-- The **Liouville measure on `TM`**, `m = ∫ Leb_{g_q} dμ(q)` (in natural coordinates
`det g(x) dx dv`). Defined for second countable `M`, where the kernel is measurable. -/
def tangentMeasure [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (μ : Measure M) : Measure (TangentBundle 𝓘(ℝ, 𝔼 n) M) :=
  μ.bind (tangentKernel n)

theorem tangentMeasure_apply [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (μ : Measure M) {A : Set (TangentBundle 𝓘(ℝ, 𝔼 n) M)} (hA : MeasurableSet A) :
    tangentMeasure n μ A =
      ∫⁻ q, fibreVolume n q {v | (⟨q, v⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈ A} ∂μ := by
  rw [tangentMeasure, bind_apply hA measurable_tangentKernel.aemeasurable]
  exact lintegral_congr fun q ↦ tangentKernel_apply hA q

/-- **Cone formula**: `λ(A) = ω_n⁻¹ · m(cone A)` for measurable `A ⊆ SM` (`n ≥ 1`). -/
theorem liouvilleMeasure_eq_cone [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (hn : n ≠ 0) (μ : Measure M) {A : Set (UnitTangentBundle n M)} (hA : MeasurableSet A) :
    liouvilleMeasure n μ A = (unitBallMeasureE n)⁻¹ * tangentMeasure n μ (coneSet A) := by
  rw [liouvilleMeasure_apply μ hA, tangentMeasure_apply μ (measurableSet_coneSet hA)]
  refine Eq.trans ?_ (lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 unitBallMeasureE_ne_zero))
  refine lintegral_congr fun q ↦ ?_
  have := nontrivial_tangentSpace hn q
  rw [fibreSphereMeasure, unitSphereMeasure_apply (fibreVolume n q)
      (measurable_sphereIncl q hA), Ioo_smul_image_sphereIncl_preimage, fibreVolume_ball,
    div_eq_mul_inv, mul_comm]

end RicciGeometry
