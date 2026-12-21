module

public import RicciGeometry.HodgeAnalysis.HarmonicFiniteCompact
public import RicciGeometry.Hodge.DeRhamH0
public import RicciGeometry.Forms.HodgeLapBasicAux

/-!
# Rellich for smooth functions on a closed manifold (heat-kernel construction)

Specialization of `harmFin_cauchy_subseq` to `p = 0`: a sequence of smooth functions bounded in
`L²` with bounded energy `∫ |∇u_k|²` has an `L²`-Cauchy subsequence (`heatSpec_rellich`).
A function `u` is the `0`-form `constForm u`; we show `formInner = u²` and `covNormSq = |∇u|²`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- The inner product of `0`-forms is the product of their values. -/
theorem heatSpec_formInner_zero {x : M} (α β : FormAt E 0 x) :
    formInner α β = α Fin.elim0 * β Fin.elim0 := by
  rw [formInner_eq_sum (onb (E := E) x) α β]
  have hs : ∀ {ι : Type} [LinearOrder ι], Subsingleton (Fin 0 ↪o ι) := fun {ι} _ ↦
    ⟨fun a b ↦ by ext i; exact i.elim0⟩
  have hsub : Subsingleton (Set.powersetCard (Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x))) 0) :=
    have := hs (ι := Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x)))
    (Set.powersetCard.ofFinEmbEquiv (n := 0)).symm.subsingleton
  let o : Fin 0 ↪o Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x)) :=
    OrderEmbedding.ofStrictMono (fun i ↦ i.elim0) (fun a ↦ a.elim0)
  rw [Fintype.sum_subsingleton _ (Set.powersetCard.ofFinEmbEquiv o)]
  congr 2 <;> exact Subsingleton.elim _ _

/-- `|∇ u|²` for the `0`-form of a smooth function is `‖∇u‖²`. -/
theorem heatSpec_covNormSq_constForm {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (x : M) :
    covNormSq (constForm (E := E) f) x = ‖rgrad (E := E) f x‖ ^ 2 := by
  unfold covNormSq
  have h : ∀ i, formInner (formCov (constForm (E := E) f) x (onb x i))
      (formCov (constForm (E := E) f) x (onb x i)) = ⟪onb x i, rgrad (E := E) f x⟫ ^ 2 := by
    intro i
    have e := formCov_zero_apply hf (om := constForm (E := E) f) (fun _ ↦ rfl) x (onb x i)
    rw [heatSpec_formInner_zero, e, real_inner_comm, sq]
  simp only [h]
  have := (onb (E := E) x).sum_sq_norm_inner_right (rgrad (E := E) f x)
  simpa [Real.norm_eq_abs, sq_abs] using this

/-- `⟨u(z), u(z)⟩ = u(z)²` for the `0`-form of `u`. -/
theorem heatSpec_formInner_constForm (f g : M → ℝ) (z : M) :
    formInner ((constForm (E := E) f) z) ((constForm (E := E) g) z) = f z * g z := by
  rw [heatSpec_formInner_zero]
  rfl

theorem heatSpec_constForm_sub (f g : M → ℝ) :
    (constForm (E := E) f - constForm (E := E) g) = constForm (E := E) (f - g) := by
  funext z
  ext m
  rfl

end Pointwise

section Rellich

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {μ : Measure M}

/-- **Rellich for smooth functions on a closed manifold.** Smooth functions `u k` with
`∫ u_k² ≤ B` and `∫ |∇u_k|² ≤ B` have an `L²`-Cauchy subsequence. -/
theorem heatSpec_rellich (hμ : IsRiemannianVolume n M μ) {B : ℝ} (u : ℕ → M → ℝ)
    (hsm : ∀ k, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (u k))
    (h0 : ∀ k, ∫ z, u k z ^ 2 ∂μ ≤ B)
    (h1 : ∀ k, ∫ z, ‖rgrad (E := 𝔼 n) (u k) z‖ ^ 2 ∂μ ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N,
      ∫ z, (u (φ k) z - u (φ l) z) ^ 2 ∂μ < ε := by
  obtain ⟨P⟩ := exists_chartPOU (n := n) (M := M)
  obtain ⟨φ, hφ, hc⟩ := harmFin_cauchy_subseq hμ P (p := 0) (B := B)
    (fun k ↦ constForm (E := 𝔼 n) (u k))
    (fun k ↦ isSmoothForm_zero_of_fun (hsm k) (fun _ ↦ rfl))
    (fun k ↦ by
      refine le_of_eq_of_le (integral_congr_ae (Eventually.of_forall fun z ↦ ?_)) (h0 k)
      show formInner (constForm (E := 𝔼 n) (u k) z) (constForm (E := 𝔼 n) (u k) z) = _
      rw [heatSpec_formInner_constForm, sq])
    (fun k ↦ by
      refine le_of_eq_of_le (integral_congr_ae (Eventually.of_forall fun z ↦ ?_)) (h1 k)
      exact heatSpec_covNormSq_constForm (hsm k) z)
  refine ⟨φ, hφ, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hc ε hε
  refine ⟨N, fun k hk l hl ↦ ?_⟩
  refine lt_of_eq_of_lt (integral_congr_ae (Eventually.of_forall fun z ↦ ?_)) (hN k hk l hl)
  show _ = formInner (((fun k ↦ constForm (E := 𝔼 n) (u k)) (φ k) -
    (fun k ↦ constForm (E := 𝔼 n) (u k)) (φ l)) z) (((fun k ↦ constForm (E := 𝔼 n) (u k)) (φ k) -
    (fun k ↦ constForm (E := 𝔼 n) (u k)) (φ l)) z)
  rw [heatSpec_constForm_sub, heatSpec_formInner_constForm]
  simp [sq]

end Rellich

end RicciGeometry
