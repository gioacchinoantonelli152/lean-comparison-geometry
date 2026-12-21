module

public import IntermediateCurvature.PDE.Mollify

/-!
# Caccioppoli inequality

`caccioppoli`: let `w ∈ H¹` (weak gradient `W` on an open `U`, `w, W ∈ L²(V)`) solve
`div (B ∇w) = div F` weakly on `U`, i.e. `∫ ⟪B W - F, ∇φ⟫ = 0` for all test functions `φ` on `U`,
where `B` is only required to be elliptic (`λ ‖ξ‖² ≤ ⟪B ξ, ξ⟫`) and bounded (`‖B‖ ≤ Λ`) on the
support of a cut-off `η` (`|η| ≤ 1`, `‖Dη‖ ≤ M`). Then
`∫ η² ‖W‖² ≤ C(λ, Λ, M) ∫ (w² + ‖F‖²)`.

Proof: test with the compactly supported `H¹` function `η² w` (allowed by
`integral_inner_eq_zero_of_hasWeakGradOn`), use ellipticity, Cauchy–Schwarz and Young pointwise,
and absorb.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Function Metric
open scoped Topology ContDiff RealInnerProductSpace ENNReal

namespace IntermediateCurvature.PDE

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Young's inequality with a weight. -/
theorem mul_le_young {lam : ℝ} (hlam : 0 < lam) (a b : ℝ) :
    a * b ≤ lam / 4 * a ^ 2 + b ^ 2 / lam := by
  have h : 0 ≤ (lam * a / 2 - b) ^ 2 / lam := div_nonneg (sq_nonneg _) hlam.le
  have e : (lam * a / 2 - b) ^ 2 / lam = lam / 4 * a ^ 2 + b ^ 2 / lam - a * b := by
    field_simp; ring
  linarith

theorem norm_gradient_eq (f : V → ℝ) (x : V) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

theorem inner_gradient_apply (f : V → ℝ) (x y : V) : ⟪gradient f x, y⟫ = fderiv ℝ f x y :=
  InnerProductSpace.toDual_symm_apply

variable [MeasurableSpace V] [BorelSpace V]

/-- **Caccioppoli inequality** for `div (B ∇w) = div F`. -/
theorem caccioppoli {U : Set V} (hU : IsOpen U) {η : V → ℝ} (hη : IsTestFunctionOn U η)
    (hη1 : ∀ x, |η x| ≤ 1) {M : ℝ} (hM : ∀ x, ‖fderiv ℝ η x‖ ≤ M)
    {B : V → V →L[ℝ] V} {lam Λ : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ tsupport η, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪B x ξ, ξ⟫)
    (hB : ∀ x ∈ tsupport η, ‖B x‖ ≤ Λ)
    {w : V → ℝ} {W F : V → V} (hw : HasWeakGradOn U w W) (hw2 : MemLp w 2) (hW2 : MemLp W 2)
    (hF2 : MemLp F 2) (hBW : MemLp (fun x ↦ B x (W x)) 2)
    (heq : ∀ φ, IsTestFunctionOn U φ → ∫ x, ⟪B x (W x) - F x, gradient φ x⟫ = 0) :
    ∫ x, η x ^ 2 * ‖W x‖ ^ 2 ≤
      2 * (M + 1 / lam + 4 * Λ ^ 2 * M ^ 2 / lam) / lam * ∫ x, (w x ^ 2 + ‖F x‖ ^ 2) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set χ : V → ℝ := fun x ↦ η x * η x with hχdef
  have hχ : IsTestFunctionOn U χ := hη.mul_right hη.1
  have hdχ : ∀ x, fderiv ℝ χ x = η x • fderiv ℝ η x + η x • fderiv ℝ η x := fun x ↦ by
    rw [hχdef, fderiv_fun_mul (hη.differentiable x) (hη.differentiable x)]
  have hgχ : ∀ x, ‖gradient χ x‖ ≤ 2 * |η x| * M := fun x ↦ by
    rw [norm_gradient_eq, hdχ]
    calc ‖η x • fderiv ℝ η x + η x • fderiv ℝ η x‖
        ≤ ‖η x • fderiv ℝ η x‖ + ‖η x • fderiv ℝ η x‖ := norm_add_le _ _
      _ ≤ |η x| * M + |η x| * M := by
          rw [norm_smul, Real.norm_eq_abs]
          gcongr <;> exact hM x
      _ = 2 * |η x| * M := by ring
  have hgχ' : ∀ x, ‖gradient χ x‖ ≤ 2 * M := fun x ↦
    (hgχ x).trans (by nlinarith [hη1 x, abs_nonneg (η x)])
  have hχ1 : ∀ x, |χ x| ≤ |η x| := fun x ↦ by
    rw [hχdef, abs_mul]
    nlinarith [hη1 x, abs_nonneg (η x)]
  have hgcont : Continuous (gradient χ) := by
    have : gradient χ = fun x ↦ (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ χ x) := rfl
    rw [this]
    exact (InnerProductSpace.toDual ℝ V).symm.continuous.comp
      (hχ.1.continuous_fderiv (by simp))
  set Ψ : V → V := fun x ↦ w x • gradient χ x + χ x • W x with hΨdef
  have hΨw : HasWeakGradOn univ (fun x ↦ χ x * w x) Ψ := by
    intro v
    have h := (hw v).mul_testFunction hχ
    have e : (fun x ↦ ⟪Ψ x, v⟫) = fun x ↦ fderiv ℝ χ x v * w x + χ x * ⟪W x, v⟫ := by
      funext x
      simp only [hΨdef, inner_add_left, real_inner_smul_left, inner_gradient_apply]
      ring
    rw [e]
    exact h
  have hΨn : ∀ x, ‖Ψ x‖ ≤ 2 * M * |w x| + |η x| * ‖W x‖ := fun x ↦ by
    calc ‖Ψ x‖ ≤ ‖w x • gradient χ x‖ + ‖χ x • W x‖ := norm_add_le _ _
      _ = |w x| * ‖gradient χ x‖ + |χ x| * ‖W x‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ |w x| * (2 * M) + |η x| * ‖W x‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (hgχ' x) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (hχ1 x) (norm_nonneg _))
      _ = 2 * M * |w x| + |η x| * ‖W x‖ := by ring
  have hΨm : AEStronglyMeasurable Ψ volume :=
    (hw2.aestronglyMeasurable.smul hgcont.aestronglyMeasurable).add (hχ.continuous.aestronglyMeasurable.smul hW2.aestronglyMeasurable)
  have hΨ2 : MemLp Ψ 2 := by
    refine MemLp.of_le ((hw2.norm.const_mul (2 * M)).add hW2.norm) hΨm
      (Eventually.of_forall fun x ↦ ?_)
    refine (hΨn x).trans ?_
    have h1 := mul_le_mul_of_nonneg_right (hη1 x) (norm_nonneg (W x))
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (add_nonneg (mul_nonneg (by linarith) (abs_nonneg _)) (norm_nonneg _))]
    linarith
  have hsuppη : ∀ x ∉ tsupport η, η x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hgχ0 : ∀ x ∉ tsupport η, gradient χ x = 0 := fun x hx ↦ by
    have := hgχ x
    rw [hsuppη x hx, abs_zero, mul_zero, zero_mul] at this
    exact norm_le_zero_iff.1 this
  have hΨK : ∀ x ∉ tsupport η, Ψ x = 0 := fun x hx ↦ by
    show w x • gradient χ x + χ x • W x = 0
    rw [hgχ0 x hx]
    simp [hχdef, hsuppη x hx]
  have hψK : ∀ x ∉ tsupport η, χ x * w x = 0 := fun x hx ↦ by simp [hχdef, hsuppη x hx]
  have hid := integral_inner_eq_zero_of_hasWeakGradOn hU (hBW.sub hF2) heq hΨw hΨ2 hη.2.1
    hη.2.2 hψK hΨK
  -- the pieces
  set E : V → ℝ := fun x ↦ η x ^ 2 * ‖W x‖ ^ 2 with hEdef
  set P : V → ℝ := fun x ↦ χ x * ⟪B x (W x), W x⟫ with hPdef
  set R : V → ℝ := fun x ↦ ⟪F x, Ψ x⟫ - w x * ⟪B x (W x), gradient χ x⟫ with hRdef
  set I : V → ℝ := fun x ↦ w x ^ 2 + ‖F x‖ ^ 2 with hIdef
  set C1 := M + 1 / lam + 4 * Λ ^ 2 * M ^ 2 / lam with hC1
  have hPR : ∀ x, ⟪B x (W x) - F x, Ψ x⟫ = P x - R x := fun x ↦ by
    simp only [hΨdef, hPdef, hRdef, inner_sub_left, inner_add_right, real_inner_smul_right]
    ring
  have hEP : ∀ x, lam * E x ≤ P x := fun x ↦ by
    by_cases hx : x ∈ tsupport η
    · have h := hell x hx (W x)
      calc lam * E x = (η x * η x) * (lam * ‖W x‖ ^ 2) := by simp only [hEdef]; ring
        _ ≤ (η x * η x) * ⟪B x (W x), W x⟫ := mul_le_mul_of_nonneg_left h (mul_self_nonneg _)
    · simp [hEdef, hPdef, hχdef, hsuppη x hx]
  have hRb : ∀ x, R x ≤ lam / 2 * E x + C1 * I x := fun x ↦ by
    by_cases hx : x ∈ tsupport η
    · have hΛ := hB x hx
      have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans hΛ
      have h1 : ⟪F x, Ψ x⟫ ≤ ‖F x‖ * (2 * M * |w x| + |η x| * ‖W x‖) :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hΨn x) (norm_nonneg _))
      have hBWn : ‖B x (W x)‖ ≤ Λ * ‖W x‖ :=
        ((B x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hΛ (norm_nonneg _))
      have h2 : -(w x * ⟪B x (W x), gradient χ x⟫) ≤ |w x| * (Λ * ‖W x‖) * (2 * |η x| * M) := by
        refine (neg_le_abs _).trans ?_
        rw [abs_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hBWn (hgχ x) (norm_nonneg _)
          (by positivity))
      set a := |η x| * ‖W x‖ with ha
      set f := ‖F x‖
      set c := |w x| with hc
      have y1 := mul_le_young hlam a f
      have y2 := mul_le_young hlam a (2 * Λ * M * c)
      have y3 : 2 * M * f * c ≤ M * (f ^ 2 + c ^ 2) := by
        nlinarith [sq_nonneg (f - c)]
      have hE : E x = a ^ 2 := by
        show η x ^ 2 * ‖W x‖ ^ 2 = a ^ 2
        rw [ha, mul_pow, sq_abs]
      have hI : I x = c ^ 2 + f ^ 2 := by
        show w x ^ 2 + f ^ 2 = c ^ 2 + f ^ 2
        rw [hc, sq_abs]
      have hc2 : 0 ≤ c ^ 2 / lam := div_nonneg (sq_nonneg _) hlam.le
      have hf2 : 0 ≤ 4 * Λ ^ 2 * M ^ 2 * f ^ 2 / lam := div_nonneg (by positivity) hlam.le
      have hR' : R x ≤ 2 * M * f * c + a * f + a * (2 * Λ * M * c) := by
        simp only [hRdef]
        nlinarith [h1, h2]
      rw [hE, hI, hC1]
      have e1 : (2 * Λ * M * c) ^ 2 / lam = 4 * Λ ^ 2 * M ^ 2 * c ^ 2 / lam := by ring
      have e2 : (M + 1 / lam + 4 * Λ ^ 2 * M ^ 2 / lam) * (c ^ 2 + f ^ 2) =
          M * (f ^ 2 + c ^ 2) + f ^ 2 / lam + c ^ 2 / lam + 4 * Λ ^ 2 * M ^ 2 * c ^ 2 / lam +
            4 * Λ ^ 2 * M ^ 2 * f ^ 2 / lam := by ring
      rw [e2]
      rw [e1] at y2
      linarith
    · have h0 : R x = 0 := by
        show ⟪F x, Ψ x⟫ - w x * ⟪B x (W x), gradient χ x⟫ = 0
        rw [hΨK x hx, hgχ0 x hx]
        simp
      have hE0 : 0 ≤ E x := by positivity
      have hI0 : 0 ≤ I x := by positivity
      have hC0 : 0 ≤ C1 := by positivity
      rw [h0]; positivity
  -- integrability
  have hEi : Integrable E := by
    refine (hW2.norm.integrable_sq).bdd_mul (c := 1)
      ((hη.continuous.pow 2).aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hη1 x)
  have hPi : Integrable P := by
    refine (hBW.norm.integrable_mul hW2.norm).mono'
      (hχ.continuous.aestronglyMeasurable.mul (hBW.aestronglyMeasurable.inner hW2.aestronglyMeasurable))
      (Eventually.of_forall fun x ↦ ?_)
    simp only [hPdef, Pi.mul_apply, norm_mul, Real.norm_eq_abs]
    have h1 := abs_real_inner_le_norm (B x (W x)) (W x)
    have h2 : |χ x| ≤ 1 := (hχ1 x).trans (hη1 x)
    calc |χ x| * |⟪B x (W x), W x⟫| ≤ 1 * (‖B x (W x)‖ * ‖W x‖) :=
          mul_le_mul h2 h1 (abs_nonneg _) zero_le_one
      _ = _ := by rw [one_mul]
  have hRi : Integrable R := by
    have i1 : Integrable (fun x ↦ ⟪F x, Ψ x⟫) :=
      (hF2.norm.integrable_mul hΨ2.norm).mono' (hF2.aestronglyMeasurable.inner hΨm)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
    have i2 : Integrable (fun x ↦ w x * ⟪B x (W x), gradient χ x⟫) := by
      refine ((hw2.norm.integrable_mul hBW.norm).const_mul (2 * M)).mono'
        (hw2.aestronglyMeasurable.mul (hBW.aestronglyMeasurable.inner hgcont.aestronglyMeasurable))
        (Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
      have h1 := abs_real_inner_le_norm (B x (W x)) (gradient χ x)
      have h2 := hgχ' x
      calc |w x| * |⟪B x (W x), gradient χ x⟫| ≤ |w x| * (‖B x (W x)‖ * (2 * M)) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)))
              (abs_nonneg _)
        _ = 2 * M * (|w x| * ‖B x (W x)‖) := by ring
    exact i1.sub i2
  have hIi : Integrable I := hw2.integrable_sq.add hF2.norm.integrable_sq
  have hPReq : ∫ x, P x = ∫ x, R x := by
    have : ∫ x, (P x - R x) = 0 := by
      rw [← hid]; congr 1; funext x; simp only [Pi.sub_apply]; rw [hPR]
    rw [integral_sub hPi hRi] at this
    linarith
  have key : lam * ∫ x, E x ≤ lam / 2 * (∫ x, E x) + C1 * ∫ x, I x := by
    calc lam * ∫ x, E x = ∫ x, lam * E x := (integral_const_mul _ _).symm
      _ ≤ ∫ x, P x := integral_mono (hEi.const_mul lam) hPi hEP
      _ = ∫ x, R x := hPReq
      _ ≤ ∫ x, (lam / 2 * E x + C1 * I x) :=
          integral_mono hRi ((hEi.const_mul _).add (hIi.const_mul _)) hRb
      _ = lam / 2 * (∫ x, E x) + C1 * ∫ x, I x := by
          rw [integral_add (hEi.const_mul _) (hIi.const_mul _)]
          simp only [integral_const_mul]
  have k2 : lam / 2 * ∫ x, E x ≤ C1 * ∫ x, I x := by
    have : lam * (∫ x, E x) - lam / 2 * (∫ x, E x) = lam / 2 * ∫ x, E x := by ring
    linarith
  calc ∫ x, η x ^ 2 * ‖W x‖ ^ 2 = 2 / lam * (lam / 2 * ∫ x, E x) := by
        field_simp; rfl
    _ ≤ 2 / lam * (C1 * ∫ x, I x) := by gcongr
    _ = 2 * C1 / lam * ∫ x, I x := by ring

end IntermediateCurvature.PDE
