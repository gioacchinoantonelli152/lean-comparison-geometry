module

public import IntermediateCurvature.Analysis.Prop31Algebra
public import IntermediateCurvature.Analysis.Cutoff

/-!
# Vector fields of the proof of Proposition 3.1 and their pointwise bounds

For functions `u : Fin k → M → ℝ` of class `C^∞`, with gradients `θ_a = ∇u^a` and Gram matrix
`G = (⟪θ_a, θ_b⟫)` (`gramField`), we consider the vector fields

`termField u F Φ b = (F · Φ ∘ G) • θ_b`

for a scalar function `F` (the cutoff `f`, or `1`) and a smooth function `Φ` of the Gram matrix
supported in `{|G - I|² ≤ 1/4}` (`chiM`, `psiM`, `psiM'` of `Prop31Algebra`). Main results:

* `contMDiff_rgrad_nat`: the gradient of a `C^∞` function is `C^k` for every `k`;
* `cov_smul_apply`, `cov_sum_apply`: Leibniz and additivity of the Levi-Civita connection;
* `norm_le_two_of_good`: where `|G - I|² ≤ 1/4`, `‖θ_a‖ ≤ 2`;
* `norm_termField_le`, `norm_cov_termField_le`: `‖(F Φ∘G) θ_b‖ ≤ 2B` and
  `‖∇((F Φ∘G) θ_b)‖ ≤ (8k² + 3) B (‖dF‖ + Σ_a ‖Hess u^a‖)` (for `|F| ≤ 1`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local notation "cov" => CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M

/-! ### Higher regularity of the gradient -/

theorem contMDiffAt_mvfderiv_apply_nat {f : M → ℝ} (hf : CMDiff ∞ f) (k : ℕ)
    {V : Π y : M, TangentSpace 𝓘(ℝ, E) y} {x : M}
    (hV : ∀ z ∈ (chartAt E x).source, CMDiffAt k (T% V) z) :
    CMDiffAt k (fun y ↦ mvfderiv 𝓘(ℝ, E) f y (V y)) x := by
  have ho := isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x
  have hy := mem_extChartAt_target (I := 𝓘(ℝ, E)) x
  refine ContMDiffAt.congr_of_eventuallyEq ?_
    (eventuallyEq_mvfderiv_chart ((hf x).of_le (by simp)) V)
  have hfT : ContDiffOn ℝ ∞ (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x).target :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm (n := ∞) x))
  have hD : ContDiffOn ℝ k (fun z ↦ fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) z)
      (extChartAt 𝓘(ℝ, E) x).target :=
    hfT.fderiv_of_isOpen ho (by exact_mod_cast le_top)
  have hVc : ContDiffOn ℝ k (coordVF x V) (extChartAt 𝓘(ℝ, E) x).target :=
    contDiffOn_coordVF (k := k) (by simpa using hV)
  exact ((hD.clm_apply hVc).contDiffAt (ho.mem_nhds hy)).comp_contMDiffAt
    (contMDiffAt_extChartAt (n := k))

/-- The gradient of a `C^∞` function is `C^k` for every `k`. -/
theorem contMDiff_rgrad_nat {f : M → ℝ} (hf : CMDiff ∞ f) (k : ℕ) :
    CMDiff k (T% (rgrad (E := E) f)) := by
  intro x
  refine contMDiffAt_section_of_inner_localFrame (I := 𝓘(ℝ, E))
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) (Module.finBasis ℝ E) (k := k) fun l ↦ ?_
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x with he
  have hbase : e.baseSet = (chartAt E x).source := TangentBundle.trivializationAt_baseSet x
  have hV : ∀ z ∈ (chartAt E x).source,
      CMDiffAt k (T% (e.localFrame (Module.finBasis ℝ E) l)) z := by
    intro z hz
    rw [← hbase] at hz
    exact ((e.contMDiffOn_localFrame_baseSet (I := 𝓘(ℝ, E)) (n := k) (Module.finBasis ℝ E) l
      z hz).contMDiffAt (e.open_baseSet.mem_nhds hz))
  have h := contMDiffAt_mvfderiv_apply_nat hf k hV
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  exact inner_rgrad f y _

/-! ### Calculus of the Levi-Civita connection -/

lemma cov_smul_apply {Z : Π y : M, TangentSpace 𝓘(ℝ, E) y} {φ : M → ℝ} {y : M}
    (hZ : MDiffAt (T% Z) y) (hφ : MDiffAt φ y) (v : TangentSpace 𝓘(ℝ, E) y) :
    cov (φ • Z) y v = φ y • cov Z y v + mvfderiv 𝓘(ℝ, E) φ y v • Z y := by
  rw [((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M).isCovariantDerivativeOn
    (s := univ)).leibniz hZ hφ]
  simp [ContinuousLinearMap.smulRight_apply]

lemma norm_cov_smul_le {Z : Π y : M, TangentSpace 𝓘(ℝ, E) y} {φ : M → ℝ} {y : M}
    (hZ : MDiffAt (T% Z) y) (hφ : MDiffAt φ y) :
    ‖cov (φ • Z) y‖ ≤ |φ y| * ‖cov Z y‖ + ‖mvfderiv 𝓘(ℝ, E) φ y‖ * ‖Z y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [cov_smul_apply hZ hφ]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := (cov Z y).le_opNorm v
  have h2 : |mvfderiv 𝓘(ℝ, E) φ y v| ≤ ‖mvfderiv 𝓘(ℝ, E) φ y‖ * ‖v‖ := by
    rw [← Real.norm_eq_abs]; exact (mvfderiv 𝓘(ℝ, E) φ y).le_opNorm v
  have := norm_nonneg v
  calc |φ y| * ‖cov Z y v‖ + |mvfderiv 𝓘(ℝ, E) φ y v| * ‖Z y‖
      ≤ |φ y| * (‖cov Z y‖ * ‖v‖) + (‖mvfderiv 𝓘(ℝ, E) φ y‖ * ‖v‖) * ‖Z y‖ :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    _ = _ := by ring

lemma cov_sum_apply {ι : Type*} (s : Finset ι) {Z : ι → Π y : M, TangentSpace 𝓘(ℝ, E) y}
    {y : M} (hZ : ∀ i ∈ s, CMDiffAt 1 (T% (Z i)) y) :
    cov (∑ i ∈ s, Z i) y = ∑ i ∈ s, cov (Z i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M).isCovariantDerivativeOn
      (s := univ)).zero (x := y)
  | insert a s ha ih =>
    have hs : CMDiffAt 1 (T% (∑ i ∈ s, Z i)) y := by
      have := ContMDiffAt.sum_section (t := fun i x ↦ Z i x) (s := s)
        fun i hi ↦ hZ i (Finset.mem_insert_of_mem hi)
      simpa only [Finset.sum_apply] using this
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M).isCovariantDerivativeOn
        (s := univ)).add ((hZ a (Finset.mem_insert_self a s)).mdifferentiableAt one_ne_zero)
        (hs.mdifferentiableAt one_ne_zero),
      ih fun i hi ↦ hZ i (Finset.mem_insert_of_mem hi)]

lemma norm_cov_sum_le {ι : Type*} (s : Finset ι) {Z : ι → Π y : M, TangentSpace 𝓘(ℝ, E) y}
    {y : M} (hZ : ∀ i ∈ s, CMDiffAt 1 (T% (Z i)) y) :
    ‖cov (∑ i ∈ s, Z i) y‖ ≤ ∑ i ∈ s, ‖cov (Z i) y‖ := by
  rw [cov_sum_apply s hZ]
  exact norm_sum_le s fun i ↦ cov (Z i) y

/-! ### The Gram matrix of the gradients -/

variable {k : ℕ}

/-- The Gram matrix `G_ab = ⟪∇u^a, ∇u^b⟫` of the gradients. -/
def gramField (u : Fin k → M → ℝ) (y : M) : Mat k :=
  fun a b ↦ ⟪rgrad (E := E) (u a) y, rgrad (E := E) (u b) y⟫

lemma gramField_apply (u : Fin k → M → ℝ) (y : M) (a b : Fin k) :
    gramField (E := E) u y a b = ⟪rgrad (E := E) (u a) y, rgrad (E := E) (u b) y⟫ := rfl

/-- Where `|G - I|² ≤ 1/4`, the gradients have norm at most `2`. -/
lemma norm_le_two_of_good {u : Fin k → M → ℝ} {y : M}
    (hy : defectSq (gramField (E := E) u y) ≤ 1 / 4) (a : Fin k) :
    ‖rgrad (E := E) (u a) y‖ ≤ 2 := by
  have h := diag_le_of_defectSq_le (c := 1 / 2) (by norm_num; exact hy) (by norm_num) a
  rw [gramField_apply, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (rgrad (E := E) (u a) y)]

lemma contMDiff_gramField {u : Fin k → M → ℝ} (hu : ∀ a, CMDiff ∞ (u a)) (m : ℕ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Mat k) m (gramField (E := E) u) := by
  refine contMDiff_pi_module_iff.2 fun a ↦ contMDiff_pi_module_iff.2 fun b y ↦ ?_
  exact contMDiffAt_inner_two (contMDiff_rgrad_nat (hu a) m y) (contMDiff_rgrad_nat (hu b) m y)

/-- `|dG_ab(v)| ≤ (‖Hess u^a‖ ‖∇u^b‖ + ‖∇u^a‖ ‖Hess u^b‖) ‖v‖`. -/
lemma abs_mvfderiv_gramField_le {u : Fin k → M → ℝ} (hu : ∀ a, CMDiff ∞ (u a)) (y : M)
    (a b : Fin k) (v : TangentSpace 𝓘(ℝ, E) y) :
    |mvfderiv 𝓘(ℝ, E) (fun z ↦ gramField (E := E) u z a b) y v| ≤
      (‖rhess E (u a) y‖ * ‖rgrad (E := E) (u b) y‖ +
        ‖rgrad (E := E) (u a) y‖ * ‖rhess E (u b) y‖) * ‖v‖ := by
  simp only [gramField_apply]
  rw [mvfderiv_inner_rgrad ((hu a).of_le (by simp)) ((hu b).of_le (by simp)) y v]
  refine (abs_add_le _ _).trans ?_
  have h1 := abs_real_inner_le_norm (rhess E (u a) y v) (rgrad (E := E) (u b) y)
  have h2 := abs_real_inner_le_norm (rgrad (E := E) (u a) y) (rhess E (u b) y v)
  have h3 := (rhess E (u a) y).le_opNorm v
  have h4 := (rhess E (u b) y).le_opNorm v
  have := norm_nonneg v
  calc |⟪rhess E (u a) y v, rgrad (E := E) (u b) y⟫| + |⟪rgrad (E := E) (u a) y, rhess E (u b) y v⟫|
      ≤ ‖rhess E (u a) y v‖ * ‖rgrad (E := E) (u b) y‖ +
          ‖rgrad (E := E) (u a) y‖ * ‖rhess E (u b) y v‖ := add_le_add h1 h2
    _ ≤ (‖rhess E (u a) y‖ * ‖v‖) * ‖rgrad (E := E) (u b) y‖ +
          ‖rgrad (E := E) (u a) y‖ * (‖rhess E (u b) y‖ * ‖v‖) :=
        add_le_add (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
          (mul_le_mul_of_nonneg_left h4 (norm_nonneg _))
    _ = _ := by ring

/-- Chain rule bound for a function of the Gram matrix. -/
lemma abs_mvfderiv_comp_gram_le {u : Fin k → M → ℝ} (hu : ∀ a, CMDiff ∞ (u a)) {Φ : Mat k → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (y : M) (v : TangentSpace 𝓘(ℝ, E) y) :
    |mvfderiv 𝓘(ℝ, E) (Φ ∘ gramField (E := E) u) y v| ≤
      ‖fderiv ℝ Φ (gramField (E := E) u y)‖ *
        ∑ a, ∑ b, |mvfderiv 𝓘(ℝ, E) (fun z ↦ gramField (E := E) u z a b) y v| := by
  have hG : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Mat k) (gramField (E := E) u) y :=
    (contMDiff_gramField (E := E) hu 1 y).mdifferentiableAt one_ne_zero
  have hΦd : MDifferentiableAt 𝓘(ℝ, Mat k) 𝓘(ℝ, ℝ) Φ (gramField (E := E) u y) :=
    ((hΦ.differentiable (by simp)) _).mdifferentiableAt
  rw [mvfderiv_comp_apply y hΦd hG, mvfderiv_eq_fderiv]
  set X : Mat k := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Mat k) (gramField (E := E) u) y v with hX
  have hent : ∀ a b, X a b = mvfderiv 𝓘(ℝ, E) (fun z ↦ gramField (E := E) u z a b) y v := by
    intro a b
    set P : Mat k →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) b).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ Fin k → ℝ) a)
    have hP : (fun z ↦ gramField (E := E) u z a b) = P ∘ gramField (E := E) u := rfl
    rw [hP, mvfderiv_comp_apply y P.differentiableAt.mdifferentiableAt hG, mvfderiv_eq_fderiv,
      P.fderiv]
    rfl
  have hXn : ‖X‖ ≤ ∑ a, ∑ b, |X a b| := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b ↦ ?_
    rw [Real.norm_eq_abs]
    refine le_trans ?_ (Finset.single_le_sum (f := fun a ↦ ∑ b, |X a b|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a))
    exact Finset.single_le_sum (f := fun b ↦ |X a b|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ b)
  have h1 : |fderiv ℝ Φ (gramField (E := E) u y) X| ≤ ‖fderiv ℝ Φ (gramField (E := E) u y)‖ * ‖X‖ := by
    rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
  simp_rw [← hent]
  exact h1.trans (mul_le_mul_of_nonneg_left hXn (norm_nonneg _))

/-! ### The fields `(F · Φ ∘ G) • θ_b` -/

/-- `(F · Φ(G)) • ∇u^b`. -/
def termField (u : Fin k → M → ℝ) (F : M → ℝ) (Φ : Mat k → ℝ) (b : Fin k) :
    Π y : M, TangentSpace 𝓘(ℝ, E) y :=
  (fun y ↦ F y * Φ (gramField (E := E) u y)) • rgrad (E := E) (u b)

lemma termField_apply (u : Fin k → M → ℝ) (F : M → ℝ) (Φ : Mat k → ℝ) (b : Fin k) (y : M) :
    termField (E := E) u F Φ b y =
      (F y * Φ (gramField (E := E) u y)) • rgrad (E := E) (u b) y := rfl

lemma contMDiff_termField {u : Fin k → M → ℝ} (hu : ∀ a, CMDiff ∞ (u a)) {F : M → ℝ}
    (hF : CMDiff ∞ F) {Φ : Mat k → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (b : Fin k) (m : ℕ) :
    CMDiff m (T% (termField (E := E) u F Φ b)) := by
  have hc : CMDiff m (fun y ↦ F y * Φ (gramField (E := E) u y)) :=
    (hF.of_le (by exact_mod_cast le_top)).mul
      ((hΦ.of_le (by exact_mod_cast le_top)).contMDiff.comp (contMDiff_gramField hu m))
  exact hc.smul_section (contMDiff_rgrad_nat (hu b) m)

lemma norm_termField_le {u : Fin k → M → ℝ} {F : M → ℝ} {Φ : Mat k → ℝ} {B : ℝ} {y : M}
    (hF : |F y| ≤ 1) (hΦ : ∀ A, |Φ A| ≤ B) (hΦ0 : ∀ A, Φ A ≠ 0 → defectSq A ≤ 1 / 4)
    (b : Fin k) : ‖termField (E := E) u F Φ b y‖ ≤ 2 * B := by
  rw [termField_apply, norm_smul, Real.norm_eq_abs, abs_mul]
  have hB : 0 ≤ B := (abs_nonneg _).trans (hΦ 0)
  by_cases h0 : Φ (gramField (E := E) u y) = 0
  · rw [h0, abs_zero, mul_zero, zero_mul]; positivity
  have hθ := norm_le_two_of_good (hΦ0 _ h0) b
  calc |F y| * |Φ (gramField (E := E) u y)| * ‖rgrad (E := E) (u b) y‖ ≤ 1 * B * 2 :=
        mul_le_mul (mul_le_mul hF (hΦ _) (abs_nonneg _) zero_le_one) hθ (norm_nonneg _)
          (by positivity)
    _ = 2 * B := by ring

/-- The sum of the Hessian norms `Σ_a ‖Hess u^a‖` at `y`. -/
def hessSum (u : Fin k → M → ℝ) (y : M) : ℝ := ∑ a, ‖rhess E (u a) y‖

lemma hessSum_nonneg (u : Fin k → M → ℝ) (y : M) : 0 ≤ hessSum (E := E) u y :=
  Finset.sum_nonneg fun _ _ ↦ ContinuousLinearMap.opNorm_nonneg _

lemma norm_rhess_le_hessSum (u : Fin k → M → ℝ) (y : M) (a : Fin k) :
    ‖rhess E (u a) y‖ ≤ hessSum (E := E) u y :=
  Finset.single_le_sum (f := fun a ↦ ‖rhess E (u a) y‖)
    (fun _ _ ↦ ContinuousLinearMap.opNorm_nonneg _)
    (Finset.mem_univ a)

/-- **Covariant derivative bound** for `(F · Φ(G)) • ∇u^b`. -/
lemma norm_cov_termField_le {u : Fin k → M → ℝ} (hu : ∀ a, CMDiff ∞ (u a)) {F : M → ℝ}
    (hFs : CMDiff ∞ F) {Φ : Mat k → ℝ} (hΦs : ContDiff ℝ ∞ Φ) {B : ℝ} {y : M}
    (hF : |F y| ≤ 1) (hΦ : ∀ A, |Φ A| ≤ B) (hΦd : ∀ A, ‖fderiv ℝ Φ A‖ ≤ B)
    (hΦ0 : ∀ A, Φ A ≠ 0 → defectSq A ≤ 1 / 4)
    (hΦd0 : ∀ A, fderiv ℝ Φ A ≠ 0 → defectSq A ≤ 1 / 4) (b : Fin k) :
    ‖cov (termField (E := E) u F Φ b) y‖ ≤
      (8 * k ^ 2 + 3) * B * (‖mvfderiv 𝓘(ℝ, E) F y‖ + hessSum (E := E) u y) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hΦ 0)
  have hH := hessSum_nonneg (E := E) u y
  have hg := norm_nonneg (mvfderiv 𝓘(ℝ, E) F y)
  set G := gramField (E := E) u with hGdef
  have hGd : MDiffAt (Φ ∘ G) y :=
    (((ContDiff.contMDiff (hΦs.of_le (by exact_mod_cast le_top))).comp
      (contMDiff_gramField hu 1)) y).mdifferentiableAt one_ne_zero
  have hFd : MDiffAt F y := (hFs y).mdifferentiableAt (by simp)
  have hθ : MDiffAt (T% (rgrad (E := E) (u b))) y :=
    (contMDiff_rgrad_nat (hu b) 1 y).mdifferentiableAt one_ne_zero
  have hcd : MDiffAt (fun z ↦ F z * Φ (G z)) y := hFd.mul hGd
  have hbound := norm_cov_smul_le hθ hcd
  have hdφ : mvfderiv 𝓘(ℝ, E) (fun z ↦ F z * Φ (G z)) y =
      F y • mvfderiv 𝓘(ℝ, E) (Φ ∘ G) y + Φ (G y) • mvfderiv 𝓘(ℝ, E) F y :=
    mvfderiv_mul (I := 𝓘(ℝ, E)) hFd hGd
  have hrhs : 0 ≤ (8 * k ^ 2 + 3) * B * (‖mvfderiv 𝓘(ℝ, E) F y‖ + hessSum (E := E) u y) := by
    positivity
  by_cases hgood : Φ (G y) = 0 ∧ fderiv ℝ Φ (G y) = 0
  · -- the field and its derivative vanish at `y`
    have h0 : mvfderiv 𝓘(ℝ, E) (Φ ∘ G) y = 0 := by
      ext v
      have := abs_mvfderiv_comp_gram_le (E := E) hu hΦs y v
      rw [hgood.2, norm_zero, zero_mul] at this
      simpa using this
    have hz : cov (termField (E := E) u F Φ b) y = 0 := by
      unfold termField
      ext v
      rw [cov_smul_apply hθ hcd, hdφ, h0, hgood.1]
      simp
    rw [hz, ContinuousLinearMap.opNorm_zero]
    exact hrhs
  -- otherwise `|G - I|² ≤ 1/4` at `y`
  have hy : defectSq (G y) ≤ 1 / 4 := by
    rcases not_and_or.1 hgood with h | h
    · exact hΦ0 _ h
    · exact hΦd0 _ h
  have hθ2 : ∀ a, ‖rgrad (E := E) (u a) y‖ ≤ 2 := norm_le_two_of_good hy
  -- `‖d(Φ ∘ G)‖ ≤ 4 k² B H`
  have hdΦG : ‖mvfderiv 𝓘(ℝ, E) (Φ ∘ G) y‖ ≤ 4 * k ^ 2 * B * hessSum (E := E) u y := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [Real.norm_eq_abs]
    refine (abs_mvfderiv_comp_gram_le (E := E) hu hΦs y v).trans ?_
    have hv := norm_nonneg v
    have hab : ∀ a b, |mvfderiv 𝓘(ℝ, E) (fun z ↦ G z a b) y v| ≤
        4 * hessSum (E := E) u y * ‖v‖ := by
      intro a b
      refine (abs_mvfderiv_gramField_le hu y a b v).trans ?_
      have ha := norm_rhess_le_hessSum (E := E) u y a
      have hb := norm_rhess_le_hessSum (E := E) u y b
      have := norm_nonneg (rhess E (u a) y)
      have := norm_nonneg (rhess E (u b) y)
      have := hθ2 a
      have := hθ2 b
      have := norm_nonneg (rgrad (E := E) (u a) y)
      have := norm_nonneg (rgrad (E := E) (u b) y)
      refine mul_le_mul_of_nonneg_right ?_ hv
      nlinarith
    calc ‖fderiv ℝ Φ (G y)‖ * ∑ a, ∑ b, |mvfderiv 𝓘(ℝ, E) (fun z ↦ G z a b) y v|
        ≤ B * ∑ _a : Fin k, ∑ _b : Fin k, 4 * hessSum (E := E) u y * ‖v‖ :=
          mul_le_mul (hΦd _) (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hab a b)
            (by positivity) hB
      _ = 4 * k ^ 2 * B * hessSum (E := E) u y * ‖v‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hdφn : ‖mvfderiv 𝓘(ℝ, E) (fun z ↦ F z * Φ (G z)) y‖ ≤
      4 * k ^ 2 * B * hessSum (E := E) u y + B * ‖mvfderiv 𝓘(ℝ, E) F y‖ := by
    rw [hdφ]
    refine (ContinuousLinearMap.opNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      rw [Real.norm_eq_abs]
      calc |F y| * ‖mvfderiv 𝓘(ℝ, E) (Φ ∘ G) y‖ ≤ 1 * (4 * k ^ 2 * B * hessSum (E := E) u y) :=
            mul_le_mul hF hdΦG (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
        _ = _ := one_mul _
    · refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      rw [Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hΦ _) hg
  have hcov_b := norm_rhess_le_hessSum (E := E) u y b
  have hrh : ‖cov (rgrad (E := E) (u b)) y‖ = ‖rhess E (u b) y‖ := rfl
  have hφy : |F y * Φ (G y)| ≤ B := by
    rw [abs_mul]; exact (mul_le_mul hF (hΦ _) (abs_nonneg _) zero_le_one).trans (one_mul B).le
  unfold termField
  refine hbound.trans ?_
  rw [hrh]
  calc |F y * Φ (G y)| * ‖rhess E (u b) y‖ +
        ‖mvfderiv 𝓘(ℝ, E) (fun z ↦ F z * Φ (G z)) y‖ * ‖rgrad (E := E) (u b) y‖
      ≤ B * hessSum (E := E) u y +
          (4 * k ^ 2 * B * hessSum (E := E) u y + B * ‖mvfderiv 𝓘(ℝ, E) F y‖) * 2 :=
        add_le_add (mul_le_mul hφy hcov_b (ContinuousLinearMap.opNorm_nonneg _) hB)
          (mul_le_mul hdφn (hθ2 b) (norm_nonneg _) (by positivity))
    _ ≤ (8 * k ^ 2 + 3) * B * (‖mvfderiv 𝓘(ℝ, E) F y‖ + hessSum (E := E) u y) := by
        nlinarith [mul_nonneg hB hH, mul_nonneg hB hg, sq_nonneg (k : ℝ),
          mul_nonneg (mul_nonneg hB hH) (sq_nonneg (k : ℝ))]

end IntermediateCurvature
