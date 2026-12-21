module

public import IntermediateCurvature.PDE.H2
public import IntermediateCurvature.PDE.FourierSmooth
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Interior `C^∞` regularity for `div (A ∇u) = 0`

Bootstrap of the `H²_loc` step (`IsWeakSolutionDivOn.exists_hasWeakLineDerivOn_grad`):

* product rule for coefficients that are smooth only on `Ω`
  (`IsTestFunctionOn.mul_contDiffOn`, `HasWeakLineDerivOn.mul_contDiffOn`,
  `MemWLoc.mul_contDiffOn`), linearity (`HasWeakLineDerivOn.const_mul`,
  `hasWeakLineDerivOn_finsetSum`, `MemWLoc.finsetSum`);
* assembling a weak gradient from components in an orthonormal basis
  (`hasWeakLineDerivOn_inner_of_basis`) and symmetry of weak second derivatives
  (`HasWeakLineDerivOn.symm_of_hasWeakLineDerivOn`);
* the differentiated equation (`IsWeakSolutionDivOn.deriv`): if `u` solves
  `div (A ∇u) = div F` and `∂_v F = gF`, then `w = ∂_v u` solves
  `div (A ∇w) = div (gF - (∂_v A) ∇u)`;
* induction `P(k)` (`IsWeakSolutionDivOn.memWLoc_inner`) and the final theorem
  `exists_contDiffOn_ae_eq_of_isWeakSolutionOn` via `exists_contDiffOn_ae_eq_of_memWLoc_two`.

The symmetry of `A` is not used (it is kept in the final statement;
`exists_contDiffOn_ae_eq_of_isWeakSolutionOn_of_elliptic` is the version without it).
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Function
open scoped Topology ContDiff RealInnerProductSpace ENNReal

namespace IntermediateCurvature.PDE

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### Calculus facts -/

/-- Second derivatives of smooth functions commute. -/
theorem fderiv_fderiv_apply_comm {φ : V → ℝ} (hφ : ContDiff ℝ ∞ φ) (x a c : V) :
    fderiv ℝ (fun y ↦ fderiv ℝ φ y a) x c = fderiv ℝ (fun y ↦ fderiv ℝ φ y c) x a := by
  have hd : Differentiable ℝ (fderiv ℝ φ) :=
    (contDiff_infty_iff_fderiv.1 hφ).2.differentiable (by simp)
  have h1 : ∀ w, HasFDerivAt (fun y ↦ fderiv ℝ φ y w) ((fderiv ℝ (fderiv ℝ φ) x).flip w) x := by
    intro w
    have := (hd x).hasFDerivAt.clm_apply (hasFDerivAt_const w x)
    simpa using this
  rw [(h1 a).fderiv, (h1 c).fderiv]
  simp only [ContinuousLinearMap.flip_apply]
  exact (ContDiffAt.isSymmSndFDerivAt (hφ.contDiffAt (x := x)) (by simp)) c a

theorem contDiffOn_fderiv_apply {Ω : Set V} (hΩ : IsOpen Ω) {c : V → ℝ}
    (hc : ContDiffOn ℝ ∞ c Ω) (v : V) : ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ c x v) Ω :=
  (hc.fderiv_of_isOpen hΩ (by exact_mod_cast le_top)).clm_apply contDiffOn_const

theorem IsTestFunctionOn.mul_contDiffOn {Ω : Set V} (hΩ : IsOpen Ω) {c φ : V → ℝ}
    (hc : ContDiffOn ℝ ∞ c Ω) (hφ : IsTestFunctionOn Ω φ) :
    IsTestFunctionOn Ω (fun x ↦ c x * φ x) := by
  refine ⟨contDiff_iff_contDiffAt.2 fun x ↦ ?_, hφ.2.1.mul_left,
    tsupport_mul_subset_right.trans hφ.2.2⟩
  by_cases hx : x ∈ Ω
  · exact (hc.contDiffAt (hΩ.mem_nhds hx)).mul hφ.1.contDiffAt
  · have hx' : x ∉ tsupport φ := fun h ↦ hx (hφ.2.2 h)
    have hev : (fun y ↦ c y * φ y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx'] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq hev

theorem fderiv_mul_contDiffOn_apply {Ω : Set V} (hΩ : IsOpen Ω) {c φ : V → ℝ}
    (hc : ContDiffOn ℝ ∞ c Ω) (hφ : IsTestFunctionOn Ω φ) (x v : V) :
    fderiv ℝ (fun y ↦ c y * φ y) x v = fderiv ℝ c x v * φ x + c x * fderiv ℝ φ x v := by
  by_cases hx : x ∈ Ω
  · have hcd : DifferentiableAt ℝ c x :=
      (hc.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
    rw [fderiv_fun_mul hcd (hφ.differentiable x)]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · have hx' : x ∉ tsupport φ := fun h ↦ hx (hφ.2.2 h)
    have h1 : x ∉ tsupport (fun y ↦ c y * φ y) := fun h ↦ hx' (tsupport_mul_subset_right h)
    rw [fderiv_of_notMem_tsupport ℝ h1, fderiv_of_notMem_tsupport ℝ hx',
      image_eq_zero_of_notMem_tsupport hx']
    simp

/-- Derivative of a matrix coefficient `x ↦ ⟪A x y, z⟫`. -/
theorem fderiv_inner_clm_apply {A : V → V →L[ℝ] V} {x : V} (hA : DifferentiableAt ℝ A x)
    (y z v : V) : fderiv ℝ (fun x ↦ ⟪A x y, z⟫) x v = ⟪fderiv ℝ A x v y, z⟫ := by
  set L : (V →L[ℝ] V) →L[ℝ] ℝ := (innerSL ℝ z).comp (ContinuousLinearMap.apply ℝ V y) with hL
  have hfun : (fun x ↦ ⟪A x y, z⟫) = fun x ↦ L (A x) := by
    funext x
    simp only [hL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      innerSL_apply_apply]
    exact real_inner_comm _ _
  have h2 : HasFDerivAt (fun x ↦ L (A x)) (L.comp (fderiv ℝ A x)) x :=
    L.hasFDerivAt.comp x hA.hasFDerivAt
  rw [hfun, h2.fderiv]
  simp only [hL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply]
  exact real_inner_comm _ _

/-! ### Linear algebra in an orthonormal basis -/

section Basis

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)

theorem inner_eq_sum_basis (y e : V) : ⟪y, e⟫ = ∑ j, ⟪b j, e⟫ * ⟪y, b j⟫ := by
  rw [← b.sum_inner_mul_inner y e]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

theorem inner_sum_smul_basis (c : ι → ℝ) (e : V) :
    ⟪∑ j, c j • b j, e⟫ = ∑ j, ⟪b j, e⟫ * c j := by
  rw [sum_inner]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_left, mul_comm]

theorem inner_clm_sum_smul_basis (B : V →L[ℝ] V) (c : ι → ℝ) (z : V) :
    ⟪B (∑ j, c j • b j), z⟫ = ∑ j, ⟪B (b j), z⟫ * c j := by
  rw [map_sum, sum_inner]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, real_inner_smul_left, mul_comm]

theorem inner_clm_apply_eq_sum_basis (B : V →L[ℝ] V) (y z : V) :
    ⟪B y, z⟫ = ∑ j, ⟪B (b j), z⟫ * ⟪y, b j⟫ := by
  conv_lhs => rw [← b.sum_repr' y]
  rw [inner_clm_sum_smul_basis]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm y (b j)]

end Basis

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-! ### Product rule and linearity -/

section Linear

variable {Ω : Set V} {p : ℝ≥0∞}

theorem HasWeakLineDerivOn.mul_contDiffOn (hΩ : IsOpen Ω) {u g c : V → ℝ} {v : V}
    (h : HasWeakLineDerivOn Ω u v g) (hc : ContDiffOn ℝ ∞ c Ω) :
    HasWeakLineDerivOn Ω (fun x ↦ c x * u x) v (fun x ↦ fderiv ℝ c x v * u x + c x * g x) := by
  have hcd := contDiffOn_fderiv_apply hΩ hc v
  refine ⟨h.1.continuousOn_mul hc.continuousOn hΩ.isLocallyClosed,
    (h.1.continuousOn_mul hcd.continuousOn hΩ.isLocallyClosed).add
      (h.2.1.continuousOn_mul hc.continuousOn hΩ.isLocallyClosed), fun φ hφ ↦ ?_⟩
  have hcφ := hφ.mul_contDiffOn hΩ hc
  have hdφ := hφ.mul_contDiffOn hΩ hcd
  have e := h.2.2 _ hcφ
  have hd := fderiv_mul_contDiffOn_apply hΩ hc hφ
  have I1 := (hcφ.fderiv_apply v).integrable_mul h.1
  have I2 := hdφ.integrable_mul h.1
  have I3 := hcφ.integrable_mul h.2.1
  have A : (fun x ↦ c x * u x * fderiv ℝ φ x v) = fun x ↦
      u x * fderiv ℝ (fun y ↦ c y * φ y) x v - u x * (fderiv ℝ c x v * φ x) := by
    ext x; rw [hd]; ring
  have B : (fun x ↦ (fderiv ℝ c x v * u x + c x * g x) * φ x) = fun x ↦
      u x * (fderiv ℝ c x v * φ x) + g x * (c x * φ x) := by
    ext x; ring
  rw [A, B, integral_sub I1 I2, integral_add I2 I3, e]
  ring

theorem HasWeakLineDerivOn.const_mul (hΩ : IsOpen Ω) {u g : V → ℝ} {v : V}
    (h : HasWeakLineDerivOn Ω u v g) (a : ℝ) :
    HasWeakLineDerivOn Ω (fun x ↦ a * u x) v (fun x ↦ a * g x) := by
  refine ⟨h.1.continuousOn_mul continuousOn_const hΩ.isLocallyClosed,
    h.2.1.continuousOn_mul continuousOn_const hΩ.isLocallyClosed, fun φ hφ ↦ ?_⟩
  simp only [mul_assoc, integral_const_mul, h.2.2 φ hφ]
  ring

theorem hasWeakLineDerivOn_zero (Ω : Set V) (v : V) :
    HasWeakLineDerivOn Ω (fun _ ↦ (0 : ℝ)) v (fun _ ↦ 0) :=
  ⟨(integrable_zero V ℝ volume).locallyIntegrable.locallyIntegrableOn _,
    (integrable_zero V ℝ volume).locallyIntegrable.locallyIntegrableOn _, fun φ _ ↦ by simp⟩

theorem hasWeakLineDerivOn_finsetSum {ι : Type*} (s : Finset ι) {u g : ι → V → ℝ} {v : V}
    (h : ∀ j ∈ s, HasWeakLineDerivOn Ω (u j) v (g j)) :
    HasWeakLineDerivOn Ω (fun x ↦ ∑ j ∈ s, u j x) v (fun x ↦ ∑ j ∈ s, g j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasWeakLineDerivOn_zero Ω v
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem MemLpLoc.mul_continuousOn {f c : V → ℝ} (hf : MemLpLoc Ω p f)
    (hc : ContinuousOn c Ω) : MemLpLoc Ω p (fun x ↦ c x * f x) := by
  intro K hKΩ hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono hKΩ)
  have hb : ∀ᵐ x ∂(volume.restrict K), ‖c x * f x‖ ≤ C * ‖f x‖ := by
    refine (ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun x hx ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)
  exact (hf K hKΩ hK).of_le_mul
    (((hc.mono hKΩ).aestronglyMeasurable hK.measurableSet).mul (hf K hKΩ hK).aestronglyMeasurable) hb

theorem MemLpLoc.clm_apply {B : V → V →L[ℝ] V} (hB : ContinuousOn B Ω) {X : V → V}
    (hX : MemLpLoc Ω p X) : MemLpLoc Ω p (fun x ↦ B x (X x)) := by
  intro K hKΩ hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hB.mono hKΩ)
  refine (hX K hKΩ hK).of_le_mul ?_ ((ae_restrict_iff' hK.measurableSet).2
    (Eventually.of_forall fun x hx ↦ ((B x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _))))
  exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V) (F := V)).continuous.comp_aestronglyMeasurable
    (((hB.mono hKΩ).aestronglyMeasurable hK.measurableSet).prodMk
      (hX K hKΩ hK).aestronglyMeasurable)

theorem MemLpLoc.inner_const {X : V → V} (hX : MemLpLoc Ω p X) (e : V) :
    MemLpLoc Ω p (fun x ↦ ⟪X x, e⟫) := fun K hKΩ hK ↦ (hX K hKΩ hK).inner_const e

theorem MemLpLoc.sub' {X Y : V → V} (hX : MemLpLoc Ω p X) (hY : MemLpLoc Ω p Y) :
    MemLpLoc Ω p (fun x ↦ X x - Y x) := fun K hKΩ hK ↦ (hX K hKΩ hK).sub (hY K hKΩ hK)

theorem MemLpLoc.finsetSum_smul {ι : Type*} (s : Finset ι) {g : ι → V → ℝ}
    (hg : ∀ j, MemLpLoc Ω p (g j)) (b : ι → V) :
    MemLpLoc Ω p (fun x ↦ ∑ j ∈ s, g j x • b j) := fun K hKΩ hK ↦
  memLp_finsetSum s (f := fun j x ↦ g j x • b j) fun j _ ↦
    (hg j K hKΩ hK).of_le_mul (c := ‖b j‖)
      ((hg j K hKΩ hK).aestronglyMeasurable.smul_const (b j))
      (Eventually.of_forall fun x ↦ by rw [norm_smul, mul_comm])

theorem memWLoc_zero : ∀ k : ℕ, MemWLoc Ω p k (fun _ : V ↦ (0 : ℝ))
  | 0 => fun _ _ _ ↦ MemLp.zero
  | k + 1 => ⟨fun _ _ _ ↦ MemLp.zero, fun v ↦ ⟨_, hasWeakLineDerivOn_zero Ω v, memWLoc_zero k⟩⟩

/-- Product rule in `W^{k,p}_loc(Ω)` with a coefficient smooth on `Ω`. -/
theorem MemWLoc.mul_contDiffOn (hΩ : IsOpen Ω) :
    ∀ {k : ℕ} {c f : V → ℝ}, ContDiffOn ℝ ∞ c Ω → MemWLoc Ω p k f →
      MemWLoc Ω p k (fun x ↦ c x * f x)
  | 0, _, _, hc, hf => MemLpLoc.mul_continuousOn hf hc.continuousOn
  | _ + 1, _, _, hc, hf => ⟨MemLpLoc.mul_continuousOn hf.1 hc.continuousOn, fun v ↦
      let ⟨_, hg, hgk⟩ := hf.2 v
      ⟨_, hg.mul_contDiffOn hΩ hc,
        (MemWLoc.mul_contDiffOn hΩ (contDiffOn_fderiv_apply hΩ hc v) hf.of_succ).add
          (MemWLoc.mul_contDiffOn hΩ hc hgk)⟩⟩

theorem MemWLoc.const_mul (hΩ : IsOpen Ω) {k : ℕ} {f : V → ℝ} (hf : MemWLoc Ω p k f) (a : ℝ) :
    MemWLoc Ω p k (fun x ↦ a * f x) :=
  hf.mul_contDiffOn hΩ (c := fun _ ↦ a) contDiffOn_const

theorem MemWLoc.finsetSum {ι : Type*} (s : Finset ι) {k : ℕ} {f : ι → V → ℝ}
    (h : ∀ j ∈ s, MemWLoc Ω p k (f j)) : MemWLoc Ω p k (fun x ↦ ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using memWLoc_zero (Ω := Ω) (p := p) k
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

end Linear

/-! ### Weak gradients from components; symmetry -/

section Grad

variable {Ω : Set V}

/-- Weak derivatives of all components `⟪H, e⟫` from those of the basis components. -/
theorem hasWeakLineDerivOn_inner_of_basis (hΩ : IsOpen Ω) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) {H : V → V} {v : V} {g : ι → V → ℝ}
    (h : ∀ j, HasWeakLineDerivOn Ω (fun x ↦ ⟪H x, b j⟫) v (g j)) (e : V) :
    HasWeakLineDerivOn Ω (fun x ↦ ⟪H x, e⟫) v (fun x ↦ ⟪∑ j, g j x • b j, e⟫) := by
  have h1 : (fun x ↦ ⟪H x, e⟫) = fun x ↦ ∑ j, ⟪b j, e⟫ * ⟪H x, b j⟫ :=
    funext fun x ↦ inner_eq_sum_basis b _ _
  have h2 : (fun x ↦ ⟪∑ j, g j x • b j, e⟫) = fun x ↦ ∑ j, ⟪b j, e⟫ * g j x :=
    funext fun x ↦ inner_sum_smul_basis b _ _
  rw [h1, h2]
  exact hasWeakLineDerivOn_finsetSum _ fun j _ ↦ (h j).const_mul hΩ _

/-- **Symmetry of weak second derivatives**: if `∂_v u = gv`, `∂_e u = ge` and `∂_v ge = h`, then
`∂_e gv = h`. -/
theorem HasWeakLineDerivOn.symm_of_hasWeakLineDerivOn {u gv ge h : V → ℝ} {v e : V}
    (hv : HasWeakLineDerivOn Ω u v gv) (he : HasWeakLineDerivOn Ω u e ge)
    (hh : HasWeakLineDerivOn Ω ge v h) : HasWeakLineDerivOn Ω gv e h := by
  refine ⟨hv.2.1, hh.2.1, fun φ hφ ↦ ?_⟩
  have h1 := hv.2.2 _ (hφ.fderiv_apply e)
  have h2 := he.2.2 _ (hφ.fderiv_apply v)
  have h3 := hh.2.2 φ hφ
  have hc : ∀ x, fderiv ℝ (fun y ↦ fderiv ℝ φ y e) x v =
      fderiv ℝ (fun y ↦ fderiv ℝ φ y v) x e := fun x ↦ fderiv_fderiv_apply_comm hφ.1 x e v
  simp only [hc] at h1
  linarith

/-- If the basis components of `H` have weak derivatives `⟪H', b j⟫` in direction `v` and
`div H = 0` weakly, then `div H' = 0` weakly. -/
theorem integral_inner_gradient_eq_zero_of_hasWeakLineDerivOn {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) {H H' : V → V} {v : V}
    (hH : ∀ j, HasWeakLineDerivOn Ω (fun x ↦ ⟪H x, b j⟫) v (fun x ↦ ⟪H' x, b j⟫))
    (heq : ∀ ψ, IsTestFunctionOn Ω ψ → ∫ x, ⟪H x, gradient ψ x⟫ = 0)
    {φ : V → ℝ} (hφ : IsTestFunctionOn Ω φ) : ∫ x, ⟪H' x, gradient φ x⟫ = 0 := by
  have hexp : ∀ (y : V) (ψ : V → ℝ) (x : V),
      ⟪y, gradient ψ x⟫ = ∑ j, ⟪y, b j⟫ * fderiv ℝ ψ x (b j) := by
    intro y ψ x
    rw [← b.sum_inner_mul_inner y (gradient ψ x)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm (gradient ψ x) (b j), inner_gradient_apply]
  have e0 := heq _ (hφ.fderiv_apply v)
  simp only [hexp] at e0 ⊢
  rw [integral_finsetSum _ fun j _ ↦
    ((hφ.fderiv_apply v).fderiv_apply (b j)).integrable_mul (hH j).1] at e0
  rw [integral_finsetSum _ fun j _ ↦ (hφ.fderiv_apply (b j)).integrable_mul (hH j).2.1]
  have hj : ∀ j, ∫ x, ⟪H x, b j⟫ * fderiv ℝ (fun y ↦ fderiv ℝ φ y v) x (b j) =
      -∫ x, ⟪H' x, b j⟫ * fderiv ℝ φ x (b j) := by
    intro j
    rw [← (hH j).2.2 _ (hφ.fderiv_apply (b j))]
    congr 1; funext x
    rw [fderiv_fderiv_apply_comm hφ.1 x v (b j)]
  simp only [hj, Finset.sum_neg_distrib] at e0
  linarith

end Grad

/-! ### The differentiated equation -/

section Deriv

variable {Ω : Set V} {A : V → V →L[ℝ] V}

/-- Weak derivatives of `⟪A G - F, z⟫` (product rule with the smooth coefficients of `A`). -/
theorem hasWeakLineDerivOn_inner_flux (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {F G gF : V → V} {g : ι → V → ℝ}
    {v z : V} (hg : ∀ m, HasWeakLineDerivOn Ω (fun x ↦ ⟪G x, b m⟫) v (g m))
    (hF : HasWeakLineDerivOn Ω (fun x ↦ ⟪F x, z⟫) v (fun x ↦ ⟪gF x, z⟫)) :
    HasWeakLineDerivOn Ω (fun x ↦ ⟪A x (G x) - F x, z⟫) v
      (fun x ↦ ⟪A x (∑ m, g m x • b m) - (gF x - fderiv ℝ A x v (G x)), z⟫) := by
  have hcoef : ∀ m, ContDiffOn ℝ ∞ (fun x ↦ ⟪A x (b m), z⟫) Ω := fun m ↦
    (hA.clm_apply contDiffOn_const).inner ℝ contDiffOn_const
  have h1 := hasWeakLineDerivOn_finsetSum Finset.univ fun m _ ↦
    (hg m).mul_contDiffOn hΩ (hcoef m)
  have h2 := (h1.add (hF.const_mul hΩ (-1)))
  refine h2.congr_ae hΩ (Eventually.of_forall fun x _ ↦ ?_)
    (Eventually.of_forall fun x hx ↦ ?_)
  · simp only [inner_sub_left]
    rw [inner_clm_apply_eq_sum_basis b (A x) (G x) z]
    ring
  · have hAx : DifferentiableAt ℝ A x :=
      (hA.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
    simp only [fderiv_inner_clm_apply hAx, Finset.sum_add_distrib, inner_sub_left]
    rw [inner_clm_sum_smul_basis b (A x), inner_clm_apply_eq_sum_basis b (fderiv ℝ A x v) (G x) z]
    ring

/-- **Differentiated equation**: `w = ∂_v u = ⟪G, v⟫` is a weak solution of
`div (A ∇w) = div (gF - (∂_v A) G)` when `gF = ∂_v F`. -/
theorem IsWeakSolutionDivOn.deriv (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω)
    (hell : ∀ K ⊆ Ω, IsCompact K → ∃ c > 0, ∀ x ∈ K, ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫)
    {F : V → V} {u : V → ℝ} {G : V → V} (hu : IsWeakSolutionDivOn Ω A F u G) (v : V)
    {gF : V → V} (hgF : ∀ e, HasWeakLineDerivOn Ω (fun x ↦ ⟪F x, e⟫) v (fun x ↦ ⟪gF x, e⟫))
    (hgF2 : MemLpLoc Ω 2 gF) :
    ∃ W : V → V, (∀ e, HasWeakLineDerivOn Ω (fun x ↦ ⟪G x, e⟫) v (fun x ↦ ⟪W x, e⟫)) ∧
      IsWeakSolutionDivOn Ω A (fun x ↦ gF x - fderiv ℝ A x v (G x)) (fun x ↦ ⟪G x, v⟫) W := by
  obtain ⟨b⟩ : Nonempty (OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V) :=
    ⟨stdOrthonormalBasis ℝ V⟩
  have hF' : ∀ e, ∃ g, HasWeakLineDerivOn Ω (fun x ↦ ⟪F x, e⟫) v g ∧ MemLpLoc Ω 2 g :=
    fun e ↦ ⟨_, hgF e, hgF2.inner_const e⟩
  have h5 : ∀ j, ∃ g, HasWeakLineDerivOn Ω (fun x ↦ ⟪G x, b j⟫) v g ∧ MemLpLoc Ω 2 g :=
    fun j ↦ hu.exists_hasWeakLineDerivOn_grad hΩ (hA.of_le (by exact_mod_cast le_top)) hell v
      hF' (b j)
  choose g hg hg2 using h5
  have hWd := hasWeakLineDerivOn_inner_of_basis hΩ b hg
  obtain ⟨hG, huL, hGL, hFL, heq⟩ := hu
  have hAd : ContinuousOn (fun x ↦ fderiv ℝ A x v) Ω :=
    (hA.continuousOn_fderiv_of_isOpen hΩ (by exact_mod_cast le_top)).clm_apply continuousOn_const
  refine ⟨fun x ↦ ∑ j, g j x • b j, hWd, ⟨fun e ↦ (hG v).symm_of_hasWeakLineDerivOn (hG e) (hWd e),
    hGL.inner_const v, MemLpLoc.finsetSum_smul _ hg2 b, hgF2.sub' (MemLpLoc.clm_apply hAd hGL),
    fun φ hφ ↦ ?_⟩⟩
  exact integral_inner_gradient_eq_zero_of_hasWeakLineDerivOn b
    (fun j ↦ hasWeakLineDerivOn_inner_flux hΩ hA b hg (hgF (b j))) heq hφ

end Deriv

/-! ### Bootstrap -/

/-- **`P(k)`**: if `u` solves `div (A ∇u) = div F` and the components of `F` are in `H^k_loc`, then
the components of `∇u` are in `H^k_loc`. -/
theorem IsWeakSolutionDivOn.memWLoc_inner {Ω : Set V} (hΩ : IsOpen Ω) {A : V → V →L[ℝ] V}
    (hA : ContDiffOn ℝ ∞ A Ω)
    (hell : ∀ K ⊆ Ω, IsCompact K → ∃ c > 0, ∀ x ∈ K, ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫) :
    ∀ (k : ℕ) {F : V → V} {u : V → ℝ} {G : V → V}, IsWeakSolutionDivOn Ω A F u G →
      (∀ e, MemWLoc Ω 2 k (fun x ↦ ⟪F x, e⟫)) → ∀ e, MemWLoc Ω 2 k (fun x ↦ ⟪G x, e⟫)
  | 0, _, _, _, hu, _, e => hu.2.2.1.inner_const e
  | k + 1, F, u, G, hu, hF, e => by
    refine ⟨hu.2.2.1.inner_const e, fun v ↦ ?_⟩
    obtain ⟨b⟩ : Nonempty (OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V) :=
      ⟨stdOrthonormalBasis ℝ V⟩
    have hFv : ∀ j, ∃ g, HasWeakLineDerivOn Ω (fun x ↦ ⟪F x, b j⟫) v g ∧ MemWLoc Ω 2 k g :=
      fun j ↦ (hF (b j)).2 v
    choose gFc hgFc hgFck using hFv
    have hgF := hasWeakLineDerivOn_inner_of_basis hΩ b hgFc
    have hgF2 : MemLpLoc Ω 2 (fun x ↦ ∑ j, gFc j x • b j) :=
      MemLpLoc.finsetSum_smul _ (fun j ↦ (hgFck j).memLpLoc) b
    obtain ⟨W, hWd, hW⟩ := hu.deriv hΩ hA hell v hgF hgF2
    have hGk : ∀ m, MemWLoc Ω 2 k (fun x ↦ ⟪G x, b m⟫) := fun m ↦
      IsWeakSolutionDivOn.memWLoc_inner hΩ hA hell k hu (fun e ↦ (hF e).of_succ) (b m)
    refine ⟨_, hWd e, IsWeakSolutionDivOn.memWLoc_inner hΩ hA hell k hW (fun e' ↦ ?_) e⟩
    have hcoef : ∀ m, ContDiffOn ℝ ∞ (fun x ↦ -⟪fderiv ℝ A x v (b m), e'⟫) Ω := fun m ↦
      ((((hA.fderiv_of_isOpen hΩ (by exact_mod_cast le_top)).clm_apply
        contDiffOn_const).clm_apply contDiffOn_const).inner ℝ contDiffOn_const).neg
    have h1 : MemWLoc Ω 2 k (fun x ↦ ∑ j, ⟪b j, e'⟫ * gFc j x) :=
      MemWLoc.finsetSum _ fun j _ ↦ (hgFck j).const_mul hΩ _
    have h2 : MemWLoc Ω 2 k (fun x ↦ ∑ m, -⟪fderiv ℝ A x v (b m), e'⟫ * ⟪G x, b m⟫) :=
      MemWLoc.finsetSum _ fun m _ ↦ (hGk m).mul_contDiffOn hΩ (hcoef m)
    have heq : (fun x ↦ ⟪(∑ j, gFc j x • b j) - fderiv ℝ A x v (G x), e'⟫) = fun x ↦
        (∑ j, ⟪b j, e'⟫ * gFc j x) + ∑ m, -⟪fderiv ℝ A x v (b m), e'⟫ * ⟪G x, b m⟫ := by
      funext x
      rw [inner_sub_left, inner_sum_smul_basis b,
        inner_clm_apply_eq_sum_basis b (fderiv ℝ A x v) (G x)]
      simp only [neg_mul, Finset.sum_neg_distrib]
      ring
    show MemWLoc Ω 2 k (fun x ↦ ⟪(∑ j, gFc j x • b j) - fderiv ℝ A x v (G x), e'⟫)
    rw [heq]
    exact h1.add h2

/-- **R6, elliptic version** (no symmetry needed): a weak solution of `div (A ∇u) = 0` with `A`
smooth and locally uniformly elliptic on `Ω` has a `C^∞` representative on `Ω`. -/
theorem exists_contDiffOn_ae_eq_of_isWeakSolutionOn_of_elliptic {Ω : Set V} (hΩ : IsOpen Ω)
    {A : V → V →L[ℝ] V} (hA : ContDiffOn ℝ ∞ A Ω)
    (hell : ∀ K ⊆ Ω, IsCompact K → ∃ c > 0, ∀ x ∈ K, ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫)
    {u : V → ℝ} {G : V → V} (hu : IsWeakSolutionOn Ω A u G) :
    ∃ ũ : V → ℝ, ContDiffOn ℝ ∞ ũ Ω ∧ ∀ᵐ x, x ∈ Ω → ũ x = u x := by
  have hu' : IsWeakSolutionDivOn Ω A (fun _ ↦ 0) u G :=
    ⟨hu.1, hu.2.1, hu.2.2.1, fun _ _ _ ↦ MemLp.zero, fun φ hφ ↦ by simpa using hu.2.2.2 φ hφ⟩
  have hGk : ∀ k e, MemWLoc Ω 2 k (fun x ↦ ⟪G x, e⟫) := fun k e ↦
    hu'.memWLoc_inner hΩ hA hell k (fun _ ↦ by simpa using memWLoc_zero (Ω := Ω) (p := 2) k) e
  refine exists_contDiffOn_ae_eq_of_memWLoc_two hΩ fun k ↦ ?_
  cases k with
  | zero => exact hu.2.1
  | succ k => exact ⟨hu.2.1, fun v ↦ ⟨_, hu.1 v, hGk k v⟩⟩

/-- **R6 (target theorem of P3)**: interior `C^∞` regularity of weak solutions of
`div (A ∇u) = 0` for smooth, symmetric, locally uniformly elliptic `A`. -/
theorem exists_contDiffOn_ae_eq_of_isWeakSolutionOn {Ω : Set V} (hΩ : IsOpen Ω)
    {A : V → V →L[ℝ] V} (hA : ContDiffOn ℝ ∞ A Ω)
    (_hsymm : ∀ x ∈ Ω, ∀ ξ η, ⟪A x ξ, η⟫ = ⟪ξ, A x η⟫)
    (hell : ∀ K ⊆ Ω, IsCompact K → ∃ c > 0, ∀ x ∈ K, ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫)
    {u : V → ℝ} {G : V → V} (hu : IsWeakSolutionOn Ω A u G) :
    ∃ ũ : V → ℝ, ContDiffOn ℝ ∞ ũ Ω ∧ ∀ᵐ x, x ∈ Ω → ũ x = u x :=
  exists_contDiffOn_ae_eq_of_isWeakSolutionOn_of_elliptic hΩ hA hell hu

end IntermediateCurvature.PDE
