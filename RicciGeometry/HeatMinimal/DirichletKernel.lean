module

public import RicciGeometry.HeatMinimal.KernelVector
public import RicciGeometry.HeatMinimal.Rellich
public import RicciGeometry.HeatMinimal.EnergyDense
public import RicciGeometry.HeatMinimal.SpectralAbs
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# The Dirichlet heat kernel: definition, symmetry, semigroup

For eigendata `E : HmEig hμ hU` of the Dirichlet resolvent on `U`:

* `hmKer_add_time`: `k^{a+r}_x = P_r k^a_x` (kernel vectors move along the semigroup);
* `hmKer_inner_eq`: `⟪k^a_x, k^b_y⟫` depends only on `a + b`;
* `hmHeatKerE E x y t := ⟪k^{t/2}_x, k^{t/2}_y⟫` (it vanishes unless `x, y ∈ U` and `t > 0`), with
  `hmHeatKerE_symm`, `hmHeatKerE_semigroup` and the representations
  `hmHeatKerE_eq_inner_sg` (`= ⟪k^a_x, P_{t-2a} k^a_y⟫`) and `hmHeatKerE_eq_rep`
  (`= (P_{t-ε} k^ε_y)~(x)`).

The kernel does not depend on the eigendata (`hmHeatKerE_eig_indep`: the semigroup is determined by
the resolvent). For precompact open `U` (and `[SigmaCompactSpace M]`) eigendata exist
(`hmEig_exists`), and `hmHeatKer hμ U` is the kernel for a chosen one (`0` if `U` is not open and
precompact); `hmHeatKer_eq` identifies it with `hmHeatKerE E` for every `E`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Manifold Bundle Filter Metric Function
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  {hμ : IsRiemannianVolume n M μ} {U : Set M} {hU : IsOpen U}

/-! ### Semigroup identities for representatives and kernel vectors -/

section Kernel

variable [SigmaCompactSpace M]

/-- `(P_{a+r} g)~ = (P_a P_r g)~` on `U`. -/
theorem hmSGRep_add_time (E : HmEig hμ hU) {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r)
    (g : HmL2 μ U) {x : M} (hx : x ∈ U) :
    hmSGRep E (a + r) g x = hmSGRep E a (hmSG E.b E.hl r g) x := by
  have har : 0 < a + r := by linarith
  obtain ⟨h1, h2⟩ := hmSGRep_spec E har g
  obtain ⟨h3, h4⟩ := hmSGRep_spec E ha (hmSG E.b E.hl r g)
  refine hm_eqOn_of_ae hμ hU h1.continuousOn h3.continuousOn ?_ hx
  have e : hmSG E.b E.hl (a + r) g = hmSG E.b E.hl a (hmSG E.b E.hl r g) := by
    rw [hmSG_add E.b E.hl ha.le hr]; rfl
  rw [e] at h2
  exact h2.trans h4.symm

/-- **Kernel vectors move along the semigroup**: `k^{a+r}_x = P_r k^a_x`. -/
theorem hmKer_add_time (E : HmEig hμ hU) {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (x : M) :
    hmKer E (a + r) x = hmSG E.b E.hl r (hmKer E a x) := by
  by_cases hx : x ∈ U
  · refine ext_inner_right ℝ fun g ↦ ?_
    have hs := hmSG_isSymmetric E.b E.hl r
    rw [hmKer_inner E (by linarith) hx, hmSGRep_add_time E ha hr g hx, ← hmKer_inner E ha hx]
    exact (hs (hmKer E a x) g).symm
  · rw [hmKer_of_notMem E _ hx, hmKer_of_notMem E _ hx, map_zero]

/-- Time can be moved from one kernel vector to the other. -/
theorem hmKer_inner_shift (E : HmEig hμ hU) {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r)
    (x y : M) : ⟪hmKer E a x, hmKer E (b + r) y⟫ = ⟪hmKer E (a + r) x, hmKer E b y⟫ := by
  rw [hmKer_add_time E hb hr, hmKer_add_time E ha hr]
  exact ((hmSG_isSymmetric E.b E.hl r) (hmKer E a x) (hmKer E b y)).symm

/-- `⟪k^a_x, k^b_y⟫` depends only on `a + b`. -/
theorem hmKer_inner_eq (E : HmEig hμ hU) {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (h : a + b = c + d) (x y : M) :
    ⟪hmKer E a x, hmKer E b y⟫ = ⟪hmKer E c x, hmKer E d y⟫ := by
  rcases le_total a c with hac | hac
  · have e1 : b = d + (c - a) := by linarith
    have e2 : c = a + (c - a) := by ring
    rw [e1, hmKer_inner_shift E ha hd (by linarith), ← e2]
  · have e1 : d = b + (a - c) := by linarith
    have e2 : a = c + (a - c) := by ring
    rw [e1, hmKer_inner_shift E hc hb (by linarith), ← e2]

/-! ### The kernel -/

/-- **The Dirichlet heat kernel of `U` for the eigendata `E`**: `p(x,y,t) = ⟪k^{t/2}_x, k^{t/2}_y⟫`.
It vanishes unless `x ∈ U`, `y ∈ U` and `t > 0` (`hmHeatKerE_eq_ite`). -/
def hmHeatKerE (E : HmEig hμ hU) (x y : M) (t : ℝ) : ℝ :=
  ⟪hmKer E (t / 2) x, hmKer E (t / 2) y⟫

open Classical in
theorem hmHeatKerE_eq_ite (E : HmEig hμ hU) (x y : M) (t : ℝ) :
    hmHeatKerE E x y t = if x ∈ U ∧ y ∈ U then ⟪hmKer E (t / 2) x, hmKer E (t / 2) y⟫ else 0 := by
  split_ifs with h
  · rfl
  · rw [not_and_or] at h
    rcases h with h | h
    · rw [hmHeatKerE, hmKer_of_notMem E _ h, inner_zero_left]
    · rw [hmHeatKerE, hmKer_of_notMem E _ h, inner_zero_right]

theorem hmHeatKerE_of_nonpos (E : HmEig hμ hU) (x y : M) {t : ℝ} (ht : t ≤ 0) :
    hmHeatKerE E x y t = 0 := by
  have h : ¬ (0 < t / 2 ∧ x ∈ U) := fun h ↦ by linarith [h.1]
  simp only [hmHeatKerE, hmKer, h, ↓reduceDIte, inner_zero_left]

/-- **Symmetry.** -/
theorem hmHeatKerE_symm (E : HmEig hμ hU) (x y : M) (t : ℝ) :
    hmHeatKerE E x y t = hmHeatKerE E y x t :=
  real_inner_comm _ _

/-- `p(x,y,t) = ⟪k^a_x, P_{t-2a} k^a_y⟫` for `0 < 2a < t`. -/
theorem hmHeatKerE_eq_inner_sg (E : HmEig hμ hU) {a t : ℝ} (ha : 0 < a) (hat : 2 * a < t)
    (x y : M) :
    hmHeatKerE E x y t = ⟪hmKer E a x, hmSG E.b E.hl (t - 2 * a) (hmKer E a y)⟫ := by
  rw [← hmKer_add_time E (r := t - 2 * a) ha (by linarith), hmHeatKerE]
  exact hmKer_inner_eq E (by linarith) (by linarith) ha (by linarith) (by ring) x y

/-- `p(x,y,t) = (P_{t-ε} k^ε_y)~(x)` for `x ∈ U`, `0 < ε < t`. -/
theorem hmHeatKerE_eq_rep (E : HmEig hμ hU) {ε t : ℝ} (hε : 0 < ε) (hεt : ε < t) {x : M}
    (hx : x ∈ U) (y : M) :
    hmHeatKerE E x y t = hmSGRep E (t - ε) (hmKer E ε y) x := by
  rw [hmHeatKerE, ← hmKer_inner E (by linarith) hx]
  exact hmKer_inner_eq E (by linarith) (by linarith) (by linarith) hε (by ring) x y

/-- As a function of `x ∈ U`, `p(·,y,t)` is a representative of `k^t_y`. -/
theorem hmHeatKerE_ae (E : HmEig hμ hU) {t : ℝ} (ht : 0 < t) (y : M) :
    (fun x ↦ hmHeatKerE E x y t) =ᵐ[μ.restrict U] ⇑(hmKer E t y) := by
  have h2 : 0 < t / 2 := by linarith
  obtain ⟨-, hae⟩ := hmSGRep_spec E h2 (hmKer E (t / 2) y)
  have e : hmSG E.b E.hl (t / 2) (hmKer E (t / 2) y) = hmKer E t y := by
    rw [← hmKer_add_time E h2 h2.le]; congr 1; ring
  rw [e] at hae
  refine EventuallyEq.trans ?_ hae
  filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
  rw [hmHeatKerE_eq_rep E h2 (by linarith) hx]
  congr 1; ring

/-- **Semigroup property.** -/
theorem hmHeatKerE_semigroup (E : HmEig hμ hU) {x y : M} {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    hmHeatKerE E x y (t + s) = ∫ z in U, hmHeatKerE E x z t * hmHeatKerE E z y s ∂μ := by
  have e1 : hmHeatKerE E x y (t + s) = ⟪hmKer E t x, hmKer E s y⟫ :=
    hmKer_inner_eq E (by linarith) (by linarith) ht hs (by ring) x y
  rw [e1, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hmHeatKerE_ae E ht x, hmHeatKerE_ae E hs y] with z h1 h2
  rw [hmHeatKerE_symm E x z t, h1, h2, real_inner_eq_mul, mul_comm]

end Kernel

/-! ### Independence of the eigendata -/

/-- The heat semigroup does not depend on the eigendata. -/
theorem hmSG_eig_indep (E E' : HmEig hμ hU) (t : ℝ) :
    hmSG E.b E.hl t = hmSG E'.b E'.hl t := by
  have hsym := hmRes_isSymmetric (hμ := hμ) hU
  have key : ∀ j, hmSG E.b E.hl t (E'.b j) = Real.exp (-E'.lam j * max t 0) • E'.b j := by
    intro j
    refine E.b.repr.injective (lp.ext (funext fun i ↦ ?_))
    simp only [hmSG, hmDiag_repr, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    have hc : (1 + E.lam i)⁻¹ * E.b.repr (E'.b j) i = (1 + E'.lam j)⁻¹ * E.b.repr (E'.b j) i := by
      have h1 := hsym (E.b i) (E'.b j)
      simp only [ContinuousLinearMap.coe_coe] at h1
      rw [E.hG i, E'.hG j, real_inner_smul_left, real_inner_smul_right] at h1
      rw [HilbertBasis.repr_apply_apply]
      exact h1
    by_cases h0 : E.b.repr (E'.b j) i = 0
    · rw [h0]; ring
    · have hne := mul_right_cancel₀ h0 hc
      have hp : 0 < 1 + E.lam i := by linarith [E.hl i]
      have hp' : 0 < 1 + E'.lam j := by linarith [E'.hl j]
      have hl : E.lam i = E'.lam j := by
        have := congrArg (·⁻¹) hne
        simp only [inv_inv] at this
        linarith
      rw [hl]
  rw [hmSG, hmDiag_eq_of_basis (b := E'.b) (hmDiag E.b _ _) _ (hmExp_bdd E'.hl t) key]
  rfl

section Indep

variable [SigmaCompactSpace M]

theorem hmSGRep_eig_indep (E E' : HmEig hμ hU) (s : ℝ) (g : HmL2 μ U) {x : M} (hx : x ∈ U) :
    hmSGRep E s g x = hmSGRep E' s g x := by
  by_cases hs : 0 < s
  · obtain ⟨h1, h2⟩ := hmSGRep_spec E hs g
    obtain ⟨h3, h4⟩ := hmSGRep_spec E' hs g
    rw [hmSG_eig_indep E E'] at h2
    exact hm_eqOn_of_ae hμ hU h1.continuousOn h3.continuousOn (h2.trans h4.symm) hx
  · simp only [hmSGRep, hs, ↓reduceDIte]

theorem hmKer_eig_indep (E E' : HmEig hμ hU) (s : ℝ) (x : M) : hmKer E s x = hmKer E' s x := by
  by_cases h : 0 < s ∧ x ∈ U
  · refine ext_inner_right ℝ fun g ↦ ?_
    rw [hmKer_inner E h.1 h.2, hmKer_inner E' h.1 h.2, hmSGRep_eig_indep E E' s g h.2]
  · simp only [hmKer, h, ↓reduceDIte]

/-- **The kernel does not depend on the eigendata.** -/
theorem hmHeatKerE_eig_indep (E E' : HmEig hμ hU) : hmHeatKerE E = hmHeatKerE E' := by
  funext x y t
  simp only [hmHeatKerE, hmKer_eig_indep E E']

end Indep

/-! ### Existence of eigendata and the kernel of `U` -/

section Exist

variable [SigmaCompactSpace M]

theorem hmL2_separable (hμ : IsRiemannianVolume n M μ) (U : Set M) :
    TopologicalSpace.SeparableSpace (HmL2 μ U) := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  have : Fact ((2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) := ⟨ENNReal.ofNat_ne_top⟩
  infer_instance

/-- **Eigendata exist** for a precompact open set. -/
theorem hmEig_exists (hμ : IsRiemannianVolume n M μ) (hU : IsOpen U)
    (hUc : IsCompact (closure U)) : Nonempty (HmEig hμ hU) := by
  have := hmL2_separable hμ U
  obtain ⟨ι, hι, b, ν, hν, hG, -⟩ := hmSpec_exists_basis (hmRes hμ hU)
    (hmRes_isCompactOperator hU hUc) (hmRes_isSymmetric hU) (hmRes_injective hU)
    (fun x ↦ by rw [hmRes_inner_self]; positivity) (hmRes_norm_le_one hU)
  have hl : ∀ i, 0 ≤ (ν i)⁻¹ - 1 := fun i ↦ by
    have := (one_le_inv₀ (hν i).1).2 (hν i).2
    linarith
  have hG' : ∀ i, hmRes hμ hU (b i) = (1 + ((ν i)⁻¹ - 1))⁻¹ • b i := fun i ↦ by
    rw [hG i, add_sub_cancel, inv_inv]
  exact ⟨HmEig.mk ι hι b (fun i ↦ (ν i)⁻¹ - 1) hl hG'⟩

/-- Chosen eigendata of a precompact open set. -/
def hmEigOf (hμ : IsRiemannianVolume n M μ) (hU : IsOpen U) (hUc : IsCompact (closure U)) :
    HmEig hμ hU :=
  Classical.choice (hmEig_exists hμ hU hUc)

open Classical in
/-- **The Dirichlet heat kernel of a precompact open set `U`** (`0` if `U` is not open with compact
closure). It equals `hmHeatKerE E` for all eigendata `E` (`hmHeatKer_eq`). -/
def hmHeatKer (hμ : IsRiemannianVolume n M μ) (U : Set M) (x y : M) (t : ℝ) : ℝ :=
  if h : IsOpen U ∧ IsCompact (closure U) then hmHeatKerE (hmEigOf hμ h.1 h.2) x y t else 0

theorem hmHeatKer_eq (hUc : IsCompact (closure U)) (E : HmEig hμ hU) :
    hmHeatKer hμ U = hmHeatKerE E := by
  funext x y t
  unfold hmHeatKer
  split_ifs with h
  · rw [hmHeatKerE_eig_indep (hmEigOf hμ h.1 h.2) E]
  · exact absurd ⟨hU, hUc⟩ h

end Exist

end RicciGeometry
