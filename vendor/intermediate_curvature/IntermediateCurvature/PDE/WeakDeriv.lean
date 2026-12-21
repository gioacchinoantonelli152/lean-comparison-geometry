module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Weak derivatives and local Sobolev classes on a Euclidean space

`V` is a finite-dimensional real inner product space with its canonical volume (for
`EuclideanSpace ℝ (Fin n)` this is Lebesgue measure). Everything is coordinate-free: weak
derivatives are taken in a direction `v : V`.

* `IsTestFunctionOn Ω φ`: `φ` is `C^∞`, compactly supported, `tsupport φ ⊆ Ω`.
* `HasWeakLineDerivOn Ω u v g`: `u, g` are locally integrable on `Ω` and
  `∫ u · Dφ(x) v = - ∫ g · φ` for every test function `φ` on `Ω`.
* `HasWeakGradOn Ω u G`: `⟪G ·, v⟫` is the weak derivative of `u` in direction `v`, for all `v`.
* `MemLpLoc Ω p u`: `u ∈ L^p(K)` for every compact `K ⊆ Ω`.
* `MemWLoc Ω p k u`: `u ∈ W^{k,p}_loc(Ω)` (recursive: `u ∈ L^p_loc` and in every direction `u` has
  a weak derivative in `W^{k-1,p}_loc`).
* `IsWeakSolutionOn Ω A u G`: `u ∈ H¹_loc(Ω)` with weak gradient `G` and
  `∫ ⟪A x (G x), ∇φ x⟫ = 0` for all test functions `φ`, i.e. `div (A ∇u) = 0` weakly.

Main results: uniqueness of weak derivatives (`HasWeakLineDerivOn.ae_eq`), locality
(`HasWeakLineDerivOn.ae_eq_zero_of_ae_eq_zero`), classical derivatives are weak derivatives
(`hasWeakLineDerivOn_of_contDiff`), the Leibniz rule with test functions
(`HasWeakLineDerivOn.mul_testFunction`), and the corresponding closure properties of `MemWLoc`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Function
open scoped Topology ContDiff RealInnerProductSpace ENNReal

namespace IntermediateCurvature.PDE

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- `φ` is a test function on `Ω`: smooth, compactly supported, with support in `Ω`. -/
def IsTestFunctionOn (Ω : Set V) (φ : V → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-! ### Test functions -/

section TestFunction

variable {Ω : Set V} {φ χ : V → ℝ}

theorem IsTestFunctionOn.contDiff (h : IsTestFunctionOn Ω φ) : ContDiff ℝ ∞ φ := h.1

theorem IsTestFunctionOn.hasCompactSupport (h : IsTestFunctionOn Ω φ) : HasCompactSupport φ :=
  h.2.1

theorem IsTestFunctionOn.tsupport_subset (h : IsTestFunctionOn Ω φ) : tsupport φ ⊆ Ω := h.2.2

theorem IsTestFunctionOn.continuous (h : IsTestFunctionOn Ω φ) : Continuous φ := h.1.continuous

theorem IsTestFunctionOn.mono {Ω' : Set V} (h : IsTestFunctionOn Ω φ) (hΩ : Ω ⊆ Ω') :
    IsTestFunctionOn Ω' φ :=
  ⟨h.1, h.2.1, h.2.2.trans hΩ⟩

theorem isTestFunctionOn_univ {φ : V → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    IsTestFunctionOn univ φ :=
  ⟨hφ, hc, subset_univ _⟩

theorem IsTestFunctionOn.differentiable (h : IsTestFunctionOn Ω φ) : Differentiable ℝ φ :=
  h.1.differentiable (by simp)

theorem IsTestFunctionOn.fderiv_apply (h : IsTestFunctionOn Ω φ) (v : V) :
    IsTestFunctionOn Ω (fun x ↦ fderiv ℝ φ x v) :=
  ⟨(contDiff_infty_iff_fderiv.1 h.1).2.clm_apply contDiff_const, h.2.1.fderiv_apply (𝕜 := ℝ) v,
    (tsupport_fderiv_apply_subset ℝ v).trans h.2.2⟩

theorem IsTestFunctionOn.mul_right (hχ : IsTestFunctionOn Ω χ) (hφ : ContDiff ℝ ∞ φ) :
    IsTestFunctionOn Ω (fun x ↦ χ x * φ x) :=
  ⟨hχ.1.mul hφ, hχ.2.1.mul_right, tsupport_mul_subset_left.trans hχ.2.2⟩

theorem IsTestFunctionOn.mul_left (hχ : ContDiff ℝ ∞ χ) (hφ : IsTestFunctionOn Ω φ) :
    IsTestFunctionOn Ω (fun x ↦ χ x * φ x) :=
  ⟨hχ.mul hφ.1, hφ.2.1.mul_left, tsupport_mul_subset_right.trans hφ.2.2⟩

end TestFunction

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- `g` is the weak derivative of `u` in direction `v` on `Ω`. -/
def HasWeakLineDerivOn (Ω : Set V) (u : V → ℝ) (v : V) (g : V → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
    ∀ φ : V → ℝ, IsTestFunctionOn Ω φ → ∫ x, u x * fderiv ℝ φ x v = -∫ x, g x * φ x

/-- `G` is the weak gradient of `u` on `Ω`. -/
def HasWeakGradOn (Ω : Set V) (u : V → ℝ) (G : V → V) : Prop :=
  ∀ v : V, HasWeakLineDerivOn Ω u v (fun x ↦ ⟪G x, v⟫)

/-- `u ∈ L^p_loc(Ω)`: `u ∈ L^p(K)` for every compact `K ⊆ Ω`. -/
def MemLpLoc {F : Type*} [NormedAddCommGroup F] (Ω : Set V) (p : ℝ≥0∞) (u : V → F) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → MemLp u p (volume.restrict K)

/-- `u ∈ W^{k,p}_loc(Ω)`, defined recursively through weak directional derivatives. -/
def MemWLoc (Ω : Set V) (p : ℝ≥0∞) : ℕ → (V → ℝ) → Prop
  | 0, u => MemLpLoc Ω p u
  | k + 1, u => MemLpLoc Ω p u ∧ ∀ v : V, ∃ g, HasWeakLineDerivOn Ω u v g ∧ MemWLoc Ω p k g

/-- `u ∈ H¹_loc(Ω)` with weak gradient `G` is a weak solution of `div (A ∇u) = 0` on `Ω`. -/
def IsWeakSolutionOn (Ω : Set V) (A : V → V →L[ℝ] V) (u : V → ℝ) (G : V → V) : Prop :=
  HasWeakGradOn Ω u G ∧ MemLpLoc Ω 2 u ∧ MemLpLoc Ω 2 G ∧
    ∀ φ : V → ℝ, IsTestFunctionOn Ω φ → ∫ x, ⟪A x (G x), gradient φ x⟫ = 0

section TestFunctionInt

variable {Ω : Set V} {φ : V → ℝ}

/-- A locally integrable function on `Ω` times a continuous function compactly supported in `Ω`
is integrable. -/
theorem integrable_mul_of_locallyIntegrableOn {u ψ : V → ℝ} (hu : LocallyIntegrableOn u Ω)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω) :
    Integrable (fun x ↦ u x * ψ x) := by
  have hK : IsCompact (tsupport ψ) := hψc
  have h2 : IntegrableOn (fun x ↦ u x * ψ x) (tsupport ψ) :=
    (hu.integrableOn_compact_subset hψΩ hK).mul_continuousOn hψ.continuousOn hK
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 h2
  intro x hx
  exact subset_tsupport _ (right_ne_zero_of_mul hx)

theorem IsTestFunctionOn.integrable_mul {u : V → ℝ} (hφ : IsTestFunctionOn Ω φ)
    (hu : LocallyIntegrableOn u Ω) : Integrable (fun x ↦ u x * φ x) :=
  integrable_mul_of_locallyIntegrableOn hu hφ.continuous hφ.2.1 hφ.2.2

end TestFunctionInt

/-! ### Weak derivatives -/

section WeakDeriv

variable {Ω : Set V} {u u₁ u₂ g g₁ g₂ : V → ℝ} {v : V}

theorem HasWeakLineDerivOn.locallyIntegrableOn (h : HasWeakLineDerivOn Ω u v g) :
    LocallyIntegrableOn u Ω := h.1

theorem HasWeakLineDerivOn.locallyIntegrableOn_deriv (h : HasWeakLineDerivOn Ω u v g) :
    LocallyIntegrableOn g Ω := h.2.1

theorem HasWeakLineDerivOn.integral_eq (h : HasWeakLineDerivOn Ω u v g) {φ : V → ℝ}
    (hφ : IsTestFunctionOn Ω φ) : ∫ x, u x * fderiv ℝ φ x v = -∫ x, g x * φ x :=
  h.2.2 φ hφ

theorem HasWeakLineDerivOn.mono {Ω' : Set V} (h : HasWeakLineDerivOn Ω u v g) (hΩ : Ω' ⊆ Ω) :
    HasWeakLineDerivOn Ω' u v g :=
  ⟨h.1.mono_set hΩ, h.2.1.mono_set hΩ, fun φ hφ ↦ h.2.2 φ (hφ.mono hΩ)⟩

theorem HasWeakLineDerivOn.add (h₁ : HasWeakLineDerivOn Ω u₁ v g₁)
    (h₂ : HasWeakLineDerivOn Ω u₂ v g₂) :
    HasWeakLineDerivOn Ω (fun x ↦ u₁ x + u₂ x) v (fun x ↦ g₁ x + g₂ x) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ hφ ↦ ?_⟩
  have i1 := (hφ.fderiv_apply v).integrable_mul h₁.1
  have i2 := (hφ.fderiv_apply v).integrable_mul h₂.1
  have j1 := hφ.integrable_mul h₁.2.1
  have j2 := hφ.integrable_mul h₂.2.1
  simp only [add_mul]
  rw [integral_add i1 i2, integral_add j1 j2, h₁.2.2 φ hφ, h₂.2.2 φ hφ]
  ring

/-- Weak derivatives are unique almost everywhere on an open set. -/
theorem HasWeakLineDerivOn.ae_eq (hΩ : IsOpen Ω) (h₁ : HasWeakLineDerivOn Ω u v g₁)
    (h₂ : HasWeakLineDerivOn Ω u v g₂) : ∀ᵐ x, x ∈ Ω → g₁ x = g₂ x := by
  have key := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (f := fun x ↦ g₁ x - g₂ x) (h₁.2.1.sub h₂.2.1) ?_
  · filter_upwards [key] with x hx hxΩ
    exact sub_eq_zero.1 (hx hxΩ)
  intro φ hφ hc hs
  have hφ' : IsTestFunctionOn Ω φ := ⟨hφ, hc, hs⟩
  have e1 := h₁.2.2 φ hφ'
  have e2 := h₂.2.2 φ hφ'
  have i1 := hφ'.integrable_mul h₁.2.1
  have i2 := hφ'.integrable_mul h₂.2.1
  have : (fun x ↦ φ x • (g₁ x - g₂ x)) = fun x ↦ g₁ x * φ x - g₂ x * φ x := by
    ext x; simp only [smul_eq_mul]; ring
  rw [this, integral_sub i1 i2]
  linarith

/-- Locality: if `u = 0` a.e. on an open `U ⊆ Ω`, then its weak derivative vanishes a.e. on `U`. -/
theorem HasWeakLineDerivOn.ae_eq_zero_of_ae_eq_zero (h : HasWeakLineDerivOn Ω u v g)
    {U : Set V} (hU : IsOpen U) (hUΩ : U ⊆ Ω) (hu : ∀ᵐ x, x ∈ U → u x = 0) :
    ∀ᵐ x, x ∈ U → g x = 0 := by
  refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (h.2.1.mono_set hUΩ) ?_
  intro φ hφ hc hs
  have hφ' : IsTestFunctionOn Ω φ := ⟨hφ, hc, hs.trans hUΩ⟩
  have e := h.2.2 φ hφ'
  have h0 : ∫ x, u x * fderiv ℝ φ x v = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hu] with x hx
    by_cases hxU : x ∈ U
    · simp [hx hxU]
    · have hx' : x ∉ tsupport (fun y ↦ fderiv ℝ φ y v) :=
        fun hx' ↦ hxU (hs ((tsupport_fderiv_apply_subset ℝ v) hx'))
      have := image_eq_zero_of_notMem_tsupport hx'
      simp [this]
  rw [h0] at e
  have : (fun x ↦ φ x • g x) = fun x ↦ g x * φ x := by ext x; simp [mul_comm]
  rw [this]
  linarith

/-- Classical derivatives of `C¹` functions are weak derivatives. -/
theorem hasWeakLineDerivOn_of_contDiff {f : V → ℝ} (hf : ContDiff ℝ 1 f) (Ω : Set V) (v : V) :
    HasWeakLineDerivOn Ω f v (fun x ↦ fderiv ℝ f x v) := by
  have hfc : Continuous fun x ↦ fderiv ℝ f x v :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine ⟨hf.continuous.locallyIntegrable.locallyIntegrableOn _,
    hfc.locallyIntegrable.locallyIntegrableOn _, fun φ hφ ↦ ?_⟩
  have hφd := hφ.fderiv_apply v
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
    (fun x _ ↦ hf.differentiable one_ne_zero x) (fun x _ ↦ hφ.differentiable x)
  · exact (hfc.mul hφ.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left
  · exact (hf.continuous.mul hφd.continuous).integrable_of_hasCompactSupport hφd.2.1.mul_left
  · exact (hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left

/-- **Leibniz rule** with a test function: `∂_v (χ u) = (∂_v χ) u + χ ∂_v u`, globally. -/
theorem HasWeakLineDerivOn.mul_testFunction (h : HasWeakLineDerivOn Ω u v g) {χ : V → ℝ}
    (hχ : IsTestFunctionOn Ω χ) :
    HasWeakLineDerivOn univ (fun x ↦ χ x * u x) v
      (fun x ↦ fderiv ℝ χ x v * u x + χ x * g x) := by
  have hχd := hχ.fderiv_apply v
  have i_u : Integrable (fun x ↦ χ x * u x) := by
    have := hχ.integrable_mul h.1
    simpa [mul_comm] using this
  have i_g : Integrable (fun x ↦ fderiv ℝ χ x v * u x + χ x * g x) := by
    have a := hχd.integrable_mul h.1
    have b := hχ.integrable_mul h.2.1
    refine (a.add b).congr (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply]
    ring
  refine ⟨i_u.locallyIntegrable.locallyIntegrableOn _, i_g.locallyIntegrable.locallyIntegrableOn _,
    fun φ hφ ↦ ?_⟩
  have hψ : IsTestFunctionOn Ω (fun x ↦ χ x * φ x) := hχ.mul_right hφ.1
  have hψ2 : IsTestFunctionOn Ω (fun x ↦ fderiv ℝ χ x v * φ x) := hχd.mul_right hφ.1
  have e := h.2.2 _ hψ
  have hd : ∀ x, fderiv ℝ (fun y ↦ χ y * φ y) x v =
      fderiv ℝ χ x v * φ x + χ x * fderiv ℝ φ x v := by
    intro x
    rw [fderiv_fun_mul (hχ.differentiable x) (hφ.differentiable x)]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have I1 := (hψ.fderiv_apply v).integrable_mul h.1
  have I2 := hψ2.integrable_mul h.1
  have I3 := hψ.integrable_mul h.2.1
  have A : (fun x ↦ χ x * u x * fderiv ℝ φ x v) = fun x ↦
      u x * fderiv ℝ (fun y ↦ χ y * φ y) x v - u x * (fderiv ℝ χ x v * φ x) := by
    ext x; rw [hd]; ring
  have B : (fun x ↦ (fderiv ℝ χ x v * u x + χ x * g x) * φ x) = fun x ↦
      u x * (fderiv ℝ χ x v * φ x) + g x * (χ x * φ x) := by
    ext x; ring
  rw [A, B, integral_sub I1 I2, integral_add I2 I3, e]
  ring

end WeakDeriv

/-! ### Local Sobolev classes -/

section Sobolev

variable {Ω : Set V} {p : ℝ≥0∞}

theorem MemLpLoc.locallyIntegrableOn (hΩ : IsOpen Ω) {u : V → ℝ} (h : MemLpLoc Ω 1 u) :
    LocallyIntegrableOn u Ω :=
  (locallyIntegrableOn_iff hΩ.isLocallyClosed).2 fun K hKΩ hK ↦
    memLp_one_iff_integrable.1 (h K hKΩ hK)

theorem MemLpLoc.mono_exponent {F : Type*} [NormedAddCommGroup F] {q : ℝ≥0∞} {u : V → F}
    (h : MemLpLoc Ω p u) (hqp : q ≤ p) : MemLpLoc Ω q u := fun K hKΩ hK ↦ by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  exact (h K hKΩ hK).mono_exponent hqp

theorem MemLpLoc.add {u₁ u₂ : V → ℝ} (h₁ : MemLpLoc Ω p u₁) (h₂ : MemLpLoc Ω p u₂) :
    MemLpLoc Ω p (fun x ↦ u₁ x + u₂ x) := fun K hKΩ hK ↦ (h₁ K hKΩ hK).add (h₂ K hKΩ hK)

theorem memLpLoc_one_of_integrable {u : V → ℝ} (h : Integrable u) : MemLpLoc Ω 1 u :=
  fun _ _ _ ↦ memLp_one_iff_integrable.2 h.integrableOn

theorem MemWLoc.memLpLoc : ∀ {k : ℕ} {u : V → ℝ}, MemWLoc Ω p k u → MemLpLoc Ω p u
  | 0, _, h => h
  | _ + 1, _, h => h.1

theorem MemWLoc.of_succ : ∀ {k : ℕ} {u : V → ℝ}, MemWLoc Ω p (k + 1) u → MemWLoc Ω p k u
  | 0, _, h => h.1
  | _ + 1, _, h => ⟨h.1, fun v ↦
      let ⟨g, hg, hgk⟩ := h.2 v
      ⟨g, hg, hgk.of_succ⟩⟩

theorem MemWLoc.mono {k l : ℕ} {u : V → ℝ} (h : MemWLoc Ω p l u) (hkl : k ≤ l) :
    MemWLoc Ω p k u := by
  induction l with
  | zero => obtain rfl : k = 0 := by omega
            exact h
  | succ l ih =>
    rcases Nat.lt_or_ge k (l + 1) with hk | hk
    · exact ih h.of_succ (by omega)
    · obtain rfl : k = l + 1 := by omega
      exact h

theorem MemWLoc.add : ∀ {k : ℕ} {u₁ u₂ : V → ℝ}, MemWLoc Ω p k u₁ → MemWLoc Ω p k u₂ →
    MemWLoc Ω p k (fun x ↦ u₁ x + u₂ x)
  | 0, _, _, h₁, h₂ => MemLpLoc.add h₁ h₂
  | _ + 1, _, _, h₁, h₂ => ⟨MemLpLoc.add h₁.1 h₂.1, fun v ↦
      let ⟨_, hg₁, hk₁⟩ := h₁.2 v
      let ⟨_, hg₂, hk₂⟩ := h₂.2 v
      ⟨_, hg₁.add hg₂, hk₁.add hk₂⟩⟩

theorem MemWLoc.mono_exponent {q : ℝ≥0∞} (hqp : q ≤ p) :
    ∀ {k : ℕ} {u : V → ℝ}, MemWLoc Ω p k u → MemWLoc Ω q k u
  | 0, _, h => MemLpLoc.mono_exponent h hqp
  | _ + 1, _, h => ⟨MemLpLoc.mono_exponent h.1 hqp, fun v ↦
      let ⟨g, hg, hgk⟩ := h.2 v
      ⟨g, hg, hgk.mono_exponent hqp⟩⟩

/-- Leibniz: a `W^{k,1}_loc(Ω)` function times a test function on `Ω` is in `W^{k,1}(V)` (globally,
with compact support). -/
theorem MemWLoc.mul_testFunction (hΩ : IsOpen Ω) :
    ∀ {k : ℕ} {u χ : V → ℝ}, MemWLoc Ω 1 k u → IsTestFunctionOn Ω χ →
      MemWLoc univ 1 k (fun x ↦ χ x * u x)
  | 0, u, χ, h, hχ => by
      have := hχ.integrable_mul (h.locallyIntegrableOn hΩ)
      exact memLpLoc_one_of_integrable (by simpa [mul_comm] using this)
  | k + 1, u, χ, h, hχ => by
      refine ⟨?_, fun v ↦ ?_⟩
      · have := hχ.integrable_mul (MemLpLoc.locallyIntegrableOn hΩ h.1)
        exact memLpLoc_one_of_integrable (by simpa [mul_comm] using this)
      · obtain ⟨g, hg, hgk⟩ := h.2 v
        exact ⟨_, hg.mul_testFunction hχ,
          (MemWLoc.mul_testFunction hΩ h.of_succ (hχ.fderiv_apply v)).add
            (MemWLoc.mul_testFunction hΩ hgk hχ)⟩

/-- Smooth compactly supported functions belong to every `W^{k,1}(V)`. -/
theorem memWLoc_of_contDiff_hasCompactSupport :
    ∀ {k : ℕ} {f : V → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f → MemWLoc univ 1 k f
  | 0, _, hf, hc => memLpLoc_one_of_integrable (hf.continuous.integrable_of_hasCompactSupport hc)
  | k + 1, f, hf, hc =>
      ⟨memLpLoc_one_of_integrable (hf.continuous.integrable_of_hasCompactSupport hc), fun v ↦
        ⟨_, hasWeakLineDerivOn_of_contDiff (hf.of_le (by simp)) univ v,
          memWLoc_of_contDiff_hasCompactSupport
            ((contDiff_infty_iff_fderiv.1 hf).2.clm_apply contDiff_const)
            (hc.fderiv_apply (𝕜 := ℝ) v)⟩⟩

end Sobolev

end IntermediateCurvature.PDE
