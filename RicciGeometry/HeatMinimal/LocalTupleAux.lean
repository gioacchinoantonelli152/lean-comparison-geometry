module

public import RicciGeometry.HeatConstruct.GreenRegEuclid
public import RicciGeometry.HeatConstruct.EigenDerivMain
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Weak tuples on a Euclidean ball

* `IsWeakTuple A a B J u G`: `u j ∈ H¹_loc(B)` with weak gradient `G j` (`j ≤ J`) and
  `div (A ∇u_j) = a u_{j+1}` weakly on `B` (`j < J`).
* `hmLT_reg`: interior regularity of a weak tuple (iterated two-derivative gain), and `hmLT_rep`:
  `u 0` has a `C^m` representative when `J = n + 1 + m`.
* `hmLTSub`: the space of weak tuples with `L²(B)` entries, as a closed submodule of a finite
  product of `L²(B)` spaces (`hmLTSub_isClosed`), and the dictionary between its elements and weak
  tuples of functions (`hmLT_isWeakTuple_of_mem`, `hmLT_mem_of_isWeakTuple`).
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Function Metric
open scoped Topology ContDiff RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RicciGeometry

open IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Weak tuple on `B`: `HasWeakGradOn B (u j) (G j)` for `j ≤ J` and
`∫ ⟪A (G j), ∇ψ⟫ = -∫ a u (j+1) ψ` for every test function `ψ` on `B` and `j < J`
(i.e. `div (A ∇u_j) = a u_{j+1}` weakly). -/
def IsWeakTuple (A : V → V →L[ℝ] V) (a : V → ℝ) (B : Set V) (J : ℕ)
    (u : ℕ → V → ℝ) (G : ℕ → V → V) : Prop :=
  (∀ j ≤ J, HasWeakGradOn B (u j) (G j)) ∧
    ∀ j < J, ∀ ψ : V → ℝ, IsTestFunctionOn B ψ →
      ∫ x, ⟪A x (G j x), gradient ψ x⟫ = -∫ x, a x * u (j + 1) x * ψ x

/-- **Interior regularity of a weak tuple.** For `i + d = J`, the entry `u i` is in `H^{2d}` on
every smaller concentric ball (iterated two-derivative gain `heatGReg_euclid_gain`). -/
theorem hmLT_reg {A : V → V →L[ℝ] V} {a : V → ℝ} {y₀ : V} {ε : ℝ} {J : ℕ} {u : ℕ → V → ℝ}
    {G : ℕ → V → V} (hA : ContDiffOn ℝ ∞ A (ball y₀ ε))
    (hell : ∀ K ⊆ ball y₀ ε, IsCompact K →
      ∃ c > 0, ∀ x ∈ K, ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫)
    (ha : ContDiffOn ℝ ∞ a (ball y₀ ε)) (ht : IsWeakTuple A a (ball y₀ ε) J u G)
    (hL : ∀ j ≤ J, MemLpLoc (ball y₀ ε) 2 (u j) ∧ MemLpLoc (ball y₀ ε) 2 (G j)) :
    ∀ d i, i + d = J → ∀ r, 0 < r → r < ε → MemWLoc (ball y₀ r) 2 (2 * d) (u i) := by
  intro d
  induction d with
  | zero =>
    intro i hi r _ hr
    have hi' : i ≤ J := by omega
    exact fun K hK hc ↦ (hL i hi').1 K (hK.trans (ball_subset_ball hr.le)) hc
  | succ d ih =>
    intro i hi r hr hrε
    have hiJ : i < J := by omega
    have hσ : r < (r + ε) / 2 := by linarith
    have hσε : (r + ε) / 2 < ε := by linarith
    have hσB : ball y₀ ((r + ε) / 2) ⊆ ball y₀ ε := ball_subset_ball hσε.le
    have hk := ih (i + 1) (by omega) ((r + ε) / 2) (by linarith) hσε
    have hh : MemWLoc (ball y₀ ((r + ε) / 2)) 2 (2 * d) (fun x ↦ a x * u (i + 1) x) :=
      MemWLoc.mul_contDiffOn isOpen_ball (ha.mono hσB) hk
    have hgrad : HasWeakGradOn (ball y₀ ((r + ε) / 2)) (u i) (G i) := fun v ↦
      (ht.1 i hiJ.le v).mono hσB
    have hmain := fun e' ↦ heatGReg_euclid_gain (A := A) (hA.mono hσB)
      (fun K hK hc ↦ hell K (hK.trans hσB) hc) hgrad
      (fun K hK hc ↦ (hL i hiJ.le).1 K (hK.trans hσB) hc)
      (fun K hK hc ↦ (hL i hiJ.le).2 K (hK.trans hσB) hc) hh
      (fun ψ hψ ↦ ht.2 i hiJ ψ (hψ.mono hσB)) hr hσ e'
    have hrB : ball y₀ r ⊆ ball y₀ ((r + ε) / 2) := ball_subset_ball hσ.le
    have e2 : 2 * (d + 1) = (2 * d + 1) + 1 := by ring
    rw [e2]
    exact ⟨fun K hK hc ↦ (hL i hiJ.le).1 K (hK.trans (hrB.trans hσB)) hc, fun v ↦
      ⟨fun x ↦ ⟪G i x, v⟫, (hgrad v).mono hrB, hmain v⟩⟩

end General

variable {n : ℕ}

/-- **`C^m` representative of the first entry.** For a weak tuple of length `J = n + 1 + m`, `u 0`
has a `C^m` representative on every smaller concentric ball. -/
theorem hmLT_rep {A : (𝔼 n) → (𝔼 n) →L[ℝ] (𝔼 n)} {a : (𝔼 n) → ℝ} {y₀ : 𝔼 n} {ε s : ℝ}
    {u : ℕ → (𝔼 n) → ℝ} {G : ℕ → (𝔼 n) → (𝔼 n)} (m : ℕ) (hA : ContDiffOn ℝ ∞ A (ball y₀ ε))
    (hell : ∀ K ⊆ ball y₀ ε, IsCompact K →
      ∃ c > 0, ∀ x ∈ K, ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫)
    (ha : ContDiffOn ℝ ∞ a (ball y₀ ε)) (ht : IsWeakTuple A a (ball y₀ ε) (n + 1 + m) u G)
    (hL : ∀ j ≤ n + 1 + m, MemLpLoc (ball y₀ ε) 2 (u j) ∧ MemLpLoc (ball y₀ ε) 2 (G j))
    (hs : 0 < s) (hsε : s < ε) :
    ∃ f : (𝔼 n) → ℝ, ContDiff ℝ m f ∧ ∀ᵐ y, y ∈ ball y₀ s → f y = u 0 y := by
  have hreg := hmLT_reg hA hell ha ht hL (n + 1 + m) 0 (by omega) (s + 2 * ((ε - s) / 3))
    (by linarith) (by linarith)
  exact heatEigD_chart_rep hs (t := s + (ε - s) / 3) (by linarith) (by linarith) m
    (hreg.mono (by omega))

/-! ### The Banach space of weak tuples -/

/-- The ambient product `(L²(B))^{J+1} × (L²(B; 𝔼 n))^{J+1}`, `B = ball y₀ ε`. -/
abbrev hmLTProd (n : ℕ) (y₀ : 𝔼 n) (ε : ℝ) (J : ℕ) : Type :=
  (Fin (J + 1) → Lp ℝ 2 (volume.restrict (ball y₀ ε))) ×
    (Fin (J + 1) → Lp (𝔼 n) 2 (volume.restrict (ball y₀ ε)))

/-- `L²(B)` pairing against a function vanishing off `B`, as a Lebesgue integral. -/
theorem hmLT_inner_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {y₀ : 𝔼 n}
    {ε : ℝ} (f φ : Lp E 2 (volume.restrict (ball y₀ ε))) {f' φ' : (𝔼 n) → E}
    (hf : ⇑f =ᵐ[volume.restrict (ball y₀ ε)] f') (hφ : ⇑φ =ᵐ[volume.restrict (ball y₀ ε)] φ')
    (h0 : ∀ y ∉ ball y₀ ε, φ' y = 0) :
    ⟪f, φ⟫ = ∫ y, ⟪f' y, φ' y⟫ := by
  rw [L2.inner_def]
  have e : ∫ y in ball y₀ ε, ⟪f' y, φ' y⟫ = ∫ y, ⟪f' y, φ' y⟫ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by simp [h0 y hy]
  rw [← e]
  refine integral_congr_ae ?_
  filter_upwards [hf, hφ] with y h1 h2
  rw [h1, h2]

/-- A function continuous on `B` with support inside the support of a test function on `B` is in
`L²(B)` and vanishes off `B`. -/
theorem hmLT_memLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {y₀ : 𝔼 n} {ε : ℝ}
    {ψ : (𝔼 n) → ℝ} (hψ : IsTestFunctionOn (ball y₀ ε) ψ) {g : (𝔼 n) → E}
    (hg : ContinuousOn g (ball y₀ ε)) (hs : support g ⊆ tsupport ψ) :
    MemLp g 2 (volume.restrict (ball y₀ ε)) ∧ ∀ y ∉ ball y₀ ε, g y = 0 := by
  have hts : tsupport g ⊆ ball y₀ ε :=
    (closure_minimal hs (isClosed_tsupport ψ)).trans hψ.2.2
  have hc : Continuous g := hg.continuous_of_tsupport_subset isOpen_ball hts
  have hcs : HasCompactSupport g := hψ.2.1.mono' hs
  exact ⟨(hc.memLp_of_hasCompactSupport (μ := volume) hcs).restrict _,
    fun y hy ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hy (hts h)⟩

theorem hmLT_support_fderiv {ψ : (𝔼 n) → ℝ} : support (fderiv ℝ ψ) ⊆ tsupport ψ :=
  (subset_tsupport _).trans (tsupport_fderiv_subset ℝ)

/-- Test-side functions of the weak-gradient relation. -/
theorem hmLT_test1 {y₀ : 𝔼 n} {ε : ℝ} {ψ : (𝔼 n) → ℝ} (hψ : IsTestFunctionOn (ball y₀ ε) ψ)
    (v : 𝔼 n) : MemLp (fun y ↦ fderiv ℝ ψ y v) 2 (volume.restrict (ball y₀ ε)) ∧
      ∀ y ∉ ball y₀ ε, fderiv ℝ ψ y v = 0 :=
  hmLT_memLp hψ (hψ.fderiv_apply v).continuous.continuousOn fun y hy ↦
    hmLT_support_fderiv fun h ↦ hy (by simp [h])

theorem hmLT_test2 {y₀ : 𝔼 n} {ε : ℝ} {ψ : (𝔼 n) → ℝ} (hψ : IsTestFunctionOn (ball y₀ ε) ψ)
    (v : 𝔼 n) : MemLp (fun y ↦ ψ y • v) 2 (volume.restrict (ball y₀ ε)) ∧
      ∀ y ∉ ball y₀ ε, ψ y • v = 0 :=
  hmLT_memLp hψ (hψ.continuous.smul continuous_const).continuousOn fun y hy ↦
    subset_tsupport _ fun h ↦ hy (by simp [h])

/-- Test-side functions of the equation. -/
theorem hmLT_test3 {A : (𝔼 n) → (𝔼 n) →L[ℝ] (𝔼 n)} {y₀ : 𝔼 n} {ε : ℝ}
    (hA : ContinuousOn A (ball y₀ ε)) {ψ : (𝔼 n) → ℝ} (hψ : IsTestFunctionOn (ball y₀ ε) ψ) :
    MemLp (fun y ↦ ContinuousLinearMap.adjoint (A y) (gradient ψ y)) 2
        (volume.restrict (ball y₀ ε)) ∧
      ∀ y ∉ ball y₀ ε, ContinuousLinearMap.adjoint (A y) (gradient ψ y) = 0 := by
  have hgc : Continuous (gradient ψ) :=
    (InnerProductSpace.toDual ℝ (𝔼 n)).symm.continuous.comp
      (hψ.contDiff.continuous_fderiv (by simp))
  refine hmLT_memLp hψ ((ContinuousLinearMap.adjoint.continuous.comp_continuousOn hA).clm_apply
    hgc.continuousOn) fun y hy ↦ hmLT_support_fderiv fun h ↦ hy ?_
  have : gradient ψ y = 0 := by simp [gradient, h]
  simp [this]

theorem hmLT_test4 {a : (𝔼 n) → ℝ} {y₀ : 𝔼 n} {ε : ℝ} (ha : ContinuousOn a (ball y₀ ε))
    {ψ : (𝔼 n) → ℝ} (hψ : IsTestFunctionOn (ball y₀ ε) ψ) :
    MemLp (fun y ↦ a y * ψ y) 2 (volume.restrict (ball y₀ ε)) ∧
      ∀ y ∉ ball y₀ ε, a y * ψ y = 0 :=
  hmLT_memLp hψ (ha.mul hψ.continuous.continuousOn) fun y hy ↦
    subset_tsupport _ fun h ↦ hy (by simp [h])

/-- The defining relations of the space of weak tuples, tested against `L²(B)` representatives of
the test-side functions. -/
def hmLTSet (A : (𝔼 n) → (𝔼 n) →L[ℝ] (𝔼 n)) (a : (𝔼 n) → ℝ) (y₀ : 𝔼 n) (ε : ℝ) (J : ℕ) :
    Set (hmLTProd n y₀ ε J) :=
  {x | (∀ (j : Fin (J + 1)) (v : 𝔼 n) (ψ : (𝔼 n) → ℝ), IsTestFunctionOn (ball y₀ ε) ψ →
      ∀ (φ₁ : Lp ℝ 2 (volume.restrict (ball y₀ ε))) (φ₂ : Lp (𝔼 n) 2 (volume.restrict (ball y₀ ε))),
        ⇑φ₁ =ᵐ[volume.restrict (ball y₀ ε)] (fun y ↦ fderiv ℝ ψ y v) →
        ⇑φ₂ =ᵐ[volume.restrict (ball y₀ ε)] (fun y ↦ ψ y • v) →
        ⟪x.1 j, φ₁⟫ + ⟪x.2 j, φ₂⟫ = 0) ∧
    (∀ (j : ℕ) (hj : j < J) (ψ : (𝔼 n) → ℝ), IsTestFunctionOn (ball y₀ ε) ψ →
      ∀ (φ₃ : Lp (𝔼 n) 2 (volume.restrict (ball y₀ ε))) (φ₄ : Lp ℝ 2 (volume.restrict (ball y₀ ε))),
        ⇑φ₃ =ᵐ[volume.restrict (ball y₀ ε)]
          (fun y ↦ ContinuousLinearMap.adjoint (A y) (gradient ψ y)) →
        ⇑φ₄ =ᵐ[volume.restrict (ball y₀ ε)] (fun y ↦ a y * ψ y) →
        ⟪x.2 ⟨j, by omega⟩, φ₃⟫ + ⟪x.1 ⟨j + 1, by omega⟩, φ₄⟫ = 0)}

/-- The space of weak tuples with `L²(B)` entries. -/
def hmLTSub (A : (𝔼 n) → (𝔼 n) →L[ℝ] (𝔼 n)) (a : (𝔼 n) → ℝ) (y₀ : 𝔼 n) (ε : ℝ) (J : ℕ) :
    Submodule ℝ (hmLTProd n y₀ ε J) where
  carrier := hmLTSet A a y₀ ε J
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨fun j v ψ hψ φ₁ φ₂ h1 h2 ↦ ?_, fun j hj ψ hψ φ₃ φ₄ h3 h4 ↦ ?_⟩
    · have e1 := hx1 j v ψ hψ φ₁ φ₂ h1 h2
      have e2 := hy1 j v ψ hψ φ₁ φ₂ h1 h2
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_left]
      linarith
    · have e1 := hx2 j hj ψ hψ φ₃ φ₄ h3 h4
      have e2 := hy2 j hj ψ hψ φ₃ φ₄ h3 h4
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_left]
      linarith
  zero_mem' := by
    refine ⟨fun j v ψ hψ φ₁ φ₂ h1 h2 ↦ ?_, fun j hj ψ hψ φ₃ φ₄ h3 h4 ↦ ?_⟩ <;>
      simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, inner_zero_left, add_zero]
  smul_mem' := by
    rintro c x ⟨hx1, hx2⟩
    refine ⟨fun j v ψ hψ φ₁ φ₂ h1 h2 ↦ ?_, fun j hj ψ hψ φ₃ φ₄ h3 h4 ↦ ?_⟩
    · have e1 := hx1 j v ψ hψ φ₁ φ₂ h1 h2
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, real_inner_smul_left]
      rw [← mul_add, e1, mul_zero]
    · have e1 := hx2 j hj ψ hψ φ₃ φ₄ h3 h4
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, real_inner_smul_left]
      rw [← mul_add, e1, mul_zero]

theorem hmLTSub_isClosed (A : (𝔼 n) → (𝔼 n) →L[ℝ] (𝔼 n)) (a : (𝔼 n) → ℝ) (y₀ : 𝔼 n) (ε : ℝ)
    (J : ℕ) : IsClosed ((hmLTSub A a y₀ ε J : Submodule ℝ (hmLTProd n y₀ ε J)) :
      Set (hmLTProd n y₀ ε J)) := by
  show IsClosed (hmLTSet A a y₀ ε J)
  simp only [hmLTSet, ofPred_and, ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun j ↦ isClosed_iInter fun v ↦ isClosed_iInter fun ψ ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun φ₁ ↦ isClosed_iInter fun φ₂ ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_eq ?_ continuous_const)
    (isClosed_iInter fun j ↦ isClosed_iInter fun hj ↦ isClosed_iInter fun ψ ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun φ₃ ↦ isClosed_iInter fun φ₄ ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_eq ?_ continuous_const)
  · exact (((continuous_apply j).comp continuous_fst).inner continuous_const).add
      (((continuous_apply j).comp continuous_snd).inner continuous_const)
  · exact (((continuous_apply _).comp continuous_snd).inner continuous_const).add
      (((continuous_apply _).comp continuous_fst).inner continuous_const)

end RicciGeometry
