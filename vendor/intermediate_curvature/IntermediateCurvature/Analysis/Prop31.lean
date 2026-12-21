module

public import IntermediateCurvature.Analysis.Prop31Aux
public import IntermediateCurvature.Statement.ExistsIsAdaptedBasis
public import IntermediateCurvature.Statement.IntermediateCurvatureGE

/-!
# Proposition 3.1 (the obstruction for splitting maps under positive intermediate curvature)

Paper (§3, Proposition 3.1): for `n ≥ 2`, `0 ≤ m ≤ n - 2` there
are `η(n,m), C(n,m) > 0` such that if `Ric ≥ -κ² r⁻²` (`0 ≤ κ ≤ 1`) and `C_{m+1} ≥ σ²` on
`B_{2r}(x)` and there are harmonic `u¹, …, u^{m+1}` on `B_{4r}(x)` with `|∇u^a| ≤ C(n)` on
`B_{2r}(x)` and (5) for some `η ≤ η(n,m)`, then `σ² r² ≤ C(n,m)`.

This file proves the **core estimate** `prop31_core`, with the Ricci lower bound replaced by
the volume doubling `Vol B_{2r}(x) ≤ D Vol B_r(x)` that it is used for (paper: "Bishop–Gromov
gives `Vol B_r(x) ≥ c(n) Vol B_{2r}(x)`"), for globally smooth `u` (harmonicity and the gradient
bound are not used). Constants: `η = etaCore D = 1/(32 D)`,
`C = CCore n k D` (explicit in `n`, `k = m + 1`, `D` and the universe-free matrix bound
`matBound k`).

## Proof (paper (9)–(12), basis-free)

With `θ_a = ∇u^a`, `G = (⟪θ_a, θ_b⟫)`, `P = G⁻¹`, the cutoff `f` of `exists_smooth_cutoff`
(`f = 1` on `B̄_r`, `tsupport f ⊆ B_{2r}`, `|∇f| ≤ 4/r`) and the matrix cutoffs `χ = chiM(G)`,
`χ' = chiM'(G)` (`η₀ = 1/4`), put `s = f χ` and

`X_a = Σ_b s P_ba θ_b`, `Y_a = s θ_a`, `V_d = Σ_b χ' P_bd θ_b` (all `C^∞`, `X_a, Y_a` supported
in `tsupport f`).

Pointwise (`gram_field_identity`, `two_mul_intermediateSum_eq_gram`, `χ' = 1` on `supp χ`):
`2 Σ_a Ric(X_a, Y_a) - Σ_{c,d} ⟪R(X_c, V_d) θ_d, Y_c⟫ = 2 s² C_k(span θ) ≥ 2 σ² s²`.
Integrating with `integral_ricci` and `integral_inner_curvField`, the right-hand sides
are bounded by `C (|∇f| + Σ|Hess u^a|)²` on `B_{2r}` (`norm_cov_termField_le`,
`abs_curvQ_le`), whence `2σ² ∫ s² ≤ C (32 + 2kη) r⁻² Vol B_{2r}` by (5). Markov and doubling give
`∫ s² ≥ Vol(B_r ∩ {|G - I|² ≤ 1/16}) ≥ Vol B_{2r} / (2D)`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function VectorField MeasureTheory Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

section Defs

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

variable (n M) in
/-- `C_r ≥ κ` at the points of `S` (Definition 1.1, localized to `S`). -/
def IntermediateCurvatureGEOn (r : ℕ) (κ : ℝ) (S : Set M) : Prop :=
  ∀ x ∈ S, ∀ W : Submodule ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x), Module.finrank ℝ W = r →
    ∀ e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x), IsAdaptedBasis e W r →
      κ ≤ intermediateSum x e r

lemma IntermediateCurvatureGE.on {r : ℕ} {κ : ℝ} (h : IntermediateCurvatureGE n M r κ)
    (S : Set M) : IntermediateCurvatureGEOn n M r κ S :=
  fun x _ W hW e he ↦ h x W hW e he

/-- The integrand of (5): `|G - I|² + r² Σ_a |Hess u^a|²` (Hilbert–Schmidt norms). -/
def splitExcess {k : ℕ} (u : Fin k → M → ℝ) (r : ℝ) (y : M) : ℝ :=
  defectSq (gramField (E := 𝔼 n) u y) + r ^ 2 * ∑ a, hsNormSq (rhess (𝔼 n) (u a) y)

/-- The integral bound (5) of Proposition 2.2:
`∫_{B_{2r}(x)} (|G - I|² + r² Σ_a |Hess u^a|²) ≤ η Vol B_{2r}(x)` (as a lower Lebesgue integral of
the nonnegative integrand, so that no integrability assumption is hidden). Since
`0 < Vol B_{2r}(x) < ∞` for the Riemannian volume, this is equivalent to the paper's average form
`⨍_{B_{2r}(x)} (…) ≤ η`. -/
def SplittingBound [MeasurableSpace M] (μ : Measure M) {k : ℕ} (u : Fin k → M → ℝ) (x : M)
    (r η : ℝ) : Prop :=
  ∫⁻ y in eball x (ENNReal.ofReal (2 * r)), ENNReal.ofReal (splitExcess (n := n) u r y) ∂μ ≤
    ENNReal.ofReal η * μ (eball x (ENNReal.ofReal (2 * r)))

end Defs

/-! ### Constants -/

/-- `C_t = (8k² + 3) B`: covariant derivative bound of the basic fields. -/
def termConst (k : ℕ) : ℝ := (8 * k ^ 2 + 3) * matBound k

/-- Pointwise constant of the integrands of W1 and W2. -/
def fieldConst (n k : ℕ) : ℝ :=
  (n ^ 2 + n) * k * termConst k ^ 2 + 8 * k ^ 2 * matBound k ^ 2 * termConst k * (n + 2)

/-- `η(D) = 1/(32 D)` (with `η₀ = 1/4`: `η ≤ η₀²/(2D)`). -/
def etaCore (D : ℝ) : ℝ := 1 / (32 * D)

/-- The constant of the core estimate. -/
def CCore (n k : ℕ) (D : ℝ) : ℝ := D * ((2 * k + k ^ 2) * (32 + 2 * k) * fieldConst n k)

lemma termConst_nonneg (k : ℕ) : 0 ≤ termConst k :=
  mul_nonneg (by positivity) (matBound_nonneg k)

lemma fieldConst_nonneg (n k : ℕ) : 0 ≤ fieldConst n k := by
  have := termConst_nonneg k
  have := matBound_nonneg k
  unfold fieldConst; positivity

/-! ### Properties of the matrix functions -/

lemma matFun_props {k : ℕ} (i : Option (Bool × Fin k × Fin k)) :
    ContDiff ℝ ∞ (matFun k i) ∧ (∀ A, |matFun k i A| ≤ matBound k) ∧
      (∀ A, ‖fderiv ℝ (matFun k i) A‖ ≤ matBound k) ∧
      (∀ A, matFun k i A ≠ 0 → defectSq A ≤ 1 / 4) ∧
      (∀ A, fderiv ℝ (matFun k i) A ≠ 0 → defectSq A ≤ 1 / 4) :=
  ⟨contDiff_matFun i, abs_matFun_le i, norm_fderiv_matFun_le i,
    fun _ h ↦ (defectSq_lt_of_matFun_ne_zero h).le, fun _ h ↦ defectSq_le_of_fderiv_matFun_ne_zero h⟩


/-! ### A finite-dimensional bound for the Bochner integrand -/

section BochnerBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local notation "cov" => CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M

/-- `|div X div Y - tr(∇Y ∘ ∇X)| ≤ (N² + N) ‖∇X‖ ‖∇Y‖`, `N = dim E`. -/
lemma abs_bochner_integrand_le (X Y : Π x : M, TangentSpace 𝓘(ℝ, E) x) (z : M) :
    |rdiv X z * rdiv Y z - covTraceComp X Y z| ≤
      ((Module.finrank ℝ E : ℝ) ^ 2 + Module.finrank ℝ E) * ‖cov X z‖ * ‖cov Y z‖ := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have h1 : |rdiv X z| ≤ N * ‖cov X z‖ := abs_trace_le (cov X z)
  have h2 : |rdiv Y z| ≤ N * ‖cov Y z‖ := abs_trace_le (cov Y z)
  have h3 : |covTraceComp X Y z| ≤ N * ‖cov Y z ∘L cov X z‖ := abs_trace_le (cov Y z ∘L cov X z)
  have h4 := ContinuousLinearMap.opNorm_comp_le (cov Y z) (cov X z)
  have hX := ContinuousLinearMap.opNorm_nonneg (cov X z)
  have hY := ContinuousLinearMap.opNorm_nonneg (cov Y z)
  have hn0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  calc |rdiv X z * rdiv Y z - covTraceComp X Y z|
      ≤ |rdiv X z| * |rdiv Y z| + |covTraceComp X Y z| := by
        rw [← abs_mul]; exact abs_sub _ _
    _ ≤ (N * ‖cov X z‖) * (N * ‖cov Y z‖) + N * (‖cov Y z‖ * ‖cov X z‖) :=
        add_le_add (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
          (h3.trans (mul_le_mul_of_nonneg_left h4 hn0))
    _ = (N ^ 2 + N) * ‖cov X z‖ * ‖cov Y z‖ := by ring

end BochnerBound

/-! ### The core estimate -/

section Core

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

local instance instC1Prop31 : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "cov" => CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M

lemma continuous_ricci_of {X Y : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} (hX : CMDiff 2 (T% X))
    (hY : CMDiff 2 (T% Y)) : Continuous fun z ↦ (curvTensor z).ricci (X z) (Y z) := by
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hX1 : CMDiff 1 (T% X) := hX.of_le (by norm_num)
  have hAC : CMDiff 1 (T% (fun y ↦ cov Y y (X y))) := fun z ↦ IsC2.cov (hX z) (hY z)
  have hBC : CMDiff 1 (T% (rdiv Y • X)) := fun z ↦ (contMDiffAt_rdiv hY z).smul_section (hX1 z)
  have h : (fun z ↦ (curvTensor z).ricci (X z) (Y z)) = fun z ↦
      rdiv (fun y ↦ cov Y y (X y)) z - rdiv (rdiv Y • X) z + rdiv X z * rdiv Y z -
        covTraceComp X Y z := funext fun z ↦ ricci_eq_bochner hX hY z
  rw [h]
  exact (((continuous_rdiv hAC).sub (continuous_rdiv hBC)).add
    ((continuous_rdiv hX1).mul (continuous_rdiv (hY.of_le (by norm_num))))).sub
    (continuous_trace_cov_comp hX hY)

lemma continuous_inner_curvField_of {X Y Z W : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x}
    (hX : CMDiff 2 (T% X)) (hY : CMDiff 2 (T% Y)) (hZ : CMDiff 2 (T% Z)) (hW : CMDiff 2 (T% W)) :
    Continuous fun z ↦ ⟪curvField M X Y Z z, W z⟫ := by
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hX1 : CMDiff 1 (T% X) := hX.of_le (by norm_num)
  have hY1 : CMDiff 1 (T% Y) := hY.of_le (by norm_num)
  have hAC : CMDiff 1 (T% ((fun y ↦ ⟪cov Z y (Y y), W y⟫) • X)) := fun z ↦
    (contMDiffAt_inner_two (IsC2.cov (hY z) (hZ z)) ((hW z).of_le (by norm_num))).smul_section
      (hX1 z)
  have hBC : CMDiff 1 (T% ((fun y ↦ ⟪cov Z y (X y), W y⟫) • Y)) := fun z ↦
    (contMDiffAt_inner_two (IsC2.cov (hX z) (hZ z)) ((hW z).of_le (by norm_num))).smul_section
      (hY1 z)
  have h : (fun z ↦ ⟪curvField M X Y Z z, W z⟫) = fun z ↦
      rdiv ((fun y ↦ ⟪cov Z y (Y y), W y⟫) • X) z -
        rdiv ((fun y ↦ ⟪cov Z y (X y), W y⟫) • Y) z + curvQ X Y Z W z :=
    funext fun z ↦ inner_curvField_eq (hX z) (hY z) (hZ z) (hW z)
  rw [h]
  exact ((continuous_rdiv hAC).sub (continuous_rdiv hBC)).add
    (continuous_curvQ hX hY hZ hW (continuous_rdiv hX1) (continuous_rdiv hY1))


/-! #### The vector fields of the proof -/

variable {k : ℕ}

variable (n) in
/-- `X_a = Σ_b (f · χ(G) (G⁻¹)_ba) θ_b`. -/
def fX (u : Fin k → M → ℝ) (f : M → ℝ) (a : Fin k) : Π y : M, TangentSpace 𝓘(ℝ, 𝔼 n) y :=
  ∑ b, termField (E := 𝔼 n) u f (matFun k (some (false, b, a))) b

variable (n) in
/-- `Y_a = f χ(G) θ_a`. -/
def fY (u : Fin k → M → ℝ) (f : M → ℝ) (a : Fin k) : Π y : M, TangentSpace 𝓘(ℝ, 𝔼 n) y :=
  termField (E := 𝔼 n) u f (matFun k none) a

variable (n) in
/-- `V_d = Σ_b χ'(G) (G⁻¹)_bd θ_b`. -/
def fV (u : Fin k → M → ℝ) (d : Fin k) : Π y : M, TangentSpace 𝓘(ℝ, 𝔼 n) y :=
  ∑ b, termField (E := 𝔼 n) u (fun _ ↦ 1) (matFun k (some (true, b, d))) b

variable (n) in
/-- The curvature integrand `2 Σ_a Ric(X_a, Y_a) - Σ_{c,d} ⟪R(X_c, V_d) θ_d, Y_c⟫`. -/
def kxFun (u : Fin k → M → ℝ) (f : M → ℝ) (z : M) : ℝ :=
  2 * ∑ a, (curvTensor z).ricci (fX n u f a z) (fY n u f a z) -
    ∑ c, ∑ d, ⟪curvField M (fX n u f c) (fV n u d) (rgrad (E := 𝔼 n) (u d)) z, fY n u f c z⟫

variable (n) in
/-- The Bochner integrand of `X_a, Y_a`. -/
def w1Fun (u : Fin k → M → ℝ) (f : M → ℝ) (a : Fin k) (z : M) : ℝ :=
  rdiv (fX n u f a) z * rdiv (fY n u f a) z - covTraceComp (fX n u f a) (fY n u f a) z

variable (n) in
/-- The four-field integrand of `X_c, V_d, θ_d, Y_c`. -/
def qFun (u : Fin k → M → ℝ) (f : M → ℝ) (c d : Fin k) (z : M) : ℝ :=
  curvQ (fX n u f c) (fV n u d) (rgrad (E := 𝔼 n) (u d)) (fY n u f c) z

lemma contMDiff_sum_fields (Z : Fin k → Π y : M, TangentSpace 𝓘(ℝ, 𝔼 n) y) (m : ℕ)
    (hZ : ∀ b, CMDiff m (T% (Z b))) : CMDiff m (T% (∑ b, Z b)) := by
  have := ContMDiff.sum_section (s := Finset.univ) (t := fun b y ↦ Z b y) fun b _ ↦ hZ b
  simpa only [Finset.sum_apply] using this

lemma contMDiff_fX {u : Fin k → M → ℝ} (hu : ∀ a, CMDiff ∞ (u a)) {f : M → ℝ}
    (hf : CMDiff ∞ f) (a : Fin k) (m : ℕ) : CMDiff m (T% (fX n u f a)) :=
  contMDiff_sum_fields _ m fun b ↦ contMDiff_termField hu hf (contDiff_matFun _) b m

lemma contMDiff_fY {u : Fin k → M → ℝ} (hu : ∀ a, CMDiff ∞ (u a)) {f : M → ℝ}
    (hf : CMDiff ∞ f) (a : Fin k) (m : ℕ) : CMDiff m (T% (fY n u f a)) :=
  contMDiff_termField hu hf (contDiff_matFun _) a m

lemma contMDiff_fV {u : Fin k → M → ℝ} (hu : ∀ a, CMDiff ∞ (u a)) (d : Fin k) (m : ℕ) :
    CMDiff m (T% (fV n u d)) :=
  contMDiff_sum_fields _ m fun b ↦ contMDiff_termField hu contMDiff_const (contDiff_matFun _) b m

lemma fX_apply (u : Fin k → M → ℝ) (f : M → ℝ) (a : Fin k) (z : M) :
    fX n u f a z = ∑ b, (f z * chiM (gramField (E := 𝔼 n) u z) *
      (Matrix.of (gramField (E := 𝔼 n) u z))⁻¹ b a) • rgrad (E := 𝔼 n) (u b) z := by
  simp only [fX, Finset.sum_apply, termField_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1
  simp only [matFun, psiM]
  ring

lemma fY_apply (u : Fin k → M → ℝ) (f : M → ℝ) (a : Fin k) (z : M) :
    fY n u f a z = (f z * chiM (gramField (E := 𝔼 n) u z)) • rgrad (E := 𝔼 n) (u a) z := rfl

lemma fV_apply (u : Fin k → M → ℝ) (d : Fin k) (z : M) :
    fV n u d z = ∑ b, (chiM' (gramField (E := 𝔼 n) u z) *
      (Matrix.of (gramField (E := 𝔼 n) u z))⁻¹ b d) • rgrad (E := 𝔼 n) (u b) z := by
  simp only [fV, Finset.sum_apply, termField_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1
  simp only [matFun, psiM', one_mul]

lemma fX_eq_zero {u : Fin k → M → ℝ} {f : M → ℝ} {z : M} (hz : f z = 0) (a : Fin k) :
    fX n u f a z = 0 := by
  simp [fX_apply, hz]

lemma fY_eq_zero {u : Fin k → M → ℝ} {f : M → ℝ} {z : M} (hz : f z = 0) (a : Fin k) :
    fY n u f a z = 0 := by
  simp [fY_apply, hz]

/-! #### The pointwise lower bound -/

/-- **Pointwise lower bound** (paper (8) with the curvature hypothesis):
`2σ² (f χ)² ≤ 2 Σ_a Ric(X_a, Y_a) - Σ_{c,d} ⟪R(X_c, V_d) θ_d, Y_c⟫`. -/
theorem two_mul_sq_le_kxFun {u : Fin k → M → ℝ} (hu : ∀ a, CMDiff ∞ (u a)) {f : M → ℝ}
    (hf : CMDiff ∞ f) {σ : ℝ} {S : Set M} (hcurv : IntermediateCurvatureGEOn n M k (σ ^ 2) S)
    (hfS : ∀ z, f z ≠ 0 → z ∈ S) (z : M) :
    2 * σ ^ 2 * (f z * chiM (gramField (E := 𝔼 n) u z)) ^ 2 ≤ kxFun n u f z := by
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  set G := gramField (E := 𝔼 n) u z with hG
  set θ : Fin k → TangentSpace 𝓘(ℝ, 𝔼 n) z := fun a ↦ rgrad (E := 𝔼 n) (u a) z with hθ
  set P := (Matrix.of G)⁻¹ with hP
  set s := f z * chiM G with hs
  have hRz : ∀ c d, curvField M (fX n u f c) (fV n u d) (rgrad (E := 𝔼 n) (u d)) z =
      (curvTensor z).toFun (fX n u f c z) (fV n u d z) (rgrad (E := 𝔼 n) (u d) z) := fun c d ↦
    curvField_eq_curvVec ((contMDiff_fX hu hf c 2) z) ((contMDiff_fV hu d 2) z)
      ((contMDiff_rgrad_nat (hu d) 2) z)
  have hXz : ∀ a, fX n u f a z = ∑ b, (s * P b a) • θ b := fun a ↦ fX_apply u f a z
  have hYz : ∀ a, fY n u f a z = s • θ a := fun a ↦ rfl
  have hVz : ∀ d, fV n u d z = ∑ b, (chiM' G * P b d) • θ b := fun d ↦ fV_apply u d z
  have hK' : kxFun n u f z = s ^ 2 * (2 * ∑ a, ∑ b, P a b * (ricciₗ (curvTensor (E := 𝔼 n) z)) (θ a) (θ b) -
      chiM' G * ∑ a, ∑ b, ∑ c, ∑ d, P a c * P b d *
        ⟪(curvTensor (E := 𝔼 n) z).toFun (θ a) (θ b) (θ d), θ c⟫) := by
    rw [← gram_field_identity (curvTensor (E := 𝔼 n) z).toFun (ricciₗ (curvTensor (E := 𝔼 n) z)) θ P s
      (chiM' G)]
    simp only [kxFun, hRz, hXz, hYz, hVz]
    rfl
  rw [hK']
  by_cases hs0 : s = 0
  · simp [hs0]
  have hf0 : f z ≠ 0 := left_ne_zero_of_mul hs0
  have hχ0 : chiM G ≠ 0 := right_ne_zero_of_mul hs0
  have hχ' : chiM' G = 1 := chiM'_eq_one_of_chiM_ne_zero hχ0
  have hdet : (Matrix.of G).det ≠ 0 :=
    det_ne_zero_of_defectSq_lt_one ((defectSq_lt_of_chiM_ne_zero hχ0).trans (by norm_num))
  have hgram : Matrix.gram ℝ θ = Matrix.of G := rfl
  have hli : LinearIndependent ℝ θ :=
    linearIndependent_of_det_gram_ne_zero _ (by rw [hgram]; exact hdet)
  set W := Submodule.span ℝ (Set.range θ) with hWdef
  have hW : Module.finrank ℝ W = k := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  obtain ⟨e, he⟩ := exists_isAdaptedBasis W hW
  have hσ := hcurv z (hfS z hf0) W hW e he
  have hgr := two_mul_intermediateSum_eq_gram z e he θ hli rfl
  have hbr : 2 * ∑ a, ∑ b, P a b * (ricciₗ (curvTensor (E := 𝔼 n) z)) (θ a) (θ b) -
      chiM' G * ∑ a, ∑ b, ∑ c, ∑ d, P a c * P b d *
        ⟪(curvTensor (E := 𝔼 n) z).toFun (θ a) (θ b) (θ d), θ c⟫ =
      2 * intermediateSum z e k := by
    rw [hχ', one_mul, hgr]
    rfl
  rw [hbr]
  nlinarith [sq_nonneg s]

/-! #### Pointwise upper bounds -/

/-- The universal field bounds at `z`: `‖X_a‖ ≤ 2kB`, `‖∇X_a‖ ≤ k C_t (g + H)`, etc., where
`g = ‖df‖` and `H = Σ_a ‖Hess u^a‖`. -/
lemma field_bounds {u : Fin k → M → ℝ} (hu : ∀ a, CMDiff ∞ (u a)) {f : M → ℝ}
    (hf : CMDiff ∞ f) (hf1 : ∀ z, |f z| ≤ 1) (z : M) :
    (∀ a, ‖fX n u f a z‖ ≤ k * (2 * matBound k)) ∧
    (∀ a, ‖CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M (fX n u f a) z‖ ≤
      k * (termConst k * (‖mvfderiv 𝓘(ℝ, 𝔼 n) f z‖ + hessSum (E := 𝔼 n) u z))) ∧
    (∀ a, ‖fY n u f a z‖ ≤ 2 * matBound k) ∧
    (∀ a, ‖CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M (fY n u f a) z‖ ≤
      termConst k * (‖mvfderiv 𝓘(ℝ, 𝔼 n) f z‖ + hessSum (E := 𝔼 n) u z)) ∧
    (∀ d, ‖fV n u d z‖ ≤ k * (2 * matBound k)) ∧
    (∀ d, ‖CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M (fV n u d) z‖ ≤
      k * (termConst k * (‖mvfderiv 𝓘(ℝ, 𝔼 n) f z‖ + hessSum (E := 𝔼 n) u z))) ∧
    (∀ d, ‖CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M (rgrad (E := 𝔼 n) (u d)) z‖ ≤
      ‖mvfderiv 𝓘(ℝ, 𝔼 n) f z‖ + hessSum (E := 𝔼 n) u z) := by
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hg0 := ContinuousLinearMap.opNorm_nonneg (mvfderiv 𝓘(ℝ, 𝔼 n) f z)
  have hCt0 := termConst_nonneg k
  have hTB : ∀ F : M → ℝ, CMDiff ∞ F → (∀ z, |F z| ≤ 1) → ∀ i b,
      ‖termField (E := 𝔼 n) u F (matFun k i) b z‖ ≤ 2 * matBound k ∧
      ‖CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M
        (termField (E := 𝔼 n) u F (matFun k i) b) z‖ ≤
        termConst k * (‖mvfderiv 𝓘(ℝ, 𝔼 n) F z‖ + hessSum (E := 𝔼 n) u z) := by
    intro F hF hF1 i b
    obtain ⟨h1, h2, h3, h4, h5⟩ := matFun_props (k := k) i
    exact ⟨norm_termField_le (hF1 z) h2 h4 b, norm_cov_termField_le hu hF h1 (hF1 z) h2 h3 h4 h5 b⟩
  have h1abs : ∀ z : M, |(fun _ : M ↦ (1 : ℝ)) z| ≤ 1 := fun z ↦ by simp
  have hd1 : ‖mvfderiv 𝓘(ℝ, 𝔼 n) (fun _ : M ↦ (1 : ℝ)) z‖ = 0 := by
    rw [mvfderiv_const, ContinuousLinearMap.opNorm_zero]
  have hsumN : ∀ (Z : Fin k → Π y : M, TangentSpace 𝓘(ℝ, 𝔼 n) y) (c : ℝ),
      (∀ b, ‖Z b z‖ ≤ c) → ‖(∑ b, Z b) z‖ ≤ k * c := by
    intro Z c hZ
    rw [Finset.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ b, ‖Z b z‖ ≤ ∑ _b : Fin k, c := Finset.sum_le_sum fun b _ ↦ hZ b
      _ = k * c := by simp
  have hsumC : ∀ (Z : Fin k → Π y : M, TangentSpace 𝓘(ℝ, 𝔼 n) y) (c : ℝ),
      (∀ b, CMDiff 1 (T% (Z b))) →
      (∀ b, ‖CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M (Z b) z‖ ≤ c) →
      ‖CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M (∑ b, Z b) z‖ ≤ k * c := by
    intro Z c hZs hZ
    refine (norm_cov_sum_le Finset.univ fun b _ ↦ hZs b z).trans ?_
    calc ∑ b, ‖CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M (Z b) z‖
        ≤ ∑ _b : Fin k, c := Finset.sum_le_sum fun b _ ↦ hZ b
      _ = k * c := by simp
  refine ⟨fun a ↦ hsumN _ _ fun b ↦ (hTB f hf hf1 _ b).1,
    fun a ↦ hsumC _ _ (fun b ↦ contMDiff_termField hu hf (contDiff_matFun _) b 1)
      fun b ↦ (hTB f hf hf1 _ b).2,
    fun a ↦ (hTB f hf hf1 _ a).1, fun a ↦ (hTB f hf hf1 _ a).2,
    fun d ↦ hsumN _ _ fun b ↦ (hTB _ contMDiff_const h1abs _ b).1,
    fun d ↦ hsumC _ _ (fun b ↦ contMDiff_termField hu contMDiff_const (contDiff_matFun _) b 1)
      fun b ↦ ?_, fun d ↦ ?_⟩
  · refine (hTB _ contMDiff_const h1abs _ b).2.trans ?_
    rw [hd1, zero_add]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hg0) hCt0
  · exact (norm_rhess_le_hessSum (E := 𝔼 n) u z d).trans (le_add_of_nonneg_left hg0)

lemma abs_w1Fun_le {u : Fin k → M → ℝ} (hu : ∀ a, CMDiff ∞ (u a)) {f : M → ℝ}
    (hf : CMDiff ∞ f) (hf1 : ∀ z, |f z| ≤ 1) (a : Fin k) (z : M) :
    |w1Fun n u f a z| ≤ fieldConst n k *
      (‖mvfderiv 𝓘(ℝ, 𝔼 n) f z‖ + hessSum (E := 𝔼 n) u z) ^ 2 := by
  obtain ⟨-, hX2, -, hY2, -, -, -⟩ := field_bounds hu hf hf1 z
  have hab := abs_bochner_integrand_le (fX n u f a) (fY n u f a) z
  rw [finrank_euclideanSpace_fin] at hab
  refine hab.trans ?_
  set t := ‖mvfderiv 𝓘(ℝ, 𝔼 n) f z‖ + hessSum (E := 𝔼 n) u z
  have ht : 0 ≤ t := add_nonneg (ContinuousLinearMap.opNorm_nonneg _) (hessSum_nonneg _ _)
  have hCt0 := termConst_nonneg k
  calc ((n : ℝ) ^ 2 + n) * ‖CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M (fX n u f a) z‖ *
        ‖CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M (fY n u f a) z‖
      ≤ ((n : ℝ) ^ 2 + n) * (k * (termConst k * t)) * (termConst k * t) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hX2 a) (by positivity)) (hY2 a)
          (ContinuousLinearMap.opNorm_nonneg _) (by positivity)
    _ = ((n : ℝ) ^ 2 + n) * k * termConst k ^ 2 * t ^ 2 := by ring
    _ ≤ fieldConst n k * t ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [fieldConst]
        have : 0 ≤ 8 * (k : ℝ) ^ 2 * matBound k ^ 2 * termConst k * (n + 2) := by
          have := matBound_nonneg k
          positivity
        linarith

lemma abs_qFun_le {u : Fin k → M → ℝ} (hu : ∀ a, CMDiff ∞ (u a)) {f : M → ℝ}
    (hf : CMDiff ∞ f) (hf1 : ∀ z, |f z| ≤ 1) (c d : Fin k) (z : M) :
    |qFun n u f c d z| ≤ fieldConst n k *
      (‖mvfderiv 𝓘(ℝ, 𝔼 n) f z‖ + hessSum (E := 𝔼 n) u z) ^ 2 := by
  obtain ⟨e1, e2, e6, e7, e3, e4, e5⟩ := field_bounds hu hf hf1 z
  have hq := abs_curvQ_le (Z := rgrad (E := 𝔼 n) (u d)) (W := fY n u f c)
    (((contMDiff_fX hu hf c 1) z).mdifferentiableAt one_ne_zero)
    (((contMDiff_fV hu d 1) z).mdifferentiableAt one_ne_zero)
  rw [finrank_euclideanSpace_fin] at hq
  refine hq.trans ?_
  set t := ‖mvfderiv 𝓘(ℝ, 𝔼 n) f z‖ + hessSum (E := 𝔼 n) u z
  have ht : 0 ≤ t := add_nonneg (ContinuousLinearMap.opNorm_nonneg _) (hessSum_nonneg _ _)
  set B := matBound k
  set Ct := termConst k
  have hB0 : 0 ≤ B := matBound_nonneg k
  have hCt0 : 0 ≤ Ct := termConst_nonneg k
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have v1 := norm_nonneg (fV n u d z)
  have v2 := ContinuousLinearMap.opNorm_nonneg
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M (fV n u d) z)
  have th := ContinuousLinearMap.opNorm_nonneg
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M (rgrad (E := 𝔼 n) (u d)) z)
  have y1 := norm_nonneg (fY n u f c z)
  have y2 := ContinuousLinearMap.opNorm_nonneg
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M (fY n u f c) z)
  have p1 := mul_le_mul (e2 c) (e3 d) v1 (by positivity : 0 ≤ (k : ℝ) * (Ct * t))
  have p2 := mul_le_mul (e1 c) (e4 d) v2 (by positivity : 0 ≤ (k : ℝ) * (2 * B))
  have p3 := mul_le_mul (e5 d) (e6 c) y1 ht
  have p4 := mul_le_mul (e1 c) (e3 d) v1 (by positivity : 0 ≤ (k : ℝ) * (2 * B))
  have p5 := mul_le_mul (e5 d) (e7 c) y2 ht
  refine le_trans (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add p1 p2) hN1) p3
      (mul_nonneg th y1) (mul_nonneg hN1 (by positivity)))
    (mul_le_mul (mul_le_mul_of_nonneg_left p4 (by norm_num)) p5 (mul_nonneg th y2)
      (by positivity))) ?_
  have e : ((n : ℝ) + 1) * (k * (Ct * t) * (k * (2 * B)) + k * (2 * B) * (k * (Ct * t))) *
      (t * (2 * B)) + 2 * (k * (2 * B) * (k * (2 * B))) * (t * (Ct * t)) =
      8 * (k : ℝ) ^ 2 * B ^ 2 * Ct * (n + 2) * t ^ 2 := by ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [fieldConst]
  have : 0 ≤ ((n : ℝ) ^ 2 + n) * k * termConst k ^ 2 := by positivity
  linarith

/-- Outside `tsupport f`, both integrands vanish. -/
lemma w1Fun_qFun_eq_zero {u : Fin k → M → ℝ} (hu : ∀ a, CMDiff ∞ (u a)) {f : M → ℝ}
    (hf : CMDiff ∞ f) {z : M} (hz : z ∉ tsupport f) :
    (∀ a, w1Fun n u f a z = 0) ∧ (∀ c d, qFun n u f c d z = 0) := by
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hfK : ∀ w ∉ tsupport f, f w = 0 := fun w hw ↦ image_eq_zero_of_notMem_tsupport hw
  have hcovX : ∀ a, CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M (fX n u f a) z = 0 :=
    fun a ↦ cov_eq_zero_of_eventuallyEq_zero (((contMDiff_fX hu hf a 1) z).mdifferentiableAt
      one_ne_zero) (eventually_of_mem ((isClosed_tsupport f).isOpen_compl.mem_nhds hz)
        fun w hw ↦ fX_eq_zero (hfK w hw) a)
  refine ⟨fun a ↦ ?_, fun c d ↦ ?_⟩
  · simp [w1Fun, rdiv, covTraceComp, hcovX a]
  · have hq := abs_curvQ_le (Z := rgrad (E := 𝔼 n) (u d)) (W := fY n u f c)
      (((contMDiff_fX hu hf c 1) z).mdifferentiableAt one_ne_zero)
      (((contMDiff_fV hu d 1) z).mdifferentiableAt one_ne_zero)
    rw [hcovX c, fX_eq_zero (hfK z hz) c, ContinuousLinearMap.opNorm_zero, norm_zero] at hq
    simp only [zero_mul, mul_zero, add_zero, zero_add] at hq
    exact abs_nonpos_iff.1 hq

/-! #### Integration -/

section Integration

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  [CompleteSpace M] {μ : Measure M}

/-- W1 and W2 applied to the fields: `∫ kxFun = 2 Σ_a ∫ w1 - Σ_{c,d} ∫ q`, and `kxFun` is
integrable. -/
lemma integral_kxFun_eq (hμ : IsRiemannianVolume n M μ) {u : Fin k → M → ℝ}
    (hu : ∀ a, CMDiff ∞ (u a)) {f : M → ℝ} (hf : CMDiff ∞ f) (hfc : HasCompactSupport f) :
    Integrable (kxFun n u f) μ ∧ ∫ z, kxFun n u f z ∂μ =
      2 * ∑ a, ∫ z, w1Fun n u f a z ∂μ - ∑ c, ∑ d, ∫ z, qFun n u f c d z ∂μ := by
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  haveI : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have hlf := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hK : IsCompact (tsupport f) := hfc
  have hfK : ∀ w ∉ tsupport f, f w = 0 := fun w hw ↦ image_eq_zero_of_notMem_tsupport hw
  have hXK : ∀ a, ∀ z ∉ tsupport f, fX n u f a z = 0 := fun a z hz ↦ fX_eq_zero (hfK z hz) a
  have hYK : ∀ a, ∀ z ∉ tsupport f, fY n u f a z = 0 := fun a z hz ↦ fY_eq_zero (hfK z hz) a
  have hW1 : ∀ a, ∫ z, (curvTensor z).ricci (fX n u f a z) (fY n u f a z) ∂μ =
      ∫ z, w1Fun n u f a z ∂μ := fun a ↦
    integral_ricci hμ (contMDiff_fX hu hf a 2) (contMDiff_fY hu hf a 2) hK (hXK a)
  have hW2 : ∀ c d, ∫ z, ⟪curvField M (fX n u f c) (fV n u d) (rgrad (E := 𝔼 n) (u d)) z,
      fY n u f c z⟫ ∂μ = ∫ z, qFun n u f c d z ∂μ := fun c d ↦
    integral_inner_curvField hμ (contMDiff_fX hu hf c 2) (contMDiff_fV hu d 2)
      (contMDiff_rgrad_nat (hu d) 2) (contMDiff_fY hu hf c 2) hK (hXK c)
  have hRic_int : ∀ a, Integrable (fun z ↦ (curvTensor z).ricci (fX n u f a z) (fY n u f a z)) μ :=
    fun a ↦ (continuous_ricci_of (contMDiff_fX hu hf a 2)
      (contMDiff_fY hu hf a 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun z hz ↦ by
        rw [hYK a z hz]
        exact LinearMap.map_zero ((ricciₗ (curvTensor (E := 𝔼 n) z)) (fX n u f a z)))
  have hR_int : ∀ c d, Integrable (fun z ↦ ⟪curvField M (fX n u f c) (fV n u d)
      (rgrad (E := 𝔼 n) (u d)) z, fY n u f c z⟫) μ := fun c d ↦
    (continuous_inner_curvField_of (contMDiff_fX hu hf c 2) (contMDiff_fV hu d 2)
      (contMDiff_rgrad_nat (hu d) 2) (contMDiff_fY hu hf c 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun z hz ↦ by rw [hYK c z hz, inner_zero_right])
  have hi1 := (integrable_finsetSum Finset.univ fun a _ ↦ hRic_int a).const_mul 2
  have hi2 := integrable_finsetSum Finset.univ fun c (_ : c ∈ Finset.univ) ↦
    integrable_finsetSum Finset.univ fun d (_ : d ∈ Finset.univ) ↦ hR_int c d
  refine ⟨hi1.sub hi2, ?_⟩
  have e : kxFun n u f = fun z ↦ 2 * ∑ a, (curvTensor z).ricci (fX n u f a z) (fY n u f a z) -
      ∑ c, ∑ d, ⟪curvField M (fX n u f c) (fV n u d) (rgrad (E := 𝔼 n) (u d)) z, fY n u f c z⟫ := rfl
  rw [e, integral_sub hi1 hi2, integral_const_mul, integral_finsetSum _ fun a _ ↦ hRic_int a,
    integral_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun d _ ↦ hR_int c d,
    Finset.sum_congr rfl fun c _ ↦ integral_finsetSum _ fun d _ ↦ hR_int c d]
  simp only [hW1, hW2]

end Integration

end Core

/-! ### Real-variable estimates -/

lemma majorant_le {Cw g H r S k : ℝ} (hCw : 0 ≤ Cw) (hg0 : 0 ≤ g) (hg : g ≤ 4 / r) (hr : 0 < r)
    (hH : H ^ 2 ≤ k * S) : Cw * (g + H) ^ 2 ≤ 32 * Cw / r ^ 2 + 2 * k * Cw * S := by
  have h1 : (g + H) ^ 2 ≤ 2 * g ^ 2 + 2 * H ^ 2 := by nlinarith [sq_nonneg (g - H)]
  have h2 : g ^ 2 ≤ 16 / r ^ 2 := by
    have h := pow_le_pow_left₀ hg0 hg 2
    rwa [div_pow, show (4 : ℝ) ^ 2 = 16 by norm_num] at h
  calc Cw * (g + H) ^ 2 ≤ Cw * (2 * (16 / r ^ 2) + 2 * (k * S)) :=
        mul_le_mul_of_nonneg_left (by linarith) hCw
    _ = 32 * Cw / r ^ 2 + 2 * k * Cw * S := by ring

section Final

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  {k : ℕ}

lemma sq_hessSum_le (u : Fin k → M → ℝ) (z : M) :
    hessSum (E := 𝔼 n) u z ^ 2 ≤ k * ∑ a, hsNormSq (rhess (𝔼 n) (u a) z) := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun a ↦ ‖rhess (𝔼 n) (u a) z‖)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun a _ ↦ sq_opNorm_le_hsNormSq _) (Nat.cast_nonneg k))

lemma splitExcess_ge (u : Fin k → M → ℝ) (r : ℝ) (z : M) :
    0 ≤ ∑ a, hsNormSq (rhess (𝔼 n) (u a) z) ∧
    defectSq (gramField (E := 𝔼 n) u z) ≤ splitExcess (n := n) u r z ∧
    r ^ 2 * ∑ a, hsNormSq (rhess (𝔼 n) (u a) z) ≤ splitExcess (n := n) u r z := by
  have h1 : 0 ≤ ∑ a, hsNormSq (rhess (𝔼 n) (u a) z) :=
    Finset.sum_nonneg fun a _ ↦ hsNormSq_nonneg _
  have h2 := defectSq_nonneg (gramField (E := 𝔼 n) u z)
  refine ⟨h1, ?_, ?_⟩ <;> simp only [splitExcess] <;> nlinarith [sq_nonneg r]

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  [CompleteSpace M] {μ : Measure M}

/-- The upper bound: `∫ kxFun ≤ (2k + k²) (32 C_w r⁻² V + 2k C_w r⁻² η V)`, `V = Vol B_{2r}`. -/
lemma integral_kxFun_le (hμ : IsRiemannianVolume n M μ) (x : M) {r η : ℝ} (hr : 0 < r)
    (hη0 : 0 ≤ η) {u : Fin k → M → ℝ} (hu : ∀ a, CMDiff ∞ (u a))
    (hsplit : SplittingBound (n := n) μ u x r η) {f : M → ℝ} (hf : CMDiff ∞ f)
    (hf1 : ∀ z, |f z| ≤ 1) (hfc : HasCompactSupport f)
    (hft : tsupport f ⊆ eball x (ENNReal.ofReal (2 * r)))
    (hfg : ∀ z, ‖mvfderiv 𝓘(ℝ, 𝔼 n) f z‖ ≤ 4 / r) :
    ∫ z, kxFun n u f z ∂μ ≤ (2 * k + k ^ 2) * (32 * fieldConst n k / r ^ 2 *
      (μ (eball x (ENNReal.ofReal (2 * r)))).toReal + 2 * k * fieldConst n k * ((r ^ 2)⁻¹ *
        (η * (μ (eball x (ENNReal.ofReal (2 * r)))).toReal))) := by
  set Bx := eball x (ENNReal.ofReal (2 * r)) with hBxdef
  set Cw := fieldConst n k with hCwdef
  have hCw0 : 0 ≤ Cw := fieldConst_nonneg n k
  have hBxm : MeasurableSet Bx := isOpen_eball.measurableSet
  have hBfin : μ Bx < ⊤ := measure_eball_lt_top hμ x (2 * r)
  set V := (μ Bx).toReal with hVdef
  have hμB : μ Bx = ENNReal.ofReal V := (ENNReal.ofReal_toReal hBfin.ne).symm
  set P : M → ℝ := fun z ↦ Cw * (‖mvfderiv 𝓘(ℝ, 𝔼 n) f z‖ + hessSum (E := 𝔼 n) u z) ^ 2
    with hPdef
  set Pe : M → ℝ≥0∞ := Bx.indicator fun z ↦ ENNReal.ofReal (P z) with hPedef
  have hmaj : ∀ F : M → ℝ, (∀ z, |F z| ≤ P z) → (∀ z ∉ tsupport f, F z = 0) →
      ∀ z, ENNReal.ofReal ‖F z‖ ≤ Pe z := by
    intro F hF hFK z
    by_cases hz : z ∈ Bx
    · rw [hPedef, indicator_of_mem hz, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (hF z)
    · rw [hFK z fun h ↦ hz (hft h), norm_zero, ENNReal.ofReal_zero]
      exact bot_le
  have hL : ∫⁻ z, Pe z ∂μ ≤ ENNReal.ofReal (32 * Cw / r ^ 2) * μ Bx +
      ENNReal.ofReal (2 * k * Cw) * (ENNReal.ofReal ((r ^ 2)⁻¹) * (ENNReal.ofReal η * μ Bx)) := by
    rw [hPedef, lintegral_indicator hBxm]
    calc ∫⁻ z in Bx, ENNReal.ofReal (P z) ∂μ
        ≤ ∫⁻ z in Bx, (ENNReal.ofReal (32 * Cw / r ^ 2) + ENNReal.ofReal (2 * k * Cw) *
            (ENNReal.ofReal ((r ^ 2)⁻¹) * ENNReal.ofReal (splitExcess (n := n) u r z))) ∂μ := by
          refine lintegral_mono fun z ↦ ?_
          obtain ⟨hS0, -, hS2⟩ := splitExcess_ge (n := n) u r z
          have hE0 : 0 ≤ splitExcess (n := n) u r z := le_trans (by positivity) hS2
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ((majorant_le hCw0
            (ContinuousLinearMap.opNorm_nonneg _) (hfg z) hr (sq_hessSum_le u z)).trans ?_)
          have hexc : ∑ a, hsNormSq (rhess (𝔼 n) (u a) z) ≤
              (r ^ 2)⁻¹ * splitExcess (n := n) u r z := by
            rw [le_inv_mul_iff₀ (by positivity)]; exact hS2
          have := mul_le_mul_of_nonneg_left hexc (by positivity : (0 : ℝ) ≤ 2 * k * Cw)
          linarith
      _ = ENNReal.ofReal (32 * Cw / r ^ 2) * μ Bx + ENNReal.ofReal (2 * k * Cw) *
            (ENNReal.ofReal ((r ^ 2)⁻¹) *
              ∫⁻ z in Bx, ENNReal.ofReal (splitExcess (n := n) u r z) ∂μ) := by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := by gcongr; exact hsplit
  have hRfin : ENNReal.ofReal (32 * Cw / r ^ 2) * μ Bx + ENNReal.ofReal (2 * k * Cw) *
      (ENNReal.ofReal ((r ^ 2)⁻¹) * (ENNReal.ofReal η * μ Bx)) =
      ENNReal.ofReal (32 * Cw / r ^ 2 * V + 2 * k * Cw * ((r ^ 2)⁻¹ * (η * V))) := by
    have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
    rw [hμB, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hη0,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [hRfin] at hL
  have hLfin : ∫⁻ z, Pe z ∂μ < ⊤ := hL.trans_lt ENNReal.ofReal_lt_top
  have hLr : (∫⁻ z, Pe z ∂μ).toReal ≤ 32 * Cw / r ^ 2 * V + 2 * k * Cw * ((r ^ 2)⁻¹ * (η * V)) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hL
  have hint_le : ∀ F : M → ℝ, (∀ z, |F z| ≤ P z) → (∀ z ∉ tsupport f, F z = 0) →
      |∫ z, F z ∂μ| ≤ (∫⁻ z, Pe z ∂μ).toReal := by
    intro F hF hFK
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_lintegral_norm F).trans
      (ENNReal.toReal_mono hLfin.ne (lintegral_mono (hmaj F hF hFK)))
  rw [(integral_kxFun_eq hμ hu hf hfc).2]
  have h1 : ∀ a, ∫ z, w1Fun n u f a z ∂μ ≤ (∫⁻ z, Pe z ∂μ).toReal := fun a ↦
    (abs_le.1 (hint_le _ (abs_w1Fun_le hu hf hf1 a)
      fun z hz ↦ (w1Fun_qFun_eq_zero hu hf hz).1 a)).2
  have h2 : ∀ c d, -∫ z, qFun n u f c d z ∂μ ≤ (∫⁻ z, Pe z ∂μ).toReal := fun c d ↦
    neg_le.1 (abs_le.1 (hint_le _ (abs_qFun_le hu hf hf1 c d)
      fun z hz ↦ (w1Fun_qFun_eq_zero hu hf hz).2 c d)).1
  have s1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ h1 a
  have s2 := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦
    Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) ↦ h2 c d
  simp only [Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at s1 s2
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hL0 : 0 ≤ (∫⁻ z, Pe z ∂μ).toReal := ENNReal.toReal_nonneg
  calc 2 * ∑ a, ∫ z, w1Fun n u f a z ∂μ - ∑ c, ∑ d, ∫ z, qFun n u f c d z ∂μ
      ≤ (2 * k + k ^ 2) * (∫⁻ z, Pe z ∂μ).toReal := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hLr (by positivity)

/-- The lower bound: `Vol B_{2r} ≤ 2D Vol(B_r ∩ {|G - I|² ≤ 1/16}) ≤ 2D ∫ (fχ)²`. -/
lemma measure_le_integral_sq (hμ : IsRiemannianVolume n M μ) (x : M) {r D η : ℝ} (hr : 0 < r)
    (hD : 1 ≤ D) (hη0 : 0 ≤ η) (hη : η ≤ etaCore D)
    (hdoub : μ (eball x (ENNReal.ofReal (2 * r))) ≤
      ENNReal.ofReal D * μ (eball x (ENNReal.ofReal r)))
    {u : Fin k → M → ℝ} (hu : ∀ a, CMDiff ∞ (u a)) (hsplit : SplittingBound (n := n) μ u x r η)
    {f : M → ℝ} (hf : CMDiff ∞ f) (hfc : HasCompactSupport f)
    (hf1 : ∀ y ∈ closedEBall x (ENNReal.ofReal r), f y = 1) :
    (μ (eball x (ENNReal.ofReal (2 * r)))).toReal ≤
      2 * D * ∫ z, (f z * chiM (gramField (E := 𝔼 n) u z)) ^ 2 ∂μ := by
  have hlf := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set Bx := eball x (ENNReal.ofReal (2 * r)) with hBxdef
  set G := gramField (E := 𝔼 n) u with hGdef
  have hBxm : MeasurableSet Bx := isOpen_eball.measurableSet
  have hBfin : μ Bx < ⊤ := measure_eball_lt_top hμ x (2 * r)
  set V := (μ Bx).toReal with hVdef
  have hGc : Continuous G := (contMDiff_gramField (E := 𝔼 n) hu 0).continuous
  have hsc : Continuous fun z ↦ f z * chiM (G z) :=
    hf.continuous.mul (contDiff_chiM.continuous.comp hGc)
  have hw_int : Integrable (fun z ↦ (f z * chiM (G z)) ^ 2) μ :=
    (hsc.pow 2).integrable_of_hasCompactSupport (hfc.mono' fun z hz ↦ by
      by_contra h
      apply hz
      simp [image_eq_zero_of_notMem_tsupport h])
  set S := eball x (ENNReal.ofReal r) ∩ {z | defectSq (G z) ≤ 1 / 16} with hSdef
  set T := {z | (1 / 16 : ℝ) < defectSq (G z)} with hTdef
  have hqc : Continuous fun z ↦ defectSq (G z) := continuous_defectSq.comp hGc
  have hSm : MeasurableSet S :=
    isOpen_eball.measurableSet.inter (isClosed_le hqc continuous_const).measurableSet
  have hTm : MeasurableSet T := (isOpen_lt continuous_const hqc).measurableSet
  have hrB : eball x (ENNReal.ofReal r) ⊆ Bx :=
    eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith))
  have hSfin : μ S < ⊤ := (measure_mono (inter_subset_left.trans hrB)).trans_lt hBfin
  have hw_ge : (μ S).toReal ≤ ∫ z, (f z * chiM (G z)) ^ 2 ∂μ := by
    have hind : Integrable (S.indicator (1 : M → ℝ)) μ :=
      (integrable_indicator_iff hSm).2 (integrableOn_const hSfin.ne)
    calc (μ S).toReal = ∫ z, S.indicator (1 : M → ℝ) z ∂μ := (integral_indicator_one hSm).symm
      _ ≤ _ := integral_mono hind hw_int fun z ↦ by
          by_cases hz : z ∈ S
          · rw [indicator_of_mem hz]
            have hf1' : f z = 1 := hf1 z (eball_subset_closedEBall hz.1)
            have hχ1 : chiM (G z) = 1 := chiM_eq_one hz.2
            simp [hf1', hχ1]
          · rw [indicator_of_notMem hz]
            exact sq_nonneg _
  have hmarkov : ENNReal.ofReal (1 / 16) * μ (Bx ∩ T) ≤ ENNReal.ofReal η * μ Bx := by
    calc ENNReal.ofReal (1 / 16) * μ (Bx ∩ T)
        = ∫⁻ _z in Bx ∩ T, ENNReal.ofReal (1 / 16) ∂μ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ z in Bx ∩ T, ENNReal.ofReal (splitExcess (n := n) u r z) ∂μ :=
          setLIntegral_mono' (hBxm.inter hTm) fun z hz ↦ ENNReal.ofReal_le_ofReal
            ((le_of_lt hz.2).trans (splitExcess_ge (n := n) u r z).2.1)
      _ ≤ ∫⁻ z in Bx, ENNReal.ofReal (splitExcess (n := n) u r z) ∂μ :=
          lintegral_mono_set inter_subset_left
      _ ≤ _ := hsplit
  have hsub : eball x (ENNReal.ofReal r) ⊆ S ∪ (Bx ∩ T) := by
    intro z hz
    by_cases hq : defectSq (G z) ≤ 1 / 16
    · exact Or.inl ⟨hz, hq⟩
    · exact Or.inr ⟨hrB hz, lt_of_not_ge hq⟩
  have hTfin : μ (Bx ∩ T) < ⊤ := (measure_mono inter_subset_left).trans_lt hBfin
  have hdoub' : μ Bx ≤ ENNReal.ofReal D * (μ S + μ (Bx ∩ T)) :=
    hdoub.trans (by gcongr; exact (measure_mono hsub).trans (measure_union_le _ _))
  have hD0 : 0 ≤ D := by linarith
  have hVle : V ≤ D * ((μ S).toReal + (μ (Bx ∩ T)).toReal) := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨hSfin.ne, hTfin.ne⟩)) hdoub'
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD0,
      ENNReal.toReal_add hSfin.ne hTfin.ne] at h
  have hTle : (μ (Bx ∩ T)).toReal ≤ 16 * η * V := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBfin.ne) hmarkov
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hη0] at h
    linarith
  have h32 : 32 * D * η ≤ 1 := by
    have := hη
    rw [etaCore, le_div_iff₀ (by positivity)] at this
    calc 32 * D * η = η * (32 * D) := by ring
      _ ≤ 1 := this
  have hVn : 0 ≤ V := ENNReal.toReal_nonneg
  have q1 := mul_le_mul_of_nonneg_left hTle hD0
  have q2 := mul_le_mul_of_nonneg_right h32 hVn
  have hV2 : V ≤ 2 * D * (μ S).toReal := by nlinarith
  exact hV2.trans (mul_le_mul_of_nonneg_left hw_ge (by positivity))

/-- **Proposition 3.1, core estimate.** Let `μ` be the Riemannian volume of a complete, connected
Riemannian `n`-manifold, `x ∈ M`, `r > 0`, `D ≥ 1`, `0 ≤ η ≤ 1/(32 D)`. Assume the doubling
`Vol B_{2r}(x) ≤ D Vol B_r(x)`, `C_k ≥ σ²` on `B_{2r}(x)`, and `C^∞` functions `u¹, …, u^k` on `M`
satisfying (5). Then `σ² r² ≤ CCore n k D`. -/
theorem prop31_core (hμ : IsRiemannianVolume n M μ) (x : M) {r σ D η : ℝ} (hr : 0 < r)
    (hD : 1 ≤ D) (hη0 : 0 ≤ η) (hη : η ≤ etaCore D)
    (hdoub : μ (eball x (ENNReal.ofReal (2 * r))) ≤
      ENNReal.ofReal D * μ (eball x (ENNReal.ofReal r)))
    (hcurv : IntermediateCurvatureGEOn n M k (σ ^ 2) (eball x (ENNReal.ofReal (2 * r))))
    {u : Fin k → M → ℝ} (hu : ∀ a, CMDiff ∞ (u a)) (hsplit : SplittingBound (n := n) μ u x r η) :
    σ ^ 2 * r ^ 2 ≤ CCore n k D := by
  have hlf := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  obtain ⟨f, hfs, hf01, hf1, hft, hfc, hfgrad⟩ := exists_smooth_cutoff (E := 𝔼 n) x hr
  have hfabs : ∀ z, |f z| ≤ 1 := fun z ↦ abs_le.2 ⟨by linarith [(hf01 z).1], (hf01 z).2⟩
  have hfg : ∀ z, ‖mvfderiv 𝓘(ℝ, 𝔼 n) f z‖ ≤ 4 / r := fun z ↦ by
    have := hfgrad z
    rwa [rgrad, LinearIsometryEquiv.norm_map] at this
  have hfS : ∀ z, f z ≠ 0 → z ∈ eball x (ENNReal.ofReal (2 * r)) := fun z hz ↦
    hft (subset_tsupport f hz)
  set V := (μ (eball x (ENNReal.ofReal (2 * r)))).toReal with hVdef
  set Cw := fieldConst n k with hCwdef
  set w : M → ℝ := fun z ↦ (f z * chiM (gramField (E := 𝔼 n) u z)) ^ 2 with hwdef
  have hV0 : 0 < V := ENNReal.toReal_pos (measure_eball_pos hμ x (by positivity)).ne'
    (measure_eball_lt_top hμ x (2 * r)).ne
  have hlow := measure_le_integral_sq hμ x hr hD hη0 hη hdoub hu hsplit hfs hfc hf1
  have hup := integral_kxFun_le hμ x hr hη0 hu hsplit hfs hfabs hfc hft hfg
  obtain ⟨hKint, -⟩ := integral_kxFun_eq hμ hu hfs hfc
  -- `w` is integrable
  have hw_int : Integrable w μ := by
    have hGc := (contMDiff_gramField (E := 𝔼 n) hu 0).continuous
    exact ((hfs.continuous.mul (contDiff_chiM.continuous.comp hGc)).pow 2).integrable_of_hasCompactSupport
      (hfc.mono' fun z hz ↦ by
        by_contra h
        apply hz
        simp [hwdef, image_eq_zero_of_notMem_tsupport h])
  have hmid : 2 * σ ^ 2 * ∫ z, w z ∂μ ≤ ∫ z, kxFun n u f z ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono (hw_int.const_mul _) hKint fun z ↦ two_mul_sq_le_kxFun hu hfs hcurv hfS z
  have hD0 : 0 ≤ D := by linarith
  have hη1 : η ≤ 1 := by
    have h := hη
    rw [etaCore, le_div_iff₀ (by positivity)] at h
    nlinarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hCw0 : 0 ≤ Cw := fieldConst_nonneg n k
  have hr2 : 0 < r ^ 2 := by positivity
  set I := ∫ z, w z ∂μ with hIdef
  have hI0 : 0 < I := by
    have : 0 < 2 * D * I := lt_of_lt_of_le hV0 hlow
    nlinarith
  -- `2σ² I r² ≤ A V ≤ A 2 D I` with `A = (2k + k²)(32 Cw + 2k Cw η)`
  have hA0 : 0 ≤ (2 * k + k ^ 2) * (32 * Cw + 2 * k * Cw * η) := by positivity
  have hfin2 : 2 * σ ^ 2 * I * r ^ 2 ≤ (2 * k + k ^ 2) * (32 * Cw + 2 * k * Cw * η) * V := by
    have e : (2 * k + k ^ 2) * (32 * Cw / r ^ 2 * V + 2 * k * Cw * ((r ^ 2)⁻¹ * (η * V))) * r ^ 2 =
        (2 * k + k ^ 2) * (32 * Cw + 2 * k * Cw * η) * V := by field_simp
    rw [← e]
    exact mul_le_mul_of_nonneg_right (hmid.trans hup) hr2.le
  have hfin3 := hfin2.trans (mul_le_mul_of_nonneg_left hlow hA0)
  have hfin4 : σ ^ 2 * r ^ 2 ≤ (2 * k + k ^ 2) * (32 * Cw + 2 * k * Cw * η) * D := by
    have e : (2 * k + k ^ 2) * (32 * Cw + 2 * k * Cw * η) * (2 * D * I) =
        (2 * I) * ((2 * k + k ^ 2) * (32 * Cw + 2 * k * Cw * η) * D) := by ring
    have e2 : 2 * σ ^ 2 * I * r ^ 2 = (2 * I) * (σ ^ 2 * r ^ 2) := by ring
    rw [e, e2] at hfin3
    exact le_of_mul_le_mul_left hfin3 (by positivity)
  refine hfin4.trans ?_
  rw [CCore]
  have q3 := mul_le_mul_of_nonneg_left hη1 (by positivity : (0 : ℝ) ≤ 2 * k * Cw)
  have : 32 * Cw + 2 * k * Cw * η ≤ (32 + 2 * k) * Cw := by nlinarith
  calc (2 * k + k ^ 2) * (32 * Cw + 2 * k * Cw * η) * D
      ≤ (2 * k + k ^ 2) * ((32 + 2 * k) * Cw) * D :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity)) hD0
    _ = D * ((2 * k + k ^ 2) * (32 + 2 * k) * Cw) := by ring

end Final

end IntermediateCurvature
