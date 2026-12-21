module

public import RicciGeometry.Cone.AnnulusConical
public import RicciGeometry.Cone.AnnulusLipschitz
public import RicciGeometry.Cone.AnnulusHessian
public import RicciGeometry.Cone.Prop188Bounds
public import RicciGeometry.Comparison.BishopGromovFull

/-!
# Proposition 18.8 on a connected manifold

Lecture notes, Proposition 18.8 (p. 123) and its proof (pp. 123–126).

* `IsConicalFunction n μ p ε τ h` — the notes' "`Ψ`-conical function `h` on `B_1(p) ∖ B_ε(p)`", with
  the threshold `τ` in place of `Ψ`, literally (a)–(d) in the following readings:
  (a) `∫_{A_ε} |∇²h − 2g| ≤ τ` (Hilbert–Schmidt norm of `Hess h − 2 id`, lower integral),
  (b) `∫_{A_ε} ||∇h|² − 4h| ≤ τ`, (c) `∫_{A_ε} |∇(h − d_p²)| ≤ τ`,
  (d) `|h − d_p²| ≤ τ` on `A_ε`, where `A_ε = B_1(p) ∖ B_ε(p) = annulus p ε 1`.
* `conical_bounds_connected` — the explicit-constant form on a connected manifold, `n = m + 1`:
  the function `h` (solution of `Δh = 2n` on `{ε/8 < d_p < 8}` with smoothed boundary data) and
  explicit bounds `p188Hess`, `p188B`, `p188L` for (a)–(c), the gradient bound (γ′) and the `L¹`
  bound (γ) on the annulus `B_{3/2} ∖ B_{3ε/4}` of Lemma 18.9; all bounds depend only on
  `m, ν, ε, C₃₅, δ` and tend to `0` with `δ`.
* `exists_conical_function_connected` — Proposition 18.8 on a connected manifold, `n = m + 1`,
  with the `Ψ`-quantifiers `∀ τ > 0, ∃ δ₀ > 0, ∀ δ ∈ (0, δ₀]`.

Radii (ratio-4 good cutoffs): the Dirichlet problem is solved on
`{ε/8 < d_p < 8}` instead of `B_2 ∖ B̄_{ε/2}`; the cutoff is supported in `{ε/4 ≤ d_p ≤ 4}`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter Function
open scoped ENNReal NNReal Manifold ContDiff Real Topology RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **`Ψ`-conical function** (lecture notes, Proposition 18.8, p. 123), with threshold `τ`:
on `A_ε = B_1(p) ∖ B_ε(p)`,
(a) `∫_{A_ε} |∇²h − 2g| ≤ τ`, (b) `∫_{A_ε} ||∇h|² − 4h| ≤ τ`, (c) `∫_{A_ε} |∇(h − d_p²)| ≤ τ`,
(d) `sup_{A_ε} |h − d_p²| ≤ τ`. `|∇²h − 2g|` is the Hilbert–Schmidt norm of `Hess h − 2 id`,
integrals are lower Lebesgue integrals, `∇` is `rgrad` (junk value `0` at non-differentiability
points of `h − d_p²`, a null set), the sup is read as a bound at every point. -/
def IsConicalFunction (n : ℕ) {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
    [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [MeasurableSpace M] (μ : Measure M) (p : M) (ε τ : ℝ) (h : M → ℝ) : Prop :=
  (∫⁻ y in annulus p ε 1, ENNReal.ofReal √(hsNormSq (rhess (𝔼 n) h y -
      (2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y))) ∂μ ≤ ENNReal.ofReal τ) ∧
  (∫⁻ y in annulus p ε 1, ENNReal.ofReal |‖rgrad (E := 𝔼 n) h y‖ ^ 2 - 4 * h y| ∂μ ≤
      ENNReal.ofReal τ) ∧
  (∫⁻ y in annulus p ε 1,
      ENNReal.ofReal ‖rgrad (E := 𝔼 n) (fun z ↦ h z - distFn p z ^ 2) y‖ ∂μ ≤
      ENNReal.ofReal τ) ∧
  (∀ y ∈ annulus p ε 1, |h y - distFn p y ^ 2| ≤ τ)

/-! ### The explicit bounds -/

/-- `V(n, −1, 8)`, an upper bound for `|B_8(p)|`. -/
def p188V (m : ℕ) : ℝ := volModel (m + 1) (-1) 8

/-- The sup bound (α) on the annulus `{ε/8 < d_p < 8}` (with `η = δ ≤ 1`). -/
def p188A (m : ℕ) (ε : ℝ) : ℝ := 2 * 8 ^ (m + 1 + 2) / (ε / 8) ^ (m + 1) + 8 ^ 2 + 1

/-- The gradient bound (γ′) on `{ε/4 ≤ d_p ≤ 4}`. -/
def p188G (m : ℕ) (ε : ℝ) : ℝ :=
  cyPoissonConst (m + 1) * (p188A m ε + 2 * ((m + 1 : ℕ) : ℝ)) / (ε / 8)

/-- A lower bound for `|B_{ε/8}(p)|` from (#1) and Bishop–Gromov. -/
def p188c (m : ℕ) (ν ε : ℝ) : ℝ := ν * volModel (m + 1) (-1) (ε / 8) / volModel (m + 1) (-1) 2

/-- The energy bound `∫ |∇h − ∇d_p²|² ≤ p188E` (step (c), `L²` form). -/
def p188E (m : ℕ) (ε C δ : ℝ) : ℝ :=
  2 * ((p188A m ε + 8 ^ 2 + 1 + 1) * (2 * (2 * 8 * √(m * (m * δ))) * p188V m + 4 * (C * δ)) + δ)

/-- The bound for (c). -/
def p188L (m : ℕ) (ε C δ : ℝ) : ℝ := √(p188E m ε C δ) * (1 + p188V m) / 2

/-- The bound (γ) for `∫ |h − d_p²|` on the annulus. -/
def p188Γ (m : ℕ) (ν ε C δ : ℝ) : ℝ :=
  segConst m (-δ * 8 ^ 2) * 8 * (2 * p188V m) *
      ((√(p188E m ε C δ) + √δ) * (1 + p188V m) / 2) / p188c m ν ε + δ * p188V m

/-- The bound for (b). -/
def p188B (m : ℕ) (ν ε C δ : ℝ) : ℝ := (p188G m ε + 2 * 4) * p188L m ε C δ + 4 * p188Γ m ν ε C δ

/-- The bound for the `L²` form of (a). -/
def p188H (m : ℕ) (ν ε C δ : ℝ) : ℝ :=
  (gcConst (m + 1) + gcConst (m + 1) / (ε / 4) ^ 2) / 2 * p188B m ν ε C δ +
    m * δ * (p188G m ε ^ 2 * p188V m)

/-- The bound for (a). -/
def p188Hess (m : ℕ) (ν ε C δ : ℝ) : ℝ := √(p188H m ν ε C δ + δ) * (1 + p188V m) / 2

theorem p188A_nonneg (m : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 ≤ p188A m ε := by
  unfold p188A; positivity

theorem p188G_nonneg (m : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 ≤ p188G m ε := by
  unfold p188G
  have := cyPoissonConst_nonneg (m + 1)
  have := p188A_nonneg m hε
  positivity

theorem mem_annulus_iff_distFn {M : Type u} [EMetricSpace M] [ConnectedSpace M] {p y : M}
    {s r : ℝ} : y ∈ annulus p s r ↔ s ≤ distFn p y ∧ distFn p y < r := by
  unfold annulus
  rw [Set.mem_sdiff, mem_eball_ofReal_iff, mem_eball_ofReal_iff, not_lt, and_comm]

theorem measurableSet_annulus {M : Type u} [EMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] (p : M) (s r : ℝ) : MeasurableSet (annulus p s r) :=
  isOpen_eball.measurableSet.diff isOpen_eball.measurableSet

/-- The arithmetic of (γ): from `c ≤ |B_a|`, `|B_a| (I − δ|Ω|) ≤ T` and `δ|Ω| ≤ δV`,
`I ≤ T/c + δV`. -/
theorem le_div_add_of_mul_sub_le {I a T c δΩ δV : ℝ} (hc0 : 0 < c) (hca : c ≤ a)
    (hγ : a * (I - δΩ) ≤ T) (hT0 : 0 ≤ T) (hΩ : δΩ ≤ δV) : I ≤ T / c + δV := by
  have key : I - δΩ ≤ T / c := by
    rw [le_div_iff₀ hc0]
    by_cases hI0 : I - δΩ ≤ 0
    · nlinarith
    · have := mul_le_mul_of_nonneg_left hca (le_of_lt (not_le.1 hI0))
      nlinarith
  linarith

theorem p188_kappa {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (hκg : (m : ℝ) * δ ≤ gcKappa (m + 1)) :
    (m : ℝ) * δ ≤ 1 / 1000 ∧ (m : ℝ) * (m * δ) * 8 ^ 2 ≤ 1 := by
  have hκ : 0 ≤ (m : ℝ) * δ := by positivity
  have hgk : (m : ℝ) * δ * (1000 * (((m + 1 : ℕ) : ℝ) + 1)) ≤ 1 := by
    have h := hκg
    unfold gcKappa at h
    rwa [le_div_iff₀ (by positivity)] at h
  push_cast at hgk
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (show (1000 : ℝ) ≤ 1000 * ((m : ℝ) + 1 + 1) by
      nlinarith) hκ]
  · nlinarith [mul_le_mul_of_nonneg_left (show (m : ℝ) * 64 ≤ 1000 * ((m : ℝ) + 1 + 1) by
      nlinarith) hκ]

section Steps

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

omit [ConnectedSpace M] in
/-- Bishop–Gromov upper bound `|S| ≤ V(n, −1, 8)` for `S ⊆ B_8(p)` (`δ ≤ 1`). -/
theorem p188_vol8 (hμ : IsRiemannianVolume (m + 1) M μ) {δ : ℝ} (hδ1 : δ ≤ 1)
    (hRic : RicciGE (m + 1) M (-((((m + 1 : ℕ) : ℝ) - 1) * δ))) (p : M) {S : Set M}
    (hS : S ⊆ eball p (ENNReal.ofReal 8)) : μ S < ⊤ ∧ μ.real S ≤ p188V m := by
  have hm1 : (((m + 1 : ℕ) : ℝ) - 1) = m := by push_cast; ring
  have hRic1 : RicciGE (m + 1) M ((((m + 1 : ℕ) : ℝ) - 1) * (-1)) := fun z e v ↦ by
    have h1 : (((m + 1 : ℕ) : ℝ) - 1) * (-1) ≤ -((((m + 1 : ℕ) : ℝ) - 1) * δ) := by
      rw [hm1]; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; nlinarith
    exact le_trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) (hRic z e v)
  have hV0 : 0 < p188V m := volModel_pos (by omega) (by norm_num) (by norm_num)
  have hB8 : μ (eball p (ENNReal.ofReal 8)) ≤ ENNReal.ofReal (p188V m) :=
    measure_eball_le_volModel_of_ricciGE_of_le (by omega) hRic1 hμ p (by norm_num)
      (Or.inl (by norm_num))
  exact ⟨((measure_mono hS).trans hB8).trans_lt ENNReal.ofReal_lt_top,
    ENNReal.toReal_le_of_le_ofReal hV0.le ((measure_mono hS).trans hB8)⟩

omit [ConnectedSpace M] in
/-- The lower bound `|B_{ε/8}(p)| ≥ p188c` from (#1) and Bishop–Gromov. -/
theorem p188_volc (hμ : IsRiemannianVolume (m + 1) M μ) {ν ε δ : ℝ} (hε : 0 < ε)
    (hε2 : ε < 1 / 2) (hδ1 : δ ≤ 1)
    (hRic : RicciGE (m + 1) M (-((((m + 1 : ℕ) : ℝ) - 1) * δ))) (p : M)
    (hν1 : ν ≤ (μ (eball p (ENNReal.ofReal 1))).toReal) :
    p188c m ν ε ≤ μ.real (eball p (ENNReal.ofReal (ε / 8))) := by
  have hm1 : (((m + 1 : ℕ) : ℝ) - 1) = m := by push_cast; ring
  have hRic1 : RicciGE (m + 1) M ((((m + 1 : ℕ) : ℝ) - 1) * (-1)) := fun z e v ↦ by
    have h1 : (((m + 1 : ℕ) : ℝ) - 1) * (-1) ≤ -((((m + 1 : ℕ) : ℝ) - 1) * δ) := by
      rw [hm1]; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; nlinarith
    exact le_trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) (hRic z e v)
  have hνB : ENNReal.ofReal ν ≤ μ (eball p (ENNReal.ofReal 1)) :=
    (ENNReal.ofReal_le_ofReal hν1).trans ENNReal.ofReal_toReal_le
  have h1 := ofReal_le_measure_eball_of_mem (x := p) (by omega) hRic1 hμ
    (by rw [edist_self]; exact ENNReal.ofReal_pos.2 one_pos) hνB (by positivity : 0 < ε / 8)
    (by linarith)
  have hsub : eball p (ENNReal.ofReal (ε / 8)) ⊆ eball p (ENNReal.ofReal 8) :=
    eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith))
  exact (ENNReal.ofReal_le_iff_le_toReal (p188_vol8 hμ hδ1 hRic p hsub).1.ne).1 h1

/-- **Step 1** (pp. 123–124): the annulus problem on `Ω = {ε/8 < d_p < 8}`, (α), (I)–(β), the
`L²` estimate of (c) in `L¹` form, and (γ). -/
theorem conical_step1 (hμ : IsRiemannianVolume (m + 1) M μ) {ν ε C δ : ℝ} (hν : 0 < ν)
    (hε : 0 < ε)
    (hε2 : ε < 1 / 2) (hC0 : 0 ≤ C) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hκg : (m : ℝ) * δ ≤ gcKappa (m + 1))
    (hRic : RicciGE (m + 1) M (-((((m + 1 : ℕ) : ℝ) - 1) * δ))) (p : M)
    (hν1 : ν ≤ (μ (eball p (ENNReal.ofReal 1))).toReal)
    {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))} (hL : IsOrthonormalCoord p L)
    (hE : ∀ s, 0 < s → s ≤ 8 →
      |((m + 1 : ℕ) : ℝ) * ballVolume μ p s - s * (polarPerimeter p L s).toReal| ≤ C * δ) :
    ∃ h : M → ℝ, ContMDiffOn 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ h (openAnnulus p (ε / 8) 8) ∧
      (∀ y ∈ openAnnulus p (ε / 8) 8, rlap (𝔼 (m + 1)) h y = 2 * ((m + 1 : ℕ) : ℝ)) ∧
      (∀ y ∈ openAnnulus p (ε / 8) 8, |h y| ≤ p188A m ε) ∧
      IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 (m + 1)) h y -
        rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖) (openAnnulus p (ε / 8) 8) μ ∧
      ∫ y in openAnnulus p (ε / 8) 8, ‖rgrad (E := 𝔼 (m + 1)) h y -
        rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖ ∂μ ≤ p188L m ε C δ ∧
      IntegrableOn (fun y ↦ |h y - distFn p y ^ 2|) (openAnnulus p (ε / 8) 8) μ ∧
      ∫ y in openAnnulus p (ε / 8) 8, |h y - distFn p y ^ 2| ∂μ ≤ p188Γ m ν ε C δ := by
  have hm1 : (((m + 1 : ℕ) : ℝ) - 1) = m := by push_cast; ring
  have hn : 1 ≤ m + 1 := by omega
  have hκ : 0 ≤ (m : ℝ) * δ := by positivity
  have hRicκ : RicciGE (m + 1) M (-((m : ℝ) * δ)) := by rw [← hm1]; exact hRic
  have hκb : (m : ℝ) * (m * δ) * 8 ^ 2 ≤ 1 := (p188_kappa hδ hκg).2
  have hε8 : 0 < ε / 8 := by positivity
  have hκb' : (((m + 1 : ℕ) : ℝ) - 1) * (m * δ) * 8 ^ 2 ≤ 1 := by rw [hm1]; exact hκb
  obtain ⟨g, h, hg, hgc, hgd, hgi, hgη, hh, hΔ, hH⟩ :=
    exists_annulus_poisson_dirichlet hμ p (a := ε / 8) (b := 8) hε8 (by linarith) hδ
  have hbd := annulus_poisson_bounds (n := m + 1) hn hμ hκ hRicκ p hε8 (by linarith) hκb' hg hgc
    hgd hh hΔ hH
  have hA0 : 0 ≤ 2 * (8 : ℝ) ^ (m + 1 + 2) / (ε / 8) ^ (m + 1) := by positivity
  have hhA : ∀ y ∈ openAnnulus p (ε / 8) 8, |h y| ≤ p188A m ε := fun y hy ↦ by
    obtain ⟨h1, h2⟩ := hbd y hy
    unfold p188A
    rw [abs_le]; constructor
    · have : 0 ≤ (8 : ℝ) ^ 2 := sq_nonneg 8
      linarith
    · linarith
  have hgA : ∀ y ∈ openAnnulus p (ε / 8) 8, |g y| ≤ 8 ^ 2 + 1 := fun y hy ↦ by
    have h1 := abs_le.1 (hgd y hy.2.le)
    have h3 : distFn p y ^ 2 ≤ 8 ^ 2 := pow_le_pow_left₀ (distFn_nonneg p y) hy.2.le 2
    have h4 : 0 ≤ distFn p y ^ 2 := sq_nonneg _
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  have hw : ∀ y ∈ openAnnulus p (ε / 8) 8, |h y - g y| ≤ p188A m ε + 8 ^ 2 + 1 := fun y hy ↦
    (abs_sub _ _).trans (add_le_add (hhA y hy) (hgA y hy)) |>.trans_eq (by ring)
  have hAp := p188A_nonneg m hε
  have hrad := exists_annulus_radial_test hμ hL (κ := -δ) (by linarith)
    (ricciGE_mul_neg_of_pinching hRic) hε8 (by linarith) hE
  have hen := annulus_energy_le (n := m + 1) hn hμ hκ hRicκ p hε8 (by linarith) hg hh hΔ hH
    (C₀ := p188A m ε + 8 ^ 2 + 1) (by positivity) hw hgi hgη hrad
  set Ω := openAnnulus p (ε / 8) 8 with hΩdef
  have hV0 : 0 < p188V m := volModel_pos (by omega) (by norm_num) (by norm_num)
  have hΩ8 : Ω ⊆ eball p (ENNReal.ofReal 8) := fun y hy ↦ mem_eball_ofReal_iff.2 hy.2
  have hμΩ : μ.real Ω ≤ p188V m := (p188_vol8 hμ hδ1 hRic p hΩ8).2
  have hB8real : μ.real (eball p (ENNReal.ofReal 8)) ≤ p188V m :=
    (p188_vol8 hμ hδ1 hRic p subset_rfl).2
  have hca := p188_volc hμ hε hε2 hδ1 hRic p hν1
  have hc0 : 0 < p188c m ν ε := by
    unfold p188c
    have := volModel_pos (n := m + 1) (by omega) (κ := -1) (by norm_num) hε8
    have := volModel_pos (n := m + 1) (by omega) (κ := -1) (by norm_num) (r := 2) (by norm_num)
    positivity
  have hEn : ∫ y in Ω, ‖rgrad (E := 𝔼 (m + 1)) h y -
      rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖ ^ 2 ∂μ ≤ p188E m ε C δ := by
    refine hen.2.trans ?_
    unfold p188E
    rw [hm1]
    have hc1 : 0 ≤ 2 * (2 * 8 * √((m : ℝ) * (m * δ))) := by positivity
    have hA1 : 0 ≤ p188A m ε + 8 ^ 2 + 1 + 1 := by positivity
    have k1 := mul_le_mul_of_nonneg_left hμΩ hc1
    have k2 := mul_le_mul_of_nonneg_left (add_le_add_right k1 (4 * (C * δ))) hA1
    linarith
  have hE0 : 0 < p188E m ε C δ := by
    unfold p188E
    have hA1 : 0 ≤ p188A m ε + 8 ^ 2 + 1 + 1 := by positivity
    have : 0 ≤ (p188A m ε + 8 ^ 2 + 1 + 1) *
        (2 * (2 * 8 * √((m : ℝ) * (m * δ))) * p188V m + 4 * (C * δ)) :=
      mul_nonneg hA1 (by positivity)
    linarith
  obtain ⟨i1, b1, iD, hγ⟩ := annulus_L1_bound hμ hδ.le (ricciGE_mul_neg_of_pinching hRic) p
    hε8 (by linarith : ε / 8 < 8) hδ hE0 hg hgd hgi hgη hh hH hen.1 hEn
  have hL : ∫ y in Ω, ‖rgrad (E := 𝔼 (m + 1)) h y -
      rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖ ∂μ ≤ p188L m ε C δ := by
    refine b1.trans ?_
    unfold p188L
    gcongr
  refine ⟨h, hh, hΔ, hhA, i1, hL, iD, ?_⟩
  have hs0 := segConst_pos m (-δ * 8 ^ 2)
  have hΩ0 : 0 ≤ μ.real Ω := measureReal_nonneg
  have k1 : segConst m (-δ * 8 ^ 2) * 8 * (2 * μ.real (eball p (ENNReal.ofReal 8))) ≤
      segConst m (-δ * 8 ^ 2) * 8 * (2 * p188V m) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have k2 : (√(p188E m ε C δ) + √δ) * (1 + μ.real Ω) / 2 ≤
      (√(p188E m ε C δ) + √δ) * (1 + p188V m) / 2 := by gcongr
  have k3 := mul_le_mul k1 k2 (by positivity) (by positivity)
  unfold p188Γ
  exact le_div_add_of_mul_sub_le hc0 hca (hγ.trans k3) (by positivity)
    (mul_le_mul_of_nonneg_left hμΩ hδ.le)

omit [MeasurableSpace M] [BorelSpace M] in
/-- **(γ′)**: the gradient bound on `{ε/4 ≤ d_p ≤ 4}`. -/
theorem conical_grad {ε δ : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (hδ : 0 < δ)
    (hκg : (m : ℝ) * δ ≤ gcKappa (m + 1))
    (hRic : RicciGE (m + 1) M (-((((m + 1 : ℕ) : ℝ) - 1) * δ))) (p : M) {h : M → ℝ}
    (hh : ContMDiffOn 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ h (openAnnulus p (ε / 8) 8))
    (hΔ : ∀ y ∈ openAnnulus p (ε / 8) 8, rlap (𝔼 (m + 1)) h y = 2 * ((m + 1 : ℕ) : ℝ))
    (hhA : ∀ y ∈ openAnnulus p (ε / 8) 8, |h y| ≤ p188A m ε) :
    ∀ y, ε / 4 ≤ distFn p y → distFn p y ≤ 4 →
      ‖rgrad (E := 𝔼 (m + 1)) h y‖ ≤ p188G m ε := by
  have hm1 : (((m + 1 : ℕ) : ℝ) - 1) = m := by push_cast; ring
  have hκ : 0 ≤ (m : ℝ) * δ := by positivity
  have hRicκ : RicciGE (m + 1) M (-((m : ℝ) * δ)) := by rw [← hm1]; exact hRic
  have hmδ := (p188_kappa hδ hκg).1
  have hε8 : 0 < ε / 8 := by positivity
  have hAp := p188A_nonneg m hε
  set A := p188A m ε + 2 * ((m + 1 : ℕ) : ℝ) with hAdef
  have hn2 : (0 : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by positivity
  have hApos : 0 < A := by
    have : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hbdA : ∀ y ∈ openAnnulus p (ε / 8) 8, |h y| ≤ A := fun y hy ↦
    (hhA y hy).trans (by linarith)
  have hε82 : (ε / 8) ^ 2 ≤ 1 := by
    rw [sq]; nlinarith
  have hcA : 2 * ((m + 1 : ℕ) : ℝ) * (ε / 8) ^ 2 ≤ A := by nlinarith
  have hκs : (m : ℝ) * δ * (ε / 8) ^ 2 ≤ 1 := by nlinarith
  intro y h1 h2
  exact annulus_grad_bound (by omega) hκ hRicκ p hε8 hκs hApos hcA hh hΔ hbdA (by linarith)
    (by linarith)

/-- **(b) on subsets of `{ε/4 ≤ d_p ≤ 4}`** (p. 125). -/
theorem conical_b_set (hμ : IsRiemannianVolume (m + 1) M μ) {ν ε C δ : ℝ} (hε : 0 < ε)
    (p : M) {h : M → ℝ}
    (hh : ContMDiffOn 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ h (openAnnulus p (ε / 8) 8))
    (hGb : ∀ y, ε / 4 ≤ distFn p y → distFn p y ≤ 4 →
      ‖rgrad (E := 𝔼 (m + 1)) h y‖ ≤ p188G m ε)
    (i1 : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 (m + 1)) h y -
      rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖) (openAnnulus p (ε / 8) 8) μ)
    (hL : ∫ y in openAnnulus p (ε / 8) 8, ‖rgrad (E := 𝔼 (m + 1)) h y -
      rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖ ∂μ ≤ p188L m ε C δ)
    (iD : IntegrableOn (fun y ↦ |h y - distFn p y ^ 2|) (openAnnulus p (ε / 8) 8) μ)
    (hΓ : ∫ y in openAnnulus p (ε / 8) 8, |h y - distFn p y ^ 2| ∂μ ≤ p188Γ m ν ε C δ) :
    ∀ S ⊆ {y | ε / 4 ≤ distFn p y ∧ distFn p y ≤ 4}, MeasurableSet S →
      IntegrableOn (fun y ↦ |‖rgrad (E := 𝔼 (m + 1)) h y‖ ^ 2 - 4 * h y|) S μ ∧
      ∫ y in S, |‖rgrad (E := 𝔼 (m + 1)) h y‖ ^ 2 - 4 * h y| ∂μ ≤ p188B m ν ε C δ := by
  intro S hS hSm
  have hSΩ : S ⊆ openAnnulus p (ε / 8) 8 := fun y hy ↦
    ⟨by linarith [(hS hy).1], by linarith [(hS hy).2]⟩
  obtain ⟨iS, bS⟩ := setIntegral_abs_norm_rgrad_sq_sub_le (n := m + 1) (by omega) hμ p hSm
    (hh.continuousOn.mono hSΩ) (G := p188G m ε) (R := 4) (fun y hy ↦ hGb y (hS hy).1 (hS hy).2)
    (fun y hy ↦ (hS hy).2) (i1.mono_set hSΩ) (iD.mono_set hSΩ)
  refine ⟨iS, bS.trans ?_⟩
  have j1 : ∫ y in S, ‖rgrad (E := 𝔼 (m + 1)) h y -
      rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖ ∂μ ≤ ∫ y in openAnnulus p (ε / 8) 8,
      ‖rgrad (E := 𝔼 (m + 1)) h y - rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖ ∂μ :=
    setIntegral_mono_set i1 (ae_of_all _ fun _ ↦ norm_nonneg _) (Eventually.of_forall hSΩ)
  have j2 : ∫ y in S, |h y - distFn p y ^ 2| ∂μ ≤
      ∫ y in openAnnulus p (ε / 8) 8, |h y - distFn p y ^ 2| ∂μ :=
    setIntegral_mono_set iD (ae_of_all _ fun _ ↦ abs_nonneg _) (Eventually.of_forall hSΩ)
  have hG0 := p188G_nonneg m hε
  have j3 := mul_le_mul_of_nonneg_left (j1.trans hL) (by linarith : (0 : ℝ) ≤ p188G m ε + 2 * 4)
  unfold p188B
  linarith

/-- **(a)** (pp. 125–126). -/
theorem conical_a (hμ : IsRiemannianVolume (m + 1) M μ) {ν ε C δ : ℝ} (hε : 0 < ε)
    (hε2 : ε < 1 / 2) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hκg : (m : ℝ) * δ ≤ gcKappa (m + 1))
    (hRic : RicciGE (m + 1) M (-((((m + 1 : ℕ) : ℝ) - 1) * δ))) (p : M) {h : M → ℝ}
    (hh : ContMDiffOn 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ h (openAnnulus p (ε / 8) 8))
    (hΔ : ∀ y ∈ openAnnulus p (ε / 8) 8, rlap (𝔼 (m + 1)) h y = 2 * ((m + 1 : ℕ) : ℝ))
    (hGb : ∀ y, ε / 4 ≤ distFn p y → distFn p y ≤ 4 →
      ‖rgrad (E := 𝔼 (m + 1)) h y‖ ≤ p188G m ε)
    (hbS : ∀ S ⊆ {y | ε / 4 ≤ distFn p y ∧ distFn p y ≤ 4}, MeasurableSet S →
      IntegrableOn (fun y ↦ |‖rgrad (E := 𝔼 (m + 1)) h y‖ ^ 2 - 4 * h y|) S μ ∧
      ∫ y in S, |‖rgrad (E := 𝔼 (m + 1)) h y‖ ^ 2 - 4 * h y| ∂μ ≤ p188B m ν ε C δ) :
    ∫⁻ y in annulus p ε 1, ENNReal.ofReal √(hsNormSq (rhess (𝔼 (m + 1)) h y -
      (2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y))) ∂μ ≤
      ENNReal.ofReal (p188Hess m ν ε C δ) := by
  have hm1 : (((m + 1 : ℕ) : ℝ) - 1) = m := by push_cast; ring
  have hn : 1 ≤ m + 1 := by omega
  have hκ : 0 ≤ (m : ℝ) * δ := by positivity
  have hRicκ : RicciGE (m + 1) M (-((m : ℝ) * δ)) := by rw [← hm1]; exact hRic
  have hε1 : ε ≤ 1 := by linarith
  have hgc := gcConst_nonneg hn
  set S₂ : Set M := {y | ε / 4 ≤ distFn p y ∧ distFn p y ≤ 4} with hS₂
  have hS₂8 : S₂ ⊆ eball p (ENNReal.ofReal 8) := fun y hy ↦
    mem_eball_ofReal_iff.2 (by linarith [hy.2])
  have hS₂Ω : S₂ ⊆ openAnnulus p (ε / 8) 8 := fun y hy ↦
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hAε : annulus p ε 1 ⊆ S₂ := fun y hy ↦ by
    obtain ⟨h1, h2⟩ := mem_annulus_iff_distFn.1 hy
    exact ⟨by linarith, by linarith⟩
  have hAm : MeasurableSet (annulus p ε 1) := measurableSet_annulus p ε 1
  obtain ⟨φ, hφ, hφc, hφ01, hφ1, hφt, hΔφ⟩ :=
    exists_annulus_cutoff (μ := μ) hn hμ hκ hκg hRicκ p hε hε1
  have hKm : MeasurableSet (tsupport φ) := (isClosed_tsupport φ).measurableSet
  obtain ⟨iQ, bQ⟩ := setIntegral_hsNormSq_rhess_sub_le hμ hκ hRicκ (isOpen_openAnnulus p _ _)
    hh hΔ hφ hφc (hφt.trans hS₂Ω) hφ01 hΔφ hAm fun y hy ↦ by
      obtain ⟨h1, h2⟩ := mem_annulus_iff_distFn.1 hy
      exact hφ1 y h1 h2.le
  have bK := (hbS _ hφt hKm).2
  have hK8 : tsupport φ ⊆ eball p (ENNReal.ofReal 8) := hφt.trans hS₂8
  have hvK := p188_vol8 hμ hδ1 hRic p hK8
  have iK : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 (m + 1)) h y‖ ^ 2) (tsupport φ) μ :=
    Integrable.mono' (integrableOn_const (C := p188G m ε ^ 2) hvK.1.ne)
      ((aestronglyMeasurable_norm_rgrad h).pow 2)
      ((ae_restrict_iff' hKm).2 (Eventually.of_forall fun y hy ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hGb y (hφt hy).1 (hφt hy).2) 2))
  have bK2 : ∫ y in tsupport φ, ‖rgrad (E := 𝔼 (m + 1)) h y‖ ^ 2 ∂μ ≤
      p188G m ε ^ 2 * p188V m := by
    calc ∫ y in tsupport φ, ‖rgrad (E := 𝔼 (m + 1)) h y‖ ^ 2 ∂μ
        ≤ ∫ y in tsupport φ, p188G m ε ^ 2 ∂μ :=
          setIntegral_mono_on iK (integrableOn_const hvK.1.ne) hKm fun y hy ↦
            pow_le_pow_left₀ (norm_nonneg _) (hGb y (hφt hy).1 (hφt hy).2) 2
      _ = μ.real (tsupport φ) * p188G m ε ^ 2 := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ p188V m * p188G m ε ^ 2 := mul_le_mul_of_nonneg_right hvK.2 (sq_nonneg _)
      _ = _ := mul_comm _ _
  have hCφ : 0 ≤ (gcConst (m + 1) + gcConst (m + 1) / (ε / 4) ^ 2) / 2 := by positivity
  have hQH : ∫ y in annulus p ε 1, hsNormSq (rhess (𝔼 (m + 1)) h y -
      (2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y)) ∂μ ≤
      p188H m ν ε C δ := by
    refine bQ.trans ?_
    unfold p188H
    have k1 := mul_le_mul_of_nonneg_left bK hCφ
    have k2 := mul_le_mul_of_nonneg_left bK2 hκ
    linarith
  have hH0 : 0 ≤ p188H m ν ε C δ :=
    (integral_nonneg fun y ↦ hsNormSq_nonneg _).trans hQH
  have hvA := p188_vol8 hμ hδ1 hRic p (hAε.trans hS₂8)
  have hq2 : IntegrableOn (fun y ↦ √(hsNormSq (rhess (𝔼 (m + 1)) h y -
      (2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y))) ^ 2)
      (annulus p ε 1) μ :=
    iQ.congr_fun (fun y _ ↦ (Real.sq_sqrt (hsNormSq_nonneg _)).symm) hAm
  have hq2b : ∫ y in annulus p ε 1, √(hsNormSq (rhess (𝔼 (m + 1)) h y -
      (2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y))) ^ 2 ∂μ ≤
      p188H m ν ε C δ + δ := by
    rw [setIntegral_congr_fun hAm fun y _ ↦ Real.sq_sqrt (hsNormSq_nonneg _)]
    linarith
  have hq1 := setIntegral_abs_le_of_sq hvA.1 hq2 (by linarith) hq2b
  have iq : IntegrableOn (fun y ↦ √(hsNormSq (rhess (𝔼 (m + 1)) h y -
      (2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y))))
      (annulus p ε 1) μ :=
    integrableOn_of_sq hvA.1 (Real.continuous_sqrt.comp_aestronglyMeasurable
      iQ.aestronglyMeasurable) hq2
  rw [← ofReal_integral_eq_lintegral_ofReal iq (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [abs_of_nonneg (Real.sqrt_nonneg _)] at hq1
  refine hq1.trans ?_
  unfold p188Hess
  have := hvA.2
  gcongr

end Steps

/-- **Proposition 18.8, explicit-constant form** (connected `M`, `n = m + 1`). -/
theorem conical_bounds_connected (m : ℕ) {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε)
    (hε2 : ε < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → (m : ℝ) * δ ≤ gcKappa (m + 1) →
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
        [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
          (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [ConnectedSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume (m + 1) M μ →
        RicciGE (m + 1) M (-((((m + 1 : ℕ) : ℝ) - 1) * δ)) →
        ∀ p : M, ν ≤ (μ (eball p (ENNReal.ofReal 1))).toReal →
        (μ (eball p (ENNReal.ofReal δ))).toReal / volModel (m + 1) (-δ) δ -
          (μ (eball p (ENNReal.ofReal 16))).toReal / volModel (m + 1) (-δ) 16 < δ →
        ∃ h : M → ℝ, ContMDiffOn 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ h (openAnnulus p (ε / 8) 8) ∧
          (∀ y ∈ openAnnulus p (ε / 4) 4, ‖rgrad (E := 𝔼 (m + 1)) h y‖ ≤ p188G m ε) ∧
          ∫⁻ y in annulus p ε 1, ENNReal.ofReal √(hsNormSq (rhess (𝔼 (m + 1)) h y -
            (2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y))) ∂μ ≤
            ENNReal.ofReal (p188Hess m ν ε C δ) ∧
          ∫⁻ y in annulus p ε 1, ENNReal.ofReal |‖rgrad (E := 𝔼 (m + 1)) h y‖ ^ 2 - 4 * h y| ∂μ ≤
            ENNReal.ofReal (p188B m ν ε C δ) ∧
          ∫⁻ y in annulus p ε 1, ENNReal.ofReal
            ‖rgrad (E := 𝔼 (m + 1)) (fun z ↦ h z - distFn p z ^ 2) y‖ ∂μ ≤
            ENNReal.ofReal (p188L m ε C δ) ∧
          ∫⁻ y in annulus p (3 * ε / 4) (3 / 2), ENNReal.ofReal |h y - distFn p y ^ 2| ∂μ ≤
            ENNReal.ofReal (p188Γ m ν ε C δ) := by
  obtain ⟨C, hC0, h35⟩ := eq_thirtyfive.{u} m
  refine ⟨C, hC0, ?_⟩
  intro δ hδ hδ1 hκg M _ _ _ _ _ _ _ _ _ _ μ hμ hRic p hν1 h2'
  have h2 := pinching_eight_of_pinching hδ (by linarith) hRic hμ p h2'
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := m + 1) p
  obtain ⟨h, hh, hΔ, hhA, i1, hL1, iD, hΓ⟩ := conical_step1 hμ hν hε hε2 hC0 hδ hδ1 hκg hRic p hν1
    hL fun s hs hsb ↦ h35 δ hδ hδ1 M μ hμ hRic p L hL h2 s hs hsb
  have hGb := conical_grad hε hε2 hδ hκg hRic p hh hΔ hhA
  have hbS := conical_b_set hμ hε p hh hGb i1 hL1 iD hΓ
  have hΩo : IsOpen (openAnnulus p (ε / 8) 8) := isOpen_openAnnulus p _ _
  have hAε : annulus p ε 1 ⊆ {y | ε / 4 ≤ distFn p y ∧ distFn p y ≤ 4} := fun y hy ↦ by
    obtain ⟨h1, h2⟩ := mem_annulus_iff_distFn.1 hy
    exact ⟨by linarith, by linarith⟩
  have hAΩ : annulus p ε 1 ⊆ openAnnulus p (ε / 8) 8 := fun y hy ↦
    ⟨by linarith [(hAε hy).1], by linarith [(hAε hy).2]⟩
  have hAm : MeasurableSet (annulus p ε 1) := measurableSet_annulus p ε 1
  obtain ⟨iA, bA⟩ := hbS _ hAε hAm
  have hbB : ∫⁻ y in annulus p ε 1,
      ENNReal.ofReal |‖rgrad (E := 𝔼 (m + 1)) h y‖ ^ 2 - 4 * h y| ∂μ ≤
      ENNReal.ofReal (p188B m ν ε C δ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal iA (ae_of_all _ fun _ ↦ abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal bA
  have hcL : ∫⁻ y in annulus p ε 1,
      ENNReal.ofReal ‖rgrad (E := 𝔼 (m + 1)) (fun z ↦ h z - distFn p z ^ 2) y‖ ∂μ ≤
      ENNReal.ofReal (p188L m ε C δ) := by
    have hae := ae_rgrad_sub_distFn_sq (n := m + 1) (by omega) hμ p hΩo (hh.of_le (by simp))
    calc ∫⁻ y in annulus p ε 1,
          ENNReal.ofReal ‖rgrad (E := 𝔼 (m + 1)) (fun z ↦ h z - distFn p z ^ 2) y‖ ∂μ
        = ∫⁻ y in annulus p ε 1, ENNReal.ofReal ‖rgrad (E := 𝔼 (m + 1)) h y -
            rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖ ∂μ := by
          refine setLIntegral_congr_fun_ae hAm ?_
          filter_upwards [hae] with y hy hyA
          rw [hy (hAΩ hyA)]
      _ ≤ ∫⁻ y in openAnnulus p (ε / 8) 8, ENNReal.ofReal ‖rgrad (E := 𝔼 (m + 1)) h y -
            rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖ ∂μ := lintegral_mono_set hAΩ
      _ = ENNReal.ofReal (∫ y in openAnnulus p (ε / 8) 8, ‖rgrad (E := 𝔼 (m + 1)) h y -
            rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖ ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun _ ↦ norm_nonneg _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hL1
  have haA := conical_a hμ hε hε2 hδ hδ1 hκg hRic p hh hΔ hGb hbS
  have hA' : annulus p (3 * ε / 4) (3 / 2) ⊆ openAnnulus p (ε / 8) 8 := fun y hy ↦ by
    obtain ⟨h1, h2⟩ := mem_annulus_iff_distFn.1 hy
    exact ⟨by linarith, by linarith⟩
  have hγA : ∫⁻ y in annulus p (3 * ε / 4) (3 / 2), ENNReal.ofReal |h y - distFn p y ^ 2| ∂μ ≤
      ENNReal.ofReal (p188Γ m ν ε C δ) := by
    calc ∫⁻ y in annulus p (3 * ε / 4) (3 / 2), ENNReal.ofReal |h y - distFn p y ^ 2| ∂μ
        ≤ ∫⁻ y in openAnnulus p (ε / 8) 8, ENNReal.ofReal |h y - distFn p y ^ 2| ∂μ :=
          lintegral_mono_set hA'
      _ = ENNReal.ofReal (∫ y in openAnnulus p (ε / 8) 8, |h y - distFn p y ^ 2| ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal iD (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hΓ
  exact ⟨h, hh, fun y hy ↦ hGb y hy.1.le hy.2.le, haA, hbB, hcL, hγA⟩

/-! ### The `Ψ`-form -/

theorem p188_zero (m : ℕ) (ν ε C : ℝ) :
    p188E m ε C 0 = 0 ∧ p188L m ε C 0 = 0 ∧ p188Γ m ν ε C 0 = 0 ∧ p188B m ν ε C 0 = 0 ∧
      p188H m ν ε C 0 = 0 ∧ p188Hess m ν ε C 0 = 0 := by
  have hE : p188E m ε C 0 = 0 := by simp [p188E]
  have hL : p188L m ε C 0 = 0 := by simp [p188L, hE]
  have hΓ : p188Γ m ν ε C 0 = 0 := by simp [p188Γ, hE]
  have hB : p188B m ν ε C 0 = 0 := by simp [p188B, hL, hΓ]
  have hH : p188H m ν ε C 0 = 0 := by simp [p188H, hB]
  exact ⟨hE, hL, hΓ, hB, hH, by simp [p188Hess, hH]⟩

theorem continuous_p188E (m : ℕ) (ε C : ℝ) : Continuous fun δ ↦ p188E m ε C δ := by
  unfold p188E; fun_prop

theorem continuous_p188L (m : ℕ) (ε C : ℝ) : Continuous fun δ ↦ p188L m ε C δ := by
  unfold p188L
  exact ((Real.continuous_sqrt.comp (continuous_p188E m ε C)).mul continuous_const).div_const _

theorem continuous_p188Γ (m : ℕ) (ν ε C : ℝ) : Continuous fun δ ↦ p188Γ m ν ε C δ := by
  have hs : Continuous fun δ : ℝ ↦ segConst m (-δ * 8 ^ 2) := by unfold segConst; fun_prop
  have hE := continuous_p188E m ε C
  unfold p188Γ
  fun_prop

theorem continuous_p188B (m : ℕ) (ν ε C : ℝ) : Continuous fun δ ↦ p188B m ν ε C δ := by
  have h1 := continuous_p188L m ε C
  have h2 := continuous_p188Γ m ν ε C
  unfold p188B
  fun_prop

theorem continuous_p188Hess (m : ℕ) (ν ε C : ℝ) : Continuous fun δ ↦ p188Hess m ν ε C δ := by
  have h1 := continuous_p188B m ν ε C
  have h2 : Continuous fun δ ↦ p188H m ν ε C δ := by unfold p188H; fun_prop
  unfold p188Hess
  fun_prop

/-- **Proposition 18.8 on a connected manifold** (`n = m + 1`): for `ν > 0`, `0 < ε < 1/2` and
`τ > 0` there is `δ₀ > 0` such that for `0 < δ ≤ δ₀`, every complete connected Riemannian
`n`-manifold with `Ric ≥ −(n − 1)δ` (#0), `|B_1(p)| ≥ ν` (#1) and (#2′) carries a function `h`,
smooth on an open set containing `B_1(p) ∖ B_ε(p)`, which is `τ`-conical there. -/
theorem exists_conical_function_connected (m : ℕ) {ν ε τ : ℝ} (hν : 0 < ν) (hε : 0 < ε)
    (hε2 : ε < 1 / 2) (hτ : 0 < τ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
        [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
          (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [ConnectedSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume (m + 1) M μ →
        RicciGE (m + 1) M (-((((m + 1 : ℕ) : ℝ) - 1) * δ)) →
        ∀ p : M, ν ≤ (μ (eball p (ENNReal.ofReal 1))).toReal →
        (μ (eball p (ENNReal.ofReal δ))).toReal / volModel (m + 1) (-δ) δ -
          (μ (eball p (ENNReal.ofReal 16))).toReal / volModel (m + 1) (-δ) 16 < δ →
        ∃ (h : M → ℝ) (U : Set M), IsOpen U ∧ annulus p ε 1 ⊆ U ∧
          ContMDiffOn 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ h U ∧ IsConicalFunction (m + 1) μ p ε τ h := by
  obtain ⟨C, -, hB⟩ := conical_bounds_connected.{u} m hν hε hε2
  have hG0 := p188G_nonneg m hε
  set Cd : ℝ := p188G m ε + 2 * (3 / 2) with hCd
  have hCd0 : 0 < Cd := by rw [hCd]; linarith
  obtain ⟨τ', hτ', h189⟩ := lemma_18_9_pointwise.{u} (m + 1) hν hε hε2 (div_pos hτ hCd0)
  obtain ⟨-, hL0, hΓ0, hB0, -, hH0⟩ := p188_zero m ν ε C
  have t1 : ∀ᶠ δ in 𝓝 (0 : ℝ), p188Hess m ν ε C δ < τ :=
    ((continuous_p188Hess m ν ε C).tendsto' 0 0 hH0).eventually (gt_mem_nhds hτ)
  have t2 : ∀ᶠ δ in 𝓝 (0 : ℝ), p188B m ν ε C δ < τ :=
    ((continuous_p188B m ν ε C).tendsto' 0 0 hB0).eventually (gt_mem_nhds hτ)
  have t3 : ∀ᶠ δ in 𝓝 (0 : ℝ), p188L m ε C δ < τ :=
    ((continuous_p188L m ε C).tendsto' 0 0 hL0).eventually (gt_mem_nhds hτ)
  have t4 : ∀ᶠ δ in 𝓝 (0 : ℝ), p188Γ m ν ε C δ < Cd * τ' :=
    ((continuous_p188Γ m ν ε C).tendsto' 0 0 hΓ0).eventually
      (gt_mem_nhds (mul_pos hCd0 hτ'))
  have t5 : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < 1 :=
    (continuous_id.tendsto' 0 0 rfl).eventually (gt_mem_nhds one_pos)
  have hgk0 : 0 < gcKappa (m + 1) := by unfold gcKappa; positivity
  have t6 : ∀ᶠ δ in 𝓝 (0 : ℝ), (m : ℝ) * δ < gcKappa (m + 1) :=
    ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).eventually
      (gt_mem_nhds hgk0)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    (t1.and (t2.and (t3.and (t4.and (t5.and t6)))))
  refine ⟨r / 2, by positivity,
    fun δ hδ hδr M _ _ _ _ _ _ _ _ _ _ μ hμ hRic p hν1 h2' ↦ ?_⟩
  have hd : dist δ 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ]; linarith
  obtain ⟨ka, kb, kc, kΓ, kδ, kκ⟩ := hball hd
  obtain ⟨h, hh, hG, ba, bb, bc, bγ⟩ := hB δ hδ kδ.le kκ.le M μ hμ hRic p hν1 h2'
  have hAΩ : annulus p ε 1 ⊆ openAnnulus p (ε / 8) 8 := fun y hy ↦ by
    obtain ⟨h1, h2⟩ := mem_annulus_iff_distFn.1 hy
    exact ⟨by linarith, by linarith⟩
  refine ⟨h, openAnnulus p (ε / 8) 8, isOpen_openAnnulus p _ _, hAΩ, hh, ?_⟩
  refine ⟨ba.trans (ENNReal.ofReal_le_ofReal ka.le), bb.trans (ENNReal.ofReal_le_ofReal kb.le),
    bc.trans (ENNReal.ofReal_le_ofReal kc.le), ?_⟩
  -- (d) via Lemma 18.9 applied to `(h − d_p²)/(G + 3)`
  intro x hx
  have hA'U : annulus p (3 * ε / 4) (3 / 2) ⊆ openAnnulus p (ε / 4) 4 := fun y hy ↦ by
    obtain ⟨h1, h2⟩ := mem_annulus_iff_distFn.1 hy
    exact ⟨by linarith, by linarith⟩
  have hUΩ : openAnnulus p (ε / 4) 4 ⊆ openAnnulus p (ε / 8) 8 := fun y hy ↦
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hprem := conical_pointwise_premise (n := m + 1) (isOpen_openAnnulus p (ε / 4) 4) hA'U
    ((hh.mono hUΩ).of_le (by simp)) hG0 hG p (R := 3 / 2)
    (fun y hy ↦ (mem_annulus_iff_distFn.1 hy).2.le) hCd0
  have hint : ∫⁻ y in annulus p (3 * ε / 4) (3 / 2),
      ENNReal.ofReal |(h y - distFn p y ^ 2) / Cd| ∂μ ≤ ENNReal.ofReal τ' := by
    have e : ∀ y, ENNReal.ofReal |(h y - distFn p y ^ 2) / Cd| =
        ENNReal.ofReal Cd⁻¹ * ENNReal.ofReal |h y - distFn p y ^ 2| := fun y ↦ by
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hCd0.le), abs_div, abs_of_pos hCd0,
        div_eq_inv_mul]
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal Cd⁻¹ * ∫⁻ y in annulus p (3 * ε / 4) (3 / 2),
          ENNReal.ofReal |h y - distFn p y ^ 2| ∂μ
        ≤ ENNReal.ofReal Cd⁻¹ * ENNReal.ofReal (p188Γ m ν ε C δ) := by gcongr
      _ = ENNReal.ofReal (Cd⁻¹ * p188Γ m ν ε C δ) :=
          (ENNReal.ofReal_mul (inv_nonneg.2 hCd0.le)).symm
      _ ≤ ENNReal.ofReal τ' := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [inv_mul_le_iff₀ hCd0]; exact kΓ.le
  have key := h189 δ hδ kδ.le M μ hμ hRic p hν1 h2'
    (fun y ↦ (h y - distFn p y ^ 2) / Cd) hprem hint x hx
  simp only [abs_div, abs_of_pos hCd0] at key
  rwa [div_le_div_iff_of_pos_right hCd0] at key

end RicciGeometry
