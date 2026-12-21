module

public import RicciGeometry.Heat.HeatKernel
public import IntermediateCurvature.Analysis.LipCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Davies' truncated weight and spatial cutoffs

Ingredients of Davies' integrated estimate.
For a nonempty set `A` on a connected Riemannian manifold:

* `daviesDist A x = d(x, A)` (real-valued), `daviesTrunc A ρ x = min (d(x, A)) ρ`: `1`-Lipschitz, `0` on `A`,
  `0 ≤ · ≤ ρ`;
* the weight `daviesWeight A ρ s₀ τ x = min (d(x, A)) ρ ^ 2 / (2 (s₀ + τ))`: bounded by `ρ² / (2 (s₀ + τ))`,
  `0` on `A`, Lipschitz in `x` with constant `ρ / (s₀ + τ)`, `HasDerivAt` in `τ`,
  and the Hamilton-Jacobi inequality `∂_τ ξ + ½ |∇ξ|² ≤ 0` almost everywhere
  (`‖∇ξ‖ ≤ min (d(x, A)) ρ / (s₀ + τ)` a.e.);
* `exp ∘ ξ` is Lipschitz with constant `exp (ρ² / (2 s₀)) ρ / (s₀ + τ)` and, almost everywhere,
  `‖∇ e^ξ‖ ≤ e^ξ min (d(x, A)) ρ / (s₀ + τ)`;
* the spatial cutoff `daviesCutoff p R`: Lipschitz with constant `1 / R`, values in `[0, 1]`, `= 1` on
  `d(p, ·) ≤ R`, `= 0` on `d(p, ·) ≥ 2R`, compact support (complete `M`), `‖∇ψ_R‖ ≤ 1 / R` everywhere.

The a.e. statements use Rademacher's theorem (`ae_mdifferentiableAt_of_lipschitzWith`) and are
stated for the Riemannian volume `μ`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

section Metric

variable {M : Type u} [EMetricSpace M] [ConnectedSpace M]

/-- Lipschitz from the real-distance form. -/
theorem lipschitzWith_of_abs_le {K : ℝ≥0} {f : M → ℝ}
    (h : ∀ x y, |f x - f y| ≤ K * (edist x y).toReal) : LipschitzWith K f := by
  intro x y
  rw [edist_dist (f x) (f y), Real.dist_eq]
  have hxy := edist_ne_top_of_connectedSpace x y
  calc ENNReal.ofReal |f x - f y| ≤ ENNReal.ofReal (K * (edist x y).toReal) :=
        ENNReal.ofReal_le_ofReal (h x y)
    _ = K * edist x y := by
        rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_toReal hxy]

/-- Real-distance form of a Lipschitz bound. -/
theorem abs_sub_le_of_lipschitzWith {K : ℝ≥0} {f : M → ℝ} (hf : LipschitzWith K f) (x y : M) :
    |f x - f y| ≤ K * (edist x y).toReal := by
  have hxy := edist_ne_top_of_connectedSpace x y
  have h := hf.edist_le_mul x y
  rw [edist_dist (f x) (f y), Real.dist_eq] at h
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hxy) h
  rwa [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul, ENNReal.coe_toReal] at this

/-- The distance `d(x, A)` as a real number. -/
def daviesDist (A : Set M) (x : M) : ℝ := (infEDist x A).toReal

theorem daviesDist_nonneg (A : Set M) (x : M) : 0 ≤ daviesDist A x := ENNReal.toReal_nonneg

theorem infEDist_ne_top_of_nonempty {A : Set M} (hA : A.Nonempty) (x : M) : infEDist x A ≠ ⊤ := by
  obtain ⟨a, ha⟩ := hA
  exact ne_top_of_le_ne_top (edist_ne_top_of_connectedSpace x a) (infEDist_le_edist_of_mem ha)

theorem daviesDist_of_mem {A : Set M} {x : M} (hx : x ∈ A) : daviesDist A x = 0 := by
  simp [daviesDist, infEDist_zero_of_mem hx]

theorem lipschitzWith_daviesDist {A : Set M} (hA : A.Nonempty) : LipschitzWith 1 (daviesDist A) := by
  refine lipschitzWith_of_abs_le fun x y ↦ ?_
  have hx := infEDist_ne_top_of_nonempty hA x
  have hy := infEDist_ne_top_of_nonempty hA y
  have hxy := edist_ne_top_of_connectedSpace x y
  have hyx := edist_ne_top_of_connectedSpace y x
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hy, hxy⟩)
    (infEDist_le_infEDist_add_edist (x := x) (y := y) (s := A))
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hx, hyx⟩)
    (infEDist_le_infEDist_add_edist (x := y) (y := x) (s := A))
  rw [ENNReal.toReal_add hy hxy] at h1
  rw [ENNReal.toReal_add hx hyx, edist_comm y x] at h2
  simp only [daviesDist, NNReal.coe_one, one_mul]
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- If every point of `A` is at distance `≥ r` from `x`, then `r ≤ d(x, A)`. -/
theorem le_daviesDist {A : Set M} (hA : A.Nonempty) {x : M} {r : ℝ}
    (h : ∀ a ∈ A, r ≤ (edist x a).toReal) : r ≤ daviesDist A x := by
  have hx := infEDist_ne_top_of_nonempty hA x
  by_cases hr : r ≤ 0
  · exact hr.trans (daviesDist_nonneg A x)
  · push Not at hr
    have h1 : ENNReal.ofReal r ≤ infEDist x A := le_infEDist.2 fun a ha ↦ by
      have hxa := edist_ne_top_of_connectedSpace x a
      rw [← ENNReal.ofReal_toReal hxa]
      exact ENNReal.ofReal_le_ofReal (h a ha)
    have := ENNReal.toReal_mono hx h1
    rwa [ENNReal.toReal_ofReal hr.le] at this

/-- The truncated distance `min (d(x, A)) ρ`. -/
def daviesTrunc (A : Set M) (ρ : ℝ) (x : M) : ℝ := min (daviesDist A x) ρ

theorem daviesTrunc_nonneg {A : Set M} {ρ : ℝ} (hρ : 0 ≤ ρ) (x : M) : 0 ≤ daviesTrunc A ρ x :=
  le_min (daviesDist_nonneg A x) hρ

theorem daviesTrunc_le (A : Set M) (ρ : ℝ) (x : M) : daviesTrunc A ρ x ≤ ρ := min_le_right _ _

theorem daviesTrunc_of_mem {A : Set M} {ρ : ℝ} (hρ : 0 ≤ ρ) {x : M} (hx : x ∈ A) :
    daviesTrunc A ρ x = 0 := by
  simp [daviesTrunc, daviesDist_of_mem hx, hρ]

theorem min_le_daviesTrunc {A : Set M} {ρ r : ℝ} {x : M} (h : r ≤ daviesDist A x) :
    min r ρ ≤ daviesTrunc A ρ x :=
  min_le_min_right _ h

theorem lipschitzWith_daviesTrunc {A : Set M} (hA : A.Nonempty) (ρ : ℝ) :
    LipschitzWith 1 (daviesTrunc A ρ) := by
  have h := (lipschitzWith_daviesDist hA).min (LipschitzWith.const ρ)
  have e : (max (1 : ℝ≥0) 0) = 1 := by simp
  rw [e] at h
  exact h

/-- Davies' truncated weight `ξ(τ, x) = min (d(x, A)) ρ ^ 2 / (2 (s₀ + τ))`. -/
def daviesWeight (A : Set M) (ρ s₀ τ : ℝ) (x : M) : ℝ := daviesTrunc A ρ x ^ 2 / (2 * (s₀ + τ))

variable {A : Set M} {ρ s₀ τ : ℝ}

theorem daviesWeight_nonneg (hτ : 0 < s₀ + τ) (x : M) : 0 ≤ daviesWeight A ρ s₀ τ x := by
  unfold daviesWeight; positivity

theorem daviesWeight_le (hρ : 0 ≤ ρ) (hτ : 0 < s₀ + τ) (x : M) :
    daviesWeight A ρ s₀ τ x ≤ ρ ^ 2 / (2 * (s₀ + τ)) :=
  div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (daviesTrunc_nonneg hρ x) (daviesTrunc_le A ρ x) 2) (by positivity)

theorem daviesWeight_of_mem (hρ : 0 ≤ ρ) {x : M} (hx : x ∈ A) : daviesWeight A ρ s₀ τ x = 0 := by
  simp [daviesWeight, daviesTrunc_of_mem hρ hx]

/-- The weight is nonincreasing in `τ`. -/
theorem daviesWeight_antitone (hs : 0 < s₀ + τ) {τ' : ℝ} (h : τ ≤ τ') (x : M) :
    daviesWeight A ρ s₀ τ' x ≤ daviesWeight A ρ s₀ τ x := by
  unfold daviesWeight
  have := sq_nonneg (daviesTrunc A ρ x)
  exact div_le_div_of_nonneg_left this (by positivity) (by linarith)

/-- Lower bound on a set `B` at distance `≥ r` from `A`: `min r ρ ^ 2 / (2 (s₀ + τ)) ≤ ξ`. -/
theorem le_daviesWeight (hA : A.Nonempty) (hρ : 0 ≤ ρ) (hs : 0 < s₀ + τ) {r : ℝ} (hr : 0 ≤ r) {x : M}
    (h : ∀ a ∈ A, r ≤ (edist x a).toReal) :
    min r ρ ^ 2 / (2 * (s₀ + τ)) ≤ daviesWeight A ρ s₀ τ x := by
  unfold daviesWeight
  have h1 := min_le_daviesTrunc (ρ := ρ) (le_daviesDist hA h)
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (le_min hr hρ) h1 2) (by positivity)

/-- `ξ(τ, ·)` is Lipschitz with constant `ρ / (s₀ + τ)`. -/
theorem lipschitzWith_daviesWeight (hA : A.Nonempty) (hρ : 0 ≤ ρ) (hs : 0 < s₀ + τ) :
    LipschitzWith (ρ / (s₀ + τ)).toNNReal (daviesWeight A ρ s₀ τ) := by
  refine lipschitzWith_of_abs_le fun x y ↦ ?_
  have hK : (((ρ / (s₀ + τ)).toNNReal : ℝ≥0) : ℝ) = ρ / (s₀ + τ) :=
    Real.coe_toNNReal _ (by positivity)
  rw [hK]
  have h1 := abs_sub_le_of_lipschitzWith (lipschitzWith_daviesTrunc hA ρ) x y
  simp only [NNReal.coe_one, one_mul] at h1
  have hx := daviesTrunc_nonneg (A := A) hρ x
  have hy := daviesTrunc_nonneg (A := A) hρ y
  have hxρ := daviesTrunc_le A ρ x
  have hyρ := daviesTrunc_le A ρ y
  unfold daviesWeight
  rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * (s₀ + τ)), div_le_iff₀ (by positivity)]
  have : |daviesTrunc A ρ x ^ 2 - daviesTrunc A ρ y ^ 2| =
      |daviesTrunc A ρ x - daviesTrunc A ρ y| * (daviesTrunc A ρ x + daviesTrunc A ρ y) := by
    rw [← abs_of_nonneg (add_nonneg hx hy), ← abs_mul]
    congr 1; ring
  rw [this]
  have e : ρ / (s₀ + τ) * (edist x y).toReal * (2 * (s₀ + τ)) = 2 * ρ * (edist x y).toReal := by
    field_simp
  rw [e]
  calc |daviesTrunc A ρ x - daviesTrunc A ρ y| * (daviesTrunc A ρ x + daviesTrunc A ρ y)
      ≤ (edist x y).toReal * (2 * ρ) :=
        mul_le_mul h1 (by linarith) (add_nonneg hx hy) ENNReal.toReal_nonneg
    _ = 2 * ρ * (edist x y).toReal := by ring

/-- Derivative of the weight in `τ`: `∂_τ ξ = - min (d(x, A)) ρ ^ 2 / (2 (s₀ + τ)²)`. -/
theorem hasDerivAt_daviesWeight (hs : 0 < s₀ + τ) (x : M) :
    HasDerivAt (fun τ' ↦ daviesWeight A ρ s₀ τ' x)
      (-(daviesTrunc A ρ x ^ 2) / (2 * (s₀ + τ) ^ 2)) τ := by
  have hd : HasDerivAt (fun τ' : ℝ ↦ 2 * (s₀ + τ')) 2 τ := by
    simpa using ((hasDerivAt_id τ).const_add s₀).const_mul 2
  have h := (hasDerivAt_const τ (daviesTrunc A ρ x ^ 2)).div hd (by positivity)
  refine h.congr_deriv ?_
  field_simp
  ring

/-- `|e^a - e^b| ≤ e^m |a - b|` for `a, b ≤ m`. -/
theorem abs_exp_sub_exp_le {a b m : ℝ} (ha : a ≤ m) (hb : b ≤ m) :
    |Real.exp a - Real.exp b| ≤ Real.exp m * |a - b| := by
  have key : ∀ {a b : ℝ}, b ≤ a → a ≤ m → Real.exp a - Real.exp b ≤ Real.exp m * (a - b) := by
    intro a b hba ham
    have h1 := Real.add_one_le_exp (-(a - b))
    have h2 : Real.exp b = Real.exp a * Real.exp (-(a - b)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp a ≤ Real.exp m := Real.exp_le_exp.mpr ham
    have h4 := Real.exp_pos a
    have h5 : Real.exp a - Real.exp b ≤ Real.exp a * (a - b) := by
      rw [h2]; nlinarith
    have h6 : 0 ≤ a - b := by linarith
    nlinarith
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (by linarith [Real.exp_le_exp.mpr h]), abs_of_nonneg (by linarith)]
    exact key h ha
  · rw [abs_of_nonpos (by linarith [Real.exp_le_exp.mpr h]), abs_of_nonpos (by linarith)]
    have := key h hb
    linarith

/-- The exponential of the weight is Lipschitz with constant `e^(ρ²/(2(s₀+τ))) ρ/(s₀+τ)`. -/
theorem lipschitzWith_exp_daviesWeight {A : Set M} {ρ s₀ τ : ℝ} (hA : A.Nonempty) (hρ : 0 ≤ ρ)
    (hs : 0 < s₀ + τ) :
    LipschitzWith (Real.exp (ρ ^ 2 / (2 * (s₀ + τ))) * (ρ / (s₀ + τ))).toNNReal
      (fun x ↦ Real.exp (daviesWeight A ρ s₀ τ x)) := by
  refine lipschitzWith_of_abs_le fun x y ↦ ?_
  have hK : ((Real.exp (ρ ^ 2 / (2 * (s₀ + τ))) * (ρ / (s₀ + τ))).toNNReal : ℝ) =
      Real.exp (ρ ^ 2 / (2 * (s₀ + τ))) * (ρ / (s₀ + τ)) :=
    Real.coe_toNNReal _ (by positivity)
  rw [hK]
  have h1 := abs_sub_le_of_lipschitzWith (lipschitzWith_daviesWeight hA hρ hs) x y
  have hKc : (((ρ / (s₀ + τ)).toNNReal : ℝ≥0) : ℝ) = ρ / (s₀ + τ) :=
    Real.coe_toNNReal _ (by positivity)
  rw [hKc] at h1
  calc |Real.exp (daviesWeight A ρ s₀ τ x) - Real.exp (daviesWeight A ρ s₀ τ y)|
      ≤ Real.exp (ρ ^ 2 / (2 * (s₀ + τ))) * |daviesWeight A ρ s₀ τ x - daviesWeight A ρ s₀ τ y| :=
        abs_exp_sub_exp_le (daviesWeight_le hρ hs x) (daviesWeight_le hρ hs y)
    _ ≤ Real.exp (ρ ^ 2 / (2 * (s₀ + τ))) * (ρ / (s₀ + τ) * (edist x y).toReal) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = _ := by ring

end Metric

section Manifold

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  [CompleteSpace M] {μ : Measure M} {A : Set M} {ρ s₀ τ : ℝ}

/-- `‖∇ min (d(·, A)) ρ‖ ≤ 1` at every point. -/
theorem norm_rgrad_daviesTrunc_le (hA : A.Nonempty) (ρ : ℝ) (y : M) :
    ‖rgrad (E := 𝔼 n) (daviesTrunc A ρ) y‖ ≤ 1 := by
  simpa using norm_rgrad_le_of_lipschitzWith (E := 𝔼 n) (lipschitzWith_daviesTrunc hA ρ) y

/-- The gradient of a constant multiple of a square, at a differentiability point. -/
theorem rgrad_const_mul_sq {T : M → ℝ} {y : M} (a : ℝ) (hT : MDiffAt T y) :
    rgrad (E := 𝔼 n) (fun z ↦ a * T z ^ 2) y = (a * (2 * T y)) • rgrad (E := 𝔼 n) T y := by
  have hh : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ a * s ^ 2) (a * (2 * t)) t := fun t ↦ by
    simpa using (hasDerivAt_pow 2 t).const_mul a
  rw [rgrad_comp (h := fun s : ℝ ↦ a * s ^ 2) (hh _).differentiableAt hT, (hh _).deriv]

/-- **A.e. gradient bound for the weight**: `‖∇ξ(τ, ·)‖ ≤ min (d(·, A)) ρ / (s₀ + τ)` a.e. -/
theorem ae_norm_rgrad_daviesWeight_le (hμ : IsRiemannianVolume n M μ) (hA : A.Nonempty)
    (hρ : 0 ≤ ρ) (hs : 0 < s₀ + τ) :
    ∀ᵐ x ∂μ, ‖rgrad (E := 𝔼 n) (daviesWeight A ρ s₀ τ) x‖ ≤ daviesTrunc A ρ x / (s₀ + τ) := by
  filter_upwards [ae_mdifferentiableAt_of_lipschitzWith hμ (lipschitzWith_daviesTrunc hA ρ)] with
    x hT
  have hfun : daviesWeight A ρ s₀ τ = fun z ↦ (1 / (2 * (s₀ + τ))) * daviesTrunc A ρ z ^ 2 := by
    funext z; unfold daviesWeight; ring
  rw [hfun, rgrad_const_mul_sq _ hT, norm_smul, Real.norm_eq_abs]
  have hT0 := daviesTrunc_nonneg (A := A) hρ x
  have hg := norm_rgrad_daviesTrunc_le (n := n) hA ρ x
  have hc : 0 ≤ 1 / (2 * (s₀ + τ)) * (2 * daviesTrunc A ρ x) := by positivity
  rw [abs_of_nonneg hc]
  calc 1 / (2 * (s₀ + τ)) * (2 * daviesTrunc A ρ x) * ‖rgrad (E := 𝔼 n) (daviesTrunc A ρ) x‖
      ≤ 1 / (2 * (s₀ + τ)) * (2 * daviesTrunc A ρ x) * 1 := mul_le_mul_of_nonneg_left hg hc
    _ = daviesTrunc A ρ x / (s₀ + τ) := by field_simp

/-- **Hamilton-Jacobi inequality** `∂_τ ξ + ½ |∇ξ|² ≤ 0` almost everywhere. -/
theorem ae_deriv_daviesWeight_add_le (hμ : IsRiemannianVolume n M μ) (hA : A.Nonempty)
    (hρ : 0 ≤ ρ) (hs : 0 < s₀ + τ) :
    ∀ᵐ x ∂μ, deriv (fun τ' ↦ daviesWeight A ρ s₀ τ' x) τ +
      1 / 2 * ‖rgrad (E := 𝔼 n) (daviesWeight A ρ s₀ τ) x‖ ^ 2 ≤ 0 := by
  filter_upwards [ae_norm_rgrad_daviesWeight_le (n := n) hμ hA hρ hs] with x hx
  rw [(hasDerivAt_daviesWeight (A := A) (ρ := ρ) hs x).deriv]
  have hT0 := daviesTrunc_nonneg (A := A) hρ x
  have h2 : ‖rgrad (E := 𝔼 n) (daviesWeight A ρ s₀ τ) x‖ ^ 2 ≤
      (daviesTrunc A ρ x / (s₀ + τ)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hx 2
  have e : -(daviesTrunc A ρ x ^ 2) / (2 * (s₀ + τ) ^ 2) +
      1 / 2 * (daviesTrunc A ρ x / (s₀ + τ)) ^ 2 = 0 := by
    field_simp; ring
  linarith

/-- **A.e. gradient bound for `e^ξ`**: `‖∇ e^ξ‖ ≤ e^ξ min (d(·, A)) ρ / (s₀ + τ)`. -/
theorem ae_norm_rgrad_exp_daviesWeight_le (hμ : IsRiemannianVolume n M μ) (hA : A.Nonempty)
    (hρ : 0 ≤ ρ) (hs : 0 < s₀ + τ) :
    ∀ᵐ x ∂μ, ‖rgrad (E := 𝔼 n) (fun z ↦ Real.exp (daviesWeight A ρ s₀ τ z)) x‖ ≤
      Real.exp (daviesWeight A ρ s₀ τ x) * (daviesTrunc A ρ x / (s₀ + τ)) := by
  filter_upwards [ae_norm_rgrad_daviesWeight_le (n := n) hμ hA hρ hs,
    ae_mdifferentiableAt_of_lipschitzWith hμ (lipschitzWith_daviesWeight hA hρ hs)] with x hx hd
  rw [rgrad_comp (h := Real.exp) (Real.differentiableAt_exp) hd, Real.deriv_exp, norm_smul,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le

/-! ### Spatial cutoffs -/

/-- The cutoff `ψ_R(x) = max 0 (min 1 (2 - d(p, x) / R))`. -/
def daviesCutoff (p : M) (R : ℝ) (x : M) : ℝ := max 0 (min 1 (2 - distFn p x / R))

theorem daviesCutoff_mem_Icc (p : M) (R : ℝ) (x : M) : daviesCutoff p R x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem daviesCutoff_eq_one {p : M} {R : ℝ} (hR : 0 < R) {x : M} (hx : distFn p x ≤ R) :
    daviesCutoff p R x = 1 := by
  have h : 1 ≤ 2 - distFn p x / R := by
    have : distFn p x / R ≤ 1 := (div_le_one hR).mpr hx
    linarith
  simp [daviesCutoff, min_eq_left h]

theorem daviesCutoff_eq_zero {p : M} {R : ℝ} (hR : 0 < R) {x : M} (hx : 2 * R ≤ distFn p x) :
    daviesCutoff p R x = 0 := by
  have h : 2 - distFn p x / R ≤ 0 := by
    have : 2 ≤ distFn p x / R := (le_div_iff₀ hR).mpr (by linarith)
    linarith
  have h1 : min 1 (2 - distFn p x / R) = 2 - distFn p x / R := min_eq_right (by linarith)
  simp [daviesCutoff, h1, h]

/-- The clamp `max 0 (min 1 ·)` is `1`-Lipschitz. -/
theorem abs_clamp_sub_clamp_le (a b : ℝ) :
    |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
  have h := abs_le.mp (le_refl |a - b|)
  rw [abs_le]
  refine ⟨?_, ?_⟩ <;> simp only [max_def, min_def] <;> split_ifs <;> linarith [h.1, h.2]

theorem lipschitzWith_daviesCutoff (p : M) {R : ℝ} (hR : 0 < R) :
    LipschitzWith (1 / R).toNNReal (daviesCutoff p R) := by
  refine lipschitzWith_of_abs_le fun x y ↦ ?_
  have hK : (((1 / R).toNNReal : ℝ≥0) : ℝ) = 1 / R := Real.coe_toNNReal _ (by positivity)
  rw [hK]
  have h1 := abs_sub_le_of_lipschitzWith (lipschitzWith_distFn p) x y
  simp only [NNReal.coe_one, one_mul] at h1
  refine (abs_clamp_sub_clamp_le _ _).trans ?_
  have e : 2 - distFn p x / R - (2 - distFn p y / R) = -((distFn p x - distFn p y) / R) := by ring
  rw [e, abs_neg, abs_div, abs_of_pos hR, div_eq_mul_inv, ← one_div, mul_comm]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- `‖∇ψ_R‖ ≤ 1 / R` at every point. -/
theorem norm_rgrad_daviesCutoff_le (p : M) {R : ℝ} (hR : 0 < R) (y : M) :
    ‖rgrad (E := 𝔼 n) (daviesCutoff p R) y‖ ≤ 1 / R := by
  have h := norm_rgrad_le_of_lipschitzWith (E := 𝔼 n) (lipschitzWith_daviesCutoff p hR) y
  rwa [Real.coe_toNNReal _ (by positivity)] at h

theorem tsupport_daviesCutoff_subset (p : M) {R : ℝ} (hR : 0 < R) :
    tsupport (daviesCutoff p R) ⊆ closedEBall p (ENNReal.ofReal (2 * R)) := by
  have hcl : IsClosed (closedEBall p (ENNReal.ofReal (2 * R))) := isClosed_closedEBall
  refine closure_minimal (fun x hx ↦ ?_) hcl
  have hxd : distFn p x < 2 * R := by
    by_contra h
    exact hx (daviesCutoff_eq_zero hR (not_lt.mp h))
  rw [mem_closedEBall]
  unfold distFn at hxd
  have hfin := edist_ne_top_of_connectedSpace p x
  rw [edist_comm, ← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal hxd.le

include n in
variable (n) in
theorem hasCompactSupport_daviesCutoff (p : M) {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (daviesCutoff p R) :=
  (isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) p
    ENNReal.ofReal_ne_top).of_isClosed_subset isClosed_closure (tsupport_daviesCutoff_subset p hR)

/-- Each point is eventually inside the plateau `ψ_R = 1`. -/
theorem eventually_daviesCutoff_eq_one (p x : M) : ∀ᶠ R : ℝ in atTop, daviesCutoff p R x = 1 := by
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (distFn p x)] with R hR hx
  exact daviesCutoff_eq_one hR hx

end Manifold

end RicciGeometry
