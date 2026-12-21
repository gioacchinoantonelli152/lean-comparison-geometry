module

public import IntermediateCurvature.Splitting.Polarization
public import IntermediateCurvature.Analysis.HessNormContinuous
public import IntermediateCurvature.Analysis.BochnerPointwise
public import IntermediateCurvature.Analysis.WeakMaxPrinciple3

/-!
# Splitting maps (lecture notes, Definition 16.14, pp. 98–99)

**Definition 16.14.** Given `k ∈ ℕ`, `ε, r > 0` and `p ∈ M`, a *`(k, ε)`-splitting map on
`B_r(p)`* is a smooth map `u = (u_1, …, u_k) : B_r(p) → ℝᵏ` such that

* (i) `Δu_i = 0` for every `i = 1, …, k`;
* (ii) `sup_{B_r(p)} |∇u_i| ≤ 1 + ε` for every `i`;
* (iii) `(1 / Vol(B_r(p))) ∫_{B_r(p)} |⟨∇u_i, ∇u_j⟩ - δ_ij| dVol ≤ ε` for all `i, j`;
* (iv) `(r² / Vol(B_r(p))) ∫_{B_r(p)} |∇²u_i|² dVol ≤ ε` for every `i`.

Formal reading:

* `u` is a total family `Fin k → M → ℝ` (the convention of the intermediate-curvature source);
  every clause only refers to its values on the open ball `B_r(p) = eball p (ofReal r)`
  (`Δ`, `∇`, `∇²` are germ-local; see `IsSplittingMap.congr`); "smooth on `B_r(p)`" is
  `ContMDiffOn … ∞ (u i) (B_r(p))`;
* `Δ = IntermediateCurvature.rlap`, `∇ = rgrad`, `∇² = rhess`, `|∇²u|² = hsNormSq` (squared
  Hilbert–Schmidt norm); the supremum in (ii) is written pointwise;
* the averages are written as integral bounds `∫ ≤ ε · Vol` with **lower Lebesgue integrals**
  `∫⁻` of `ENNReal.ofReal` of the (nonnegative) integrands, so that no integrability is hidden
  (a Bochner integral of a non-integrable `|∇²u_i|²` would be the junk value `0`). For a
  measure with `0 < Vol(B_r(p)) < ∞` (e.g. the Riemannian volume of a complete manifold) this is
  the printed average form, `isSplittingMap_iff_average`;
* `k = 0` is allowed (all clauses are then vacuous, `isSplittingMap_zero`); `ε` and `r` are
  parameters, their positivity being assumed by the theorems that use the notion; `μ` is a
  parameter (the theorems assume `IsRiemannianVolume n M μ`).

API: `IsSplittingMap.mono` (in `ε`), `IsSplittingMap.congr` (only the values on the ball
matter), `IsSplittingMap.sub_const` (normalization `u ↦ u - c`), `IsSplittingMap.restrict`
(change of ball `B_R(p) → B_ρ(p)` with a volume ratio).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M]

variable (n) in
/-- **Definition 16.14** (lecture notes, pp. 98–99): `u = (u_1, …, u_k)` is a
**`(k, ε)`-splitting map on `B_r(p)`** for the measure `μ` (the Riemannian volume in all uses):
`u` is smooth on the open ball `B_r(p)` and, on it,
(i) `Δu_i = 0`; (ii) `|∇u_i| ≤ 1 + ε`;
(iii) `∫_{B_r(p)} |⟨∇u_i, ∇u_j⟩ - δ_ij| ≤ ε Vol(B_r(p))` for all `i, j`;
(iv) `r² ∫_{B_r(p)} |∇²u_i|² ≤ ε Vol(B_r(p))` for all `i`
(lower Lebesgue integrals, Hilbert–Schmidt norm). -/
def IsSplittingMap (μ : Measure M) (k : ℕ) (ε r : ℝ) (p : M) (u : Fin k → M → ℝ) : Prop :=
  (∀ i, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (u i) (eball p (ENNReal.ofReal r))) ∧
  (∀ i, ∀ y ∈ eball p (ENNReal.ofReal r), rlap (𝔼 n) (u i) y = 0) ∧
  (∀ i, ∀ y ∈ eball p (ENNReal.ofReal r), ‖rgrad (E := 𝔼 n) (u i) y‖ ≤ 1 + ε) ∧
  (∀ i j, ∫⁻ y in eball p (ENNReal.ofReal r),
      ENNReal.ofReal |⟪rgrad (E := 𝔼 n) (u i) y, rgrad (E := 𝔼 n) (u j) y⟫ -
        if i = j then 1 else 0| ∂μ ≤
      ENNReal.ofReal ε * μ (eball p (ENNReal.ofReal r))) ∧
  (∀ i, ENNReal.ofReal (r ^ 2) * ∫⁻ y in eball p (ENNReal.ofReal r),
      ENNReal.ofReal (hsNormSq (rhess (𝔼 n) (u i) y)) ∂μ ≤
      ENNReal.ofReal ε * μ (eball p (ENNReal.ofReal r)))

variable {μ : Measure M} {k : ℕ} {ε r : ℝ} {p : M} {u : Fin k → M → ℝ}

namespace IsSplittingMap

/-- Clause "smooth on `B_r(p)`". -/
theorem smooth (h : IsSplittingMap n μ k ε r p u) (i : Fin k) :
    ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (u i) (eball p (ENNReal.ofReal r)) := h.1 i

/-- Clause (i): `Δu_i = 0` on `B_r(p)`. -/
theorem harmonic (h : IsSplittingMap n μ k ε r p u) (i : Fin k) {y : M}
    (hy : y ∈ eball p (ENNReal.ofReal r)) : rlap (𝔼 n) (u i) y = 0 := h.2.1 i y hy

/-- Clause (ii): `|∇u_i| ≤ 1 + ε` on `B_r(p)`. -/
theorem norm_rgrad_le (h : IsSplittingMap n μ k ε r p u) (i : Fin k) {y : M}
    (hy : y ∈ eball p (ENNReal.ofReal r)) : ‖rgrad (E := 𝔼 n) (u i) y‖ ≤ 1 + ε :=
  h.2.2.1 i y hy

/-- Clause (iii): the entrywise `L¹` Gram defect. -/
theorem lintegral_gram_le (h : IsSplittingMap n μ k ε r p u) (i j : Fin k) :
    ∫⁻ y in eball p (ENNReal.ofReal r),
      ENNReal.ofReal |⟪rgrad (E := 𝔼 n) (u i) y, rgrad (E := 𝔼 n) (u j) y⟫ -
        if i = j then 1 else 0| ∂μ ≤
      ENNReal.ofReal ε * μ (eball p (ENNReal.ofReal r)) := h.2.2.2.1 i j

/-- Clause (iv): the scale-invariant `L²` Hessian bound. -/
theorem lintegral_hess_le (h : IsSplittingMap n μ k ε r p u) (i : Fin k) :
    ENNReal.ofReal (r ^ 2) * ∫⁻ y in eball p (ENNReal.ofReal r),
      ENNReal.ofReal (hsNormSq (rhess (𝔼 n) (u i) y)) ∂μ ≤
      ENNReal.ofReal ε * μ (eball p (ENNReal.ofReal r)) := h.2.2.2.2 i

/-- **Monotonicity in `ε`**: a `(k, ε)`-splitting map is a `(k, ε')`-splitting map for
`ε ≤ ε'`. -/
theorem mono (h : IsSplittingMap n μ k ε r p u) {ε' : ℝ} (hε : ε ≤ ε') :
    IsSplittingMap n μ k ε' r p u := by
  have hm : ENNReal.ofReal ε * μ (eball p (ENNReal.ofReal r)) ≤
      ENNReal.ofReal ε' * μ (eball p (ENNReal.ofReal r)) := by
    gcongr
  exact ⟨h.1, h.2.1, fun i y hy ↦ (h.norm_rgrad_le i hy).trans (by linarith),
    fun i j ↦ (h.lintegral_gram_le i j).trans hm, fun i ↦ (h.lintegral_hess_le i).trans hm⟩

end IsSplittingMap

/-- For `k = 0` every clause is vacuous: the empty map is a `(0, ε)`-splitting map. -/
theorem isSplittingMap_zero (u : Fin 0 → M → ℝ) : IsSplittingMap n μ 0 ε r p u :=
  ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- **Average form** of Definition 16.14: when `0 < Vol(B_r(p)) < ∞`, clauses (iii) and (iv)
are the printed averages `⨍_{B_r(p)} |⟨∇u_i, ∇u_j⟩ - δ_ij| ≤ ε` and
`r² ⨍_{B_r(p)} |∇²u_i|² ≤ ε`. -/
theorem isSplittingMap_iff_average (h0 : μ (eball p (ENNReal.ofReal r)) ≠ 0)
    (htop : μ (eball p (ENNReal.ofReal r)) ≠ ⊤) :
    IsSplittingMap n μ k ε r p u ↔
      (∀ i, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (u i) (eball p (ENNReal.ofReal r))) ∧
      (∀ i, ∀ y ∈ eball p (ENNReal.ofReal r), rlap (𝔼 n) (u i) y = 0) ∧
      (∀ i, ∀ y ∈ eball p (ENNReal.ofReal r), ‖rgrad (E := 𝔼 n) (u i) y‖ ≤ 1 + ε) ∧
      (∀ i j, ⨍⁻ y in eball p (ENNReal.ofReal r),
          ENNReal.ofReal |⟪rgrad (E := 𝔼 n) (u i) y, rgrad (E := 𝔼 n) (u j) y⟫ -
            if i = j then 1 else 0| ∂μ ≤ ENNReal.ofReal ε) ∧
      (∀ i, ENNReal.ofReal (r ^ 2) * ⨍⁻ y in eball p (ENNReal.ofReal r),
          ENNReal.ofReal (hsNormSq (rhess (𝔼 n) (u i) y)) ∂μ ≤ ENNReal.ofReal ε) := by
  simp only [IsSplittingMap, setLAverage_eq, ← mul_div_assoc, ENNReal.div_le_iff h0 htop]

/-- Only the values of `u` on `B_r(p)` matter. -/
theorem IsSplittingMap.congr [OpensMeasurableSpace M] (h : IsSplittingMap n μ k ε r p u)
    {v : Fin k → M → ℝ} (hv : ∀ i, EqOn (v i) (u i) (eball p (ENNReal.ofReal r))) :
    IsSplittingMap n μ k ε r p v := by
  have hB : IsOpen (eball p (ENNReal.ofReal r)) := isOpen_eball
  have hev : ∀ i, ∀ y ∈ eball p (ENNReal.ofReal r), v i =ᶠ[𝓝 y] u i := fun i y hy ↦
    eventuallyEq_of_mem (hB.mem_nhds hy) (hv i)
  have hC2 : ∀ i, ∀ y ∈ eball p (ENNReal.ofReal r), CMDiffAt 2 (u i) y := fun i y hy ↦
    ((h.smooth i).contMDiffAt (hB.mem_nhds hy)).of_le (by simp)
  have hgrad : ∀ i, ∀ y ∈ eball p (ENNReal.ofReal r),
      rgrad (E := 𝔼 n) (v i) y = rgrad (E := 𝔼 n) (u i) y := fun i y hy ↦
    rgrad_congr (hev i y hy)
  have hhess : ∀ i, ∀ y ∈ eball p (ENNReal.ofReal r),
      rhess (𝔼 n) (v i) y = rhess (𝔼 n) (u i) y := fun i y hy ↦
    rhess_congr (hC2 i y hy) (hev i y hy)
  refine ⟨fun i ↦ (h.smooth i).congr (hv i), fun i y hy ↦ ?_, fun i y hy ↦ ?_,
    fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [rlap_congr (hC2 i y hy) (hev i y hy)]; exact h.harmonic i hy
  · rw [hgrad i y hy]; exact h.norm_rgrad_le i hy
  · refine le_trans (le_of_eq ?_) (h.lintegral_gram_le i j)
    refine setLIntegral_congr_fun hB.measurableSet fun y hy ↦ ?_
    rw [hgrad i y hy, hgrad j y hy]
  · refine le_trans (le_of_eq ?_) (h.lintegral_hess_le i)
    congr 1
    refine setLIntegral_congr_fun hB.measurableSet fun y hy ↦ ?_
    rw [hhess i y hy]

/-- **Normalization** `u ↦ u - c`: subtracting constants preserves the splitting property (used
with `c = u(p)`, since the product approximation of the source requires `u(p) = 0`). -/
theorem IsSplittingMap.sub_const [OpensMeasurableSpace M] (h : IsSplittingMap n μ k ε r p u)
    (c : Fin k → ℝ) : IsSplittingMap n μ k ε r p (fun i y ↦ u i y - c i) := by
  have hB : IsOpen (eball p (ENNReal.ofReal r)) := isOpen_eball
  have hC : ∀ i, ∀ y ∈ eball p (ENNReal.ofReal r), CMDiffAt ∞ (u i) y := fun i y hy ↦
    (h.smooth i).contMDiffAt (hB.mem_nhds hy)
  have hgrad : ∀ i, ∀ y ∈ eball p (ENNReal.ofReal r),
      rgrad (E := 𝔼 n) (fun z ↦ u i z - c i) y = rgrad (E := 𝔼 n) (u i) y := fun i y hy ↦
    rgrad_sub_const (c i) ((hC i y hy).mdifferentiableAt (by simp))
  have hev : ∀ i, ∀ y ∈ eball p (ENNReal.ofReal r),
      rgrad (E := 𝔼 n) (fun z ↦ u i z - c i) =ᶠ[𝓝 y] rgrad (E := 𝔼 n) (u i) := fun i y hy ↦
    eventuallyEq_of_mem (hB.mem_nhds hy) fun z hz ↦ hgrad i z hz
  have hdu : ∀ i, ∀ y ∈ eball p (ENNReal.ofReal r),
      MDiffAt (T% (rgrad (E := 𝔼 n) (u i))) y := fun i y hy ↦
    mdifferentiableAt_rgrad ((hC i y hy).of_le (by simp))
  have hdv : ∀ i, ∀ y ∈ eball p (ENNReal.ofReal r),
      MDiffAt (T% (rgrad (E := 𝔼 n) (fun z ↦ u i z - c i))) y := fun i y hy ↦
    mdifferentiableAt_rgrad (((hC i y hy).sub contMDiffAt_const).of_le (by simp))
  have hhess : ∀ i, ∀ y ∈ eball p (ENNReal.ofReal r),
      rhess (𝔼 n) (fun z ↦ u i z - c i) y = rhess (𝔼 n) (u i) y := fun i y hy ↦
    cov_congr (hdv i y hy) (hdu i y hy) (hev i y hy)
  refine ⟨fun i ↦ (h.smooth i).sub contMDiffOn_const, fun i y hy ↦ ?_, fun i y hy ↦ ?_,
    fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [rlap_eq, rdiv_congr (hdv i y hy) (hdu i y hy) (hev i y hy), ← rlap_eq]
    exact h.harmonic i hy
  · rw [hgrad i y hy]; exact h.norm_rgrad_le i hy
  · refine le_trans (le_of_eq ?_) (h.lintegral_gram_le i j)
    refine setLIntegral_congr_fun hB.measurableSet fun y hy ↦ ?_
    rw [hgrad i y hy, hgrad j y hy]
  · refine le_trans (le_of_eq ?_) (h.lintegral_hess_le i)
    congr 1
    refine setLIntegral_congr_fun hB.measurableSet fun y hy ↦ ?_
    rw [hhess i y hy]

/-- **Change of ball**: a `(k, ε)`-splitting map on `B_R(p)` is a
`(k, D ε)`-splitting map on `B_ρ(p)` for `0 ≤ ρ ≤ R` whenever
`Vol(B_R(p)) ≤ D Vol(B_ρ(p))` with `D ≥ 1` (e.g. by Bishop–Gromov). -/
theorem IsSplittingMap.restrict {R ρ D : ℝ} (h : IsSplittingMap n μ k ε R p u) (hε : 0 ≤ ε)
    (hρ : 0 ≤ ρ) (hρR : ρ ≤ R) (hD : 1 ≤ D)
    (hvol : μ (eball p (ENNReal.ofReal R)) ≤
      ENNReal.ofReal D * μ (eball p (ENNReal.ofReal ρ))) :
    IsSplittingMap n μ k (D * ε) ρ p u := by
  have hsub : eball p (ENNReal.ofReal ρ) ⊆ eball p (ENNReal.ofReal R) :=
    eball_subset_eball (ENNReal.ofReal_le_ofReal hρR)
  have hm : ENNReal.ofReal ε * μ (eball p (ENNReal.ofReal R)) ≤
      ENNReal.ofReal (D * ε) * μ (eball p (ENNReal.ofReal ρ)) := by
    rw [ENNReal.ofReal_mul (by linarith), mul_comm (ENNReal.ofReal D), mul_assoc]
    gcongr
  refine ⟨fun i ↦ (h.smooth i).mono hsub, fun i y hy ↦ h.harmonic i (hsub hy),
    fun i y hy ↦ (h.norm_rgrad_le i (hsub hy)).trans (by nlinarith), fun i j ↦ ?_, fun i ↦ ?_⟩
  · exact (lintegral_mono_set hsub).trans ((h.lintegral_gram_le i j).trans hm)
  · refine le_trans ?_ ((h.lintegral_hess_le i).trans hm)
    gcongr ?_ * ?_
    · exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hρ hρR 2)
    · exact lintegral_mono_set hsub

end RicciGeometry
