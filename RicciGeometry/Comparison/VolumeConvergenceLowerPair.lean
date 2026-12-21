module

public import RicciGeometry.Comparison.VolumeConvergenceLowerFrame
public import IntermediateCurvature.Analysis.HessGeodesic
public import RicciGeometry.Analysis.AreaFormula

/-!
# Separation along a segment from an almost orthonormal frame

Proof route, step 3 (good point; Wang–Zhu
(4.22)–(4.27)). Let `u = (u_1, …, u_n) : M → ℝⁿ` be smooth on an open set `W` of a complete
Riemannian `n`-manifold, `γ` a unit-speed minimizing segment from `b` to `a` inside `W`,
`D = d(a, b) > 0`. If the gradients of `u` are almost orthonormal at `a`
(`|⟨∇u_i, ∇u_j⟩(a) − δ_ij| ≤ ζ`, `nζ < 1`) and `∫_0^D |Hess u_i|(γ) ≤ H` for every `i`, then

  `‖u(a) − u(b)‖ ≥ D (√(1 − nζ) − nH)`.

Proof: the Taylor bound along the geodesic (`ofReal_abs_taylor_expMap_le`) gives
`u_i(a) − u_i(b) = D ⟨∇u_i(a), γ'(D)⟩ + O(D H)`, `|γ'(D)| = 1` (energy conservation), and the
lower frame bound `sum_inner_sq_ge_of_gram_defect`.

* `norm_le_sum_abs_coord` — `‖x‖ ≤ ∑ |x_i|` on `ℝⁿ`;
* **`le_norm_sub_of_isUnitSegment`** — the separation estimate;
* `surjective_mfderiv_of_gram_defect` — almost orthonormal gradients make `Du(x)` surjective.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- `‖x‖ ≤ Σᵢ |xᵢ|` on `ℝⁿ`. -/
theorem norm_le_sum_abs_coord {k : ℕ} (x : 𝔼 k) : ‖x‖ ≤ ∑ i, |x i| := by
  rw [EuclideanSpace.norm_eq]
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i ↦ |x i|)
    (fun i _ ↦ abs_nonneg _)
  calc √(∑ i, ‖x i‖ ^ 2) ≤ √((∑ i, |x i|) ^ 2) := by
        refine Real.sqrt_le_sqrt (le_trans (le_of_eq ?_) h)
        simp [Real.norm_eq_abs]
    _ = ∑ i, |x i| := Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

/-- **Separation along a segment.** If `u` is smooth on an open `W` containing a unit-speed
minimizing segment `γ` from `b` to `a` (`D = d(a, b) > 0`), the gradients of `u` at `a` are almost
orthonormal (`|⟨∇u_i, ∇u_j⟩(a) − δ_ij| ≤ ζ`, `nζ < 1`) and `∫_0^D |Hess u_i|(γ t) dt ≤ H` for
every `i` (`H ≥ 0`), then `D (√(1 − nζ) − nH) ≤ ‖u(a) − u(b)‖`. -/
theorem le_norm_sub_of_isUnitSegment {u : M → 𝔼 n} {W : Set M} (hW : IsOpen W)
    (hs : ∀ i, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (fun y ↦ u y i) W) {a b : M} {γ : ℝ → M}
    (hγ : IsUnitSegment b a γ) (hγW : ∀ t ∈ Icc 0 (edist b a).toReal, γ t ∈ W)
    (hD : 0 < (edist b a).toReal) {ζ H : ℝ} (hζ : 0 ≤ ζ) (hnζ : n * ζ < 1) (hH : 0 ≤ H)
    (hg : ∀ i j, |⟪rgrad (E := 𝔼 n) (fun y ↦ u y i) a, rgrad (E := 𝔼 n) (fun y ↦ u y j) a⟫ -
      if i = j then 1 else 0| ≤ ζ)
    (hint : ∀ i, ∫⁻ t in Ioo 0 (edist b a).toReal, hessNormE (𝔼 n) (fun y ↦ u y i) (γ t) ≤
      ENNReal.ofReal H) :
    (edist b a).toReal * (√(1 - n * ζ) - n * H) ≤ ‖u a - u b‖ := by
  obtain ⟨θ, hθ, -, hrep⟩ := hγ.exists_eq_expMap (E := 𝔼 n) hD
  set D := (edist b a).toReal with hDdef
  have hz : a = expMap (E := 𝔼 n) b (D • θ : 𝔼 n) := by
    rw [← hrep D ⟨hD.le, le_rfl⟩]; exact hγ.2.1.symm
  -- the Taylor bound for every component, before substituting `a`
  have htay0 : ∀ i, ENNReal.ofReal |u (expMap (E := 𝔼 n) b (D • θ : 𝔼 n)) i - u b i -
      D * ⟪rgrad (E := 𝔼 n) (fun y ↦ u y i) (expMap (E := 𝔼 n) b (D • θ : 𝔼 n)),
        dExp b (D • θ) θ⟫| ≤ ENNReal.ofReal D * ENNReal.ofReal H := by
    intro i
    have h := ofReal_abs_taylor_expMap_le hW (hs i) hθ hD.le fun t ht ↦ by
      rw [← hrep t ht]; exact hγW t ht
    have hint' : ∫⁻ t in Ioo 0 D, hessNormE (𝔼 n) (fun y ↦ u y i)
        (expMap (E := 𝔼 n) b (t • θ : 𝔼 n)) =
        ∫⁻ t in Ioo 0 D, hessNormE (𝔼 n) (fun y ↦ u y i) (γ t) :=
      setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        rw [hrep t (Ioo_subset_Icc_self ht)]
    rw [hint'] at h
    exact h.trans (by gcongr; exact hint i)
  clear_value D
  subst hz
  set a := expMap (E := 𝔼 n) b (D • θ : 𝔼 n) with ha
  set e : TangentSpace 𝓘(ℝ, 𝔼 n) a := dExp b (D • θ) θ with he
  have htay : ∀ i, |u a i - u b i -
      D * ⟪rgrad (E := 𝔼 n) (fun y ↦ u y i) a, e⟫| ≤ D * H := by
    intro i
    have h := htay0 i
    rw [← ENNReal.ofReal_mul hD.le] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hD.le hH)).1 h
  -- the frame bound at `a` with the unit vector `e`
  have he1 : ‖e‖ = 1 := (norm_dExp_smul_self (mem_geodesicDomain_of_complete b θ D)).trans hθ
  have hfr := sum_inner_sq_ge_of_gram_defect (E := TangentSpace 𝓘(ℝ, 𝔼 n) a)
    finrank_euclideanSpace_fin (fun i ↦ rgrad (E := 𝔼 n) (fun y ↦ u y i) a) hζ hnζ hg e
  rw [he1, one_pow, mul_one] at hfr
  set g : 𝔼 n := WithLp.toLp 2 (fun i ↦ ⟪rgrad (E := 𝔼 n) (fun y ↦ u y i) a, e⟫) with hgdef
  have hgi : ∀ i, g i = ⟪rgrad (E := 𝔼 n) (fun y ↦ u y i) a, e⟫ := fun i ↦ rfl
  have hgn : √(1 - n * ζ) ≤ ‖g‖ := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (hfr.trans (le_of_eq ?_))
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, hgi]
  set r : 𝔼 n := u a - u b - D • g with hr
  have hri : ∀ i, |r i| ≤ D * H := by
    intro i
    have : r i = u a i - u b i - D * ⟪rgrad (E := 𝔼 n) (fun y ↦ u y i) a, e⟫ := by
      simp [hr, hgi]
    rw [this]
    exact htay i
  have hrn : ‖r‖ ≤ n * (D * H) := by
    refine (norm_le_sum_abs_coord r).trans ?_
    calc ∑ i, |r i| ≤ ∑ _i : Fin n, D * H := Finset.sum_le_sum fun i _ ↦ hri i
      _ = n * (D * H) := by simp
  have hsplit : u a - u b = D • g + r := by rw [hr]; abel
  have htri : ‖D • g‖ - ‖r‖ ≤ ‖D • g + r‖ := by
    have := norm_sub_norm_le (D • g) (-r)
    simpa [norm_neg, sub_neg_eq_add] using this
  rw [hsplit]
  calc D * (√(1 - n * ζ) - n * H) = D * √(1 - n * ζ) - n * (D * H) := by ring
    _ ≤ D * ‖g‖ - ‖r‖ := by gcongr
    _ = ‖D • g‖ - ‖r‖ := by rw [norm_smul, Real.norm_of_nonneg hD.le]
    _ ≤ ‖D • g + r‖ := htri

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- If the gradients of `u` at `x` are almost orthonormal (`|⟨∇u_i, ∇u_j⟩(x) − δ_ij| ≤ ζ`,
`nζ < 1`), then `Du(x)` is surjective. -/
theorem surjective_mfderiv_of_gram_defect {u : M → 𝔼 n} {x : M}
    (hu : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) u x) {ζ : ℝ} (hζ : 0 ≤ ζ) (hnζ : n * ζ < 1)
    (hg : ∀ i j, |⟪rgrad (E := 𝔼 n) (fun y ↦ u y i) x, rgrad (E := 𝔼 n) (fun y ↦ u y j) x⟫ -
      if i = j then 1 else 0| ≤ ζ) :
    Function.Surjective (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) u x) := by
  set L := mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) u x with hL
  have hinj : Function.Injective
      (L : TangentSpace 𝓘(ℝ, 𝔼 n) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, 𝔼 n) (u x)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro e he
    have hcomp : ∀ i, ⟪rgrad (E := 𝔼 n) (fun y ↦ u y i) x, e⟫ = 0 := by
      intro i
      rw [inner_rgrad, mfderiv_component_apply hu]
      have : (show 𝔼 n from L e) = 0 := he
      rw [← hL, this]
      rfl
    have hfr := sum_inner_sq_ge_of_gram_defect (E := TangentSpace 𝓘(ℝ, 𝔼 n) x)
      finrank_euclideanSpace_fin (fun i ↦ rgrad (E := 𝔼 n) (fun y ↦ u y i) x) hζ hnζ hg e
    simp only [hcomp, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at hfr
    have hpos : 0 < 1 - n * ζ := by linarith
    have h0 : ‖e‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖e‖]
    have : ‖e‖ = 0 := by nlinarith [norm_nonneg e]
    exact norm_eq_zero.1 this
  have hfr : Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (u x)) := by
    have h1 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) = n := finrank_euclideanSpace_fin
    have h2 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (u x)) = n := finrank_euclideanSpace_fin
    rw [h1, h2]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hinj

end RicciGeometry
