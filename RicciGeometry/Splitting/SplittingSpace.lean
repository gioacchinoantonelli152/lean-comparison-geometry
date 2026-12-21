module

public import RicciGeometry.Splitting.SplittingMapBridge
public import RicciGeometry.Splitting.AlmostSplittingConnected
public import IntermediateCurvature.Splitting.QS
public import IntermediateCurvature.Metric.ProductApprox
public import IntermediateCurvature.Metric.GeodesicLength

/-!
# Splitting maps give splitting spaces: an intermediate version of Theorem 16.16

Lecture notes, Theorem 16.16 (= 17.6), p. 99: for every `ε > 0` there is `δ > 0` such that if
`Ric ≥ -(n-1)δ` and `u : B_16(p) → ℝᵏ` is a `(k, δ)`-splitting map, then
`d_pGH((B_1(p), p), (B_1((z, 0ᵏ)), (z, 0ᵏ))) < ε` for some complete length metric space `Z`.

**This file does not prove Theorem 16.16.** It proves the intermediate
`splitting_space_of_splitting_map_of_ratio_of_connected`, which differs from the target in the
following ways:

* the radius `16` is replaced by an **unspecified** radius `Λ = Λ(n, k, ε)` (the non-explicit
  radius `qsRad` of the source's product approximation `exists_product_approx_of_splitting`);
* `δ` and `Λ` depend on `k` (the target has `δ = δ(n, ε)` uniform in `k`);
* it assumes `2 ≤ n` and `ConnectedSpace M`, which the notes do not.

The conclusion is the notes' (readings: `pghEDist` of the open unit balls, ℓ²
product `Z × ℝᵏ` with base point `(z, 0)`, strict inequality), with `Z` proper and geodesic,
hence complete and a length space.

Proof: normalize `u(p) = 0` (`IsSplittingMap.sub_const`), bound the source's `L¹` splitting
defect (`IsSplittingMap.lintegral_splitDefect1_le`), apply
`exists_product_approx_of_splitting` at scale `t = 1`, `A = 1`, and convert its closed-ball
approximation into the pointed GH distance of the open unit balls
(`pghEDist_eball_le_of_ghClose`), swapping the factors.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

universe u v

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The ℓ² products `ℝᵏ × Y` and `Y × ℝᵏ` are isometric by `(v, y) ↦ (y, v)`. -/
noncomputable def prodSwapEuclidean (k : ℕ) (Y : Type v) [MetricSpace Y] :
    WithLp 2 ((𝔼 k) × Y) ≃ᵢ WithLp 2 (Y × 𝔼 k) where
  toFun z := WithLp.toLp 2 (z.snd, z.fst)
  invFun w := WithLp.toLp 2 (w.snd, w.fst)
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := by
    refine Isometry.of_dist_eq fun z z' => ?_
    rw [WithLp.prod_dist_eq_add (p := 2) (by norm_num),
      WithLp.prod_dist_eq_add (p := 2) (by norm_num)]
    simp only [WithLp.fst, WithLp.snd]
    rw [add_comm]

/-- The source constant `qsAlpha` is positive. -/
theorem qsAlpha_pos' (n k : ℕ) {K A θ : ℝ} (hK : 0 < K) (hA : 0 < A) (hθ : 0 < θ) :
    0 < qsAlpha n k K A θ := by
  have hR : (0 : ℝ) ≤ A + 1 := by linarith
  have hRg := qsRg_nonneg n hA θ
  have hε := qsEps_pos n A hθ
  have hRp := qsRp_pos (k := k) hK.le hR hRg
  have hr := qsCell_pos (k := k) hK.le hR hRg hε
  have hW := one_le_qsW (k := k) hK.le hR hRg
  have hC := qsCBG_pos (k := k) n hK.le hR hRg hε
  unfold qsAlpha qsAlpha5 qsRad5
  refine lt_min (by positivity) (lt_min (div_pos hr (by positivity)) ?_)
  have := (segConst_pos (n - 1) (-1)).le
  exact div_pos (by positivity) (by positivity)

/-- The source radius `qsRad` is positive. -/
theorem qsRad_pos' (n k : ℕ) {K A θ : ℝ} (hK : 0 < K) (hA : 0 < A) :
    0 < qsRad n k K A θ := by
  have hR : (0 : ℝ) ≤ A + 1 := by linarith
  have hRg := qsRg_nonneg n hA θ
  have hRp := qsRp_pos (k := k) hK.le hR hRg
  unfold qsRad qsRad5
  positivity

/-- **Theorem 16.16, intermediate version** (unspecified radius `Λ` instead of `16`; `δ`, `Λ`
depending on `k`; `2 ≤ n`; `M` connected). Not the target: see the module docstring. -/
theorem splitting_space_of_splitting_map_of_ratio_of_connected (n k : ℕ) (hn : 2 ≤ n) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ Λ : ℝ, 0 < Λ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
        [CompleteSpace M] [ConnectedSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-(((n : ℝ) - 1) * δ)) →
        ∀ (p : M) (u : Fin k → M → ℝ), IsSplittingMap n μ k δ Λ p u →
          ∃ (Z : Type u) (_ : MetricSpace Z), CompleteSpace Z ∧ IsLengthSpace Z ∧ ∃ z : Z,
            pghEDist (EBall p 1) (EBall (WithLp.toLp 2 (z, (0 : 𝔼 k))) 1)
              (EBall.center p one_pos) (EBall.center _ one_pos) < ENNReal.ofReal ε := by
  set θ : ℝ := min ε 1 / 20 with hθdef
  have hm : 0 < min ε 1 := lt_min hε one_pos
  have hθ : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by have := min_le_right ε 1; rw [hθdef]; linarith
  have hθε : 10 * θ < ε := by have := min_le_left ε 1; rw [hθdef]; linarith
  set Λ := qsRad n k 2 1 θ with hΛdef
  set α := qsAlpha n k 2 1 θ with hαdef
  have hΛ : 0 < Λ := qsRad_pos' n k two_pos one_pos
  have hα : 0 < α := qsAlpha_pos' n k two_pos one_pos hθ
  set D : ℝ := (k : ℝ) ^ 2 + k / Λ + n + 1 with hDdef
  have hD : 0 < D := by positivity
  set β : ℝ := min 1 (α / D) with hβdef
  have hβ0 : 0 < β := lt_min one_pos (div_pos hα hD)
  have hβ1 : β ≤ 1 := min_le_left _ _
  have hβα : β * D ≤ α := by
    have := min_le_right 1 (α / D)
    rw [← hβdef] at this
    calc β * D ≤ α / D * D := mul_le_mul_of_nonneg_right this hD.le
      _ = α := div_mul_cancel₀ α hD.ne'
  refine ⟨β ^ 2, by positivity, Λ, hΛ, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ _ μ hμ hRic p u hu
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hv := hu.sub_const (fun i ↦ u i p)
  set v : Fin k → M → ℝ := fun i y ↦ u i y - u i p with hvdef
  have hRic' : RicciGE n M (-(α / 1 ^ 2)) := by
    have hle : -(α / 1 ^ 2) ≤ -(((n : ℝ) - 1) * β ^ 2) := by
      have hb2 : β ^ 2 ≤ β := by nlinarith
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have h1 : ((n : ℝ) - 1) * β ^ 2 ≤ n * β := by nlinarith
      have hnD : (n : ℝ) ≤ D := by
        have : (0 : ℝ) ≤ k / Λ := by positivity
        rw [hDdef]; nlinarith [sq_nonneg (k : ℝ)]
      have h2 : (n : ℝ) * β ≤ β * D := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hnD hβ0.le
      rw [one_pow, div_one]; linarith
    exact fun x e w ↦ le_trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (hRic x e w)
  have hrad : qsRad n k 2 1 θ * 1 = Λ := mul_one _
  have hkey : (k : ℝ) * ((k : ℝ) * β ^ 2) + k * (1 * (√(β ^ 2) / Λ)) ≤ α := by
    rw [Real.sqrt_sq hβ0.le]
    have h1 : (k : ℝ) * ((k : ℝ) * β ^ 2) ≤ k ^ 2 * β := by
      have : β ^ 2 ≤ β := by nlinarith
      nlinarith
    have h2 : (k : ℝ) * (1 * (β / Λ)) = β * (k / Λ) := by ring
    have h3 : β * D = k ^ 2 * β + β * (k / Λ) + β * (n + 1) := by rw [hDdef]; ring
    have h4 : 0 ≤ β * ((n : ℝ) + 1) := by positivity
    linarith
  obtain ⟨Y, instY, hprop, hgeo, y, f, hGH, -⟩ :=
    exists_product_approx_of_splitting (K := 2) (A := 1) (θ := θ) (t := 1) hn hμ two_pos one_pos
      hθ one_pos hRic' (q := p) (u := v)
      (by rw [hrad]; exact hv.smooth)
      (by rw [hrad]; exact fun i y hy ↦ hv.harmonic i hy)
      (by rw [hrad]; exact fun i y hy ↦ (hv.norm_rgrad_le i hy).trans (by nlinarith))
      (fun i ↦ sub_self _)
      (by
        rw [hrad]
        refine (hv.lintegral_splitDefect1_le (by positivity) hΛ zero_le_one).trans ?_
        gcongr)
  simp only [mul_one] at hGH
  have hX : HasApproxSegments (MetricOf M) :=
    (isLengthSpace_metricOf 𝓘(ℝ, 𝔼 n) M).hasApproxSegments
  have hb := pghEDist_eball_le_of_ghClose hX (hasApproxSegments_withLp_of_isGeodesicSpace hgeo)
    one_pos hθ hθ1 hGH
  have := hprop
  refine ⟨Y, instY, inferInstance, isLengthSpace_of_isGeodesicSpace hgeo, y, ?_⟩
  rw [← EBall.isometryEquiv_center (metricOfIsometryEquiv M) (a := toMetricOf p) (b := p) rfl,
    ← EBall.isometryEquiv_center (prodSwapEuclidean k Y) (a := WithLp.toLp 2 ((0 : 𝔼 k), y))
      (b := WithLp.toLp 2 (y, (0 : 𝔼 k))) rfl, pghEDist_congr]
  exact hb.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 hθε)

end RicciGeometry
