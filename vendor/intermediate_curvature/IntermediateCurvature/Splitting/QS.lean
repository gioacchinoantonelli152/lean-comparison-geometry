module

public import IntermediateCurvature.Splitting.QSFinite
public import IntermediateCurvature.Metric.Geodesify

/-!
# QS: splitting maps give product approximations

GEO is applied at radius `A + 2` (the composition `GHClose.prodMap_comp` needs `T + 2ε₁ ≤ T'`), so the
midpoint radius, hence `qsRad`, is driven by `geoRad (A + 2) θ' (qsCover n)`.

Constants (explicit in `n, k, K, A, θ` up to the universe-free choices `geoRad`/`geoTau`, which
go through `Classical.choose` but quantify over `Type` only; no universe parameter):
* `qsTheta θ = min θ 1 / 24` (GEO accuracy), `qsRg n A θ = geoRad (A + 2) (qsTheta θ) (qsCover n)`
  (midpoint radius), `qsEps n A θ = min (min θ 1 / 12) (geoTau (A + 2) (qsTheta θ) (qsCover n))`
  (finite product approximation accuracy);
* `qsRad n k K A θ = qsRad5 k K (A + 1) (qsRg n A θ)`,
  `qsAlpha n k K A θ = qsAlpha5 n k K (A + 1) (qsRg n A θ) (qsEps n A θ)`.

**`exists_product_approx_of_splitting`**: for `n ≥ 2`, `Ric ≥ -α/t²` with `α = qsAlpha`, `u`
harmonic on `B_{qsRad t}(q)` with `|∇uᵃ| ≤ K`, `u(q) = 0` and `L¹`-small splitting defect
(`splitDefect1`), there are a proper geodesic `Y : Type u`, `y ∈ Y` and
`f : M → ℝᵏ × Y` (`ℓ²`) with `GHClose f q (0, y) (A t) (θ t)` and `|pr₁ f - u| ≤ θ t` on
`B̄_{A t}(q)`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The GEO accuracy `θ' = min θ 1 / 24`. -/
def qsTheta (θ : ℝ) : ℝ := min θ 1 / 24

/-- The midpoint radius `geoRad (A + 2) θ' (qsCover n)`. -/
def qsRg (n : ℕ) (A θ : ℝ) : ℝ := geoRad (A + 2) (qsTheta θ) (qsCover n)

/-- The accuracy of the finite approximation. -/
def qsEps (n : ℕ) (A θ : ℝ) : ℝ := min (min θ 1 / 12) (geoTau (A + 2) (qsTheta θ) (qsCover n))

/-- The radius of the harmonic ball. -/
def qsRad (n k : ℕ) (K A θ : ℝ) : ℝ := qsRad5 k K (A + 1) (qsRg n A θ)

/-- The admissible Ricci and defect bound. -/
def qsAlpha (n k : ℕ) (K A θ : ℝ) : ℝ := qsAlpha5 n k K (A + 1) (qsRg n A θ) (qsEps n A θ)

theorem qsTheta_pos {θ : ℝ} (hθ : 0 < θ) : 0 < qsTheta θ := by
  unfold qsTheta; have : 0 < min θ 1 := lt_min hθ one_pos; positivity

theorem qsEps_pos (n : ℕ) (A : ℝ) {θ : ℝ} (hθ : 0 < θ) : 0 < qsEps n A θ := by
  unfold qsEps
  have : 0 < min θ 1 := lt_min hθ one_pos
  exact lt_min (by positivity) (geoTau_pos _ _ _)

theorem qsRg_nonneg (n : ℕ) {A : ℝ} (hA : 0 < A) (θ : ℝ) : 0 ≤ qsRg n A θ :=
  le_trans (by linarith) (le_geoRad (A + 2) (qsTheta θ) (qsCover n))

theorem qsAlpha_nonneg (n k : ℕ) {K A θ : ℝ} (hK : 0 < K) (hA : 0 < A) (hθ : 0 < θ) :
    0 ≤ qsAlpha n k K A θ := by
  have hR : (0 : ℝ) ≤ A + 1 := by linarith
  have hRg := qsRg_nonneg n hA θ
  have hε := qsEps_pos n A hθ
  have hRp := qsRp_pos (k := k) hK.le hR hRg
  have hr := qsCell_pos (k := k) hK.le hR hRg hε
  have hW := one_le_qsW (k := k) hK.le hR hRg
  have hC := qsCBG_pos (k := k) n hK.le hR hRg hε
  unfold qsAlpha qsAlpha5 qsRad5
  refine le_min (by positivity) (le_min (div_nonneg hr.le (by positivity)) ?_)
  have := (segConst_pos (n - 1) (-1)).le
  exact div_nonneg (by positivity) (by positivity)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M] {μ : Measure M}

/-- **QS** (Q6): an `L¹`-almost splitting harmonic map gives a pointed GH approximation of
`B̄_{A t}(q)` by a ball of `ℝᵏ × Y`, `Y` proper and geodesic, whose first component is `u`. -/
theorem exists_product_approx_of_splitting (hn : 2 ≤ n) (hμ : IsRiemannianVolume n M μ)
    {k : ℕ} {K A θ t : ℝ} (hK : 0 < K) (hA : 0 < A) (hθ : 0 < θ) (ht : 0 < t)
    (hRic : RicciGE n M (-(qsAlpha n k K A θ / t ^ 2))) {q : M} {u : Fin k → M → ℝ}
    (hu : ∀ a, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (u a)
      (eball q (ENNReal.ofReal (qsRad n k K A θ * t))))
    (harm : ∀ a, ∀ y ∈ eball q (ENNReal.ofReal (qsRad n k K A θ * t)), rlap (𝔼 n) (u a) y = 0)
    (hgrad : ∀ a, ∀ y ∈ eball q (ENNReal.ofReal (qsRad n k K A θ * t)),
      ‖rgrad (E := 𝔼 n) (u a) y‖ ≤ K)
    (hq : ∀ a, u a q = 0)
    (hdef : ∫⁻ y in eball q (ENNReal.ofReal (qsRad n k K A θ * t)),
        ENNReal.ofReal (splitDefect1 (n := n) u t y) ∂μ ≤
      ENNReal.ofReal (qsAlpha n k K A θ) * μ (eball q (ENNReal.ofReal (qsRad n k K A θ * t)))) :
    ∃ (Y : Type u) (_ : MetricSpace Y), ProperSpace Y ∧ IsGeodesicSpace Y ∧
      ∃ (y : Y) (f : MetricOf M → WithLp 2 ((𝔼 k) × Y)),
        GHClose f (toMetricOf q) (WithLp.toLp 2 (0, y)) (A * t) (θ * t) ∧
        ∀ z ∈ closedEBall q (ENNReal.ofReal (A * t)),
          ‖(f (toMetricOf z)).fst - (WithLp.toLp 2 (fun a ↦ u a z) : 𝔼 k)‖ ≤ θ * t := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 0 < m := by omega
  set θ' := qsTheta θ with hθ'
  set ε := qsEps (m + 1) A θ with hε_def
  have hθ1 : 0 < min θ 1 := lt_min hθ one_pos
  have hθ'0 : 0 < θ' := qsTheta_pos hθ
  have hε0 : 0 < ε := qsEps_pos (m + 1) A hθ
  have hε12 : ε ≤ min θ 1 / 12 := min_le_left _ _
  have hεgeo : ε ≤ geoTau (A + 2) θ' (qsCover (m + 1)) := min_le_right _ _
  have hmin1 : min θ 1 ≤ 1 := min_le_right _ _
  have hminθ : min θ 1 ≤ θ := min_le_left _ _
  have hε1 : ε ≤ 1 := by linarith
  obtain ⟨Y₀, a₀, ha₀, f₀, hGH, hfst, hmid, hcov⟩ :=
    exists_finite_product_approx_succ hm hμ (R := A + 1) (Rg := qsRg (m + 1) A θ) hK
      (by linarith) (qsRg_nonneg _ hA θ) hε0 hε1 ht (qsAlpha_nonneg _ k hK hA hθ) le_rfl hRic
      hu harm hgrad hq hdef
  obtain ⟨Y, instY, hprop, hgeo, y, g, hg⟩ := exists_geodesic_model_scaled (R := A + 2)
    hθ'0 ht (qsCover (m + 1)) (⟨a₀, ha₀⟩ : Y₀) hcov
    (hmid.mono subset_rfl (by gcongr))
  have hcomp := hGH.prodMap_comp hasApproxSegments_of_normedSpace hgeo.hasApproxSegments hg
    (S := A * t) (by nlinarith) (by positivity) (by rw [hθ'] at *; unfold qsTheta at *; nlinarith)
    (by positivity)
  have herr : 6 * (ε * t + 2 * (θ' * t)) ≤ θ * t := by
    rw [hθ']; unfold qsTheta; nlinarith
  refine ⟨Y, instY, hprop, hgeo, y, fun x ↦ prodMapSnd g (f₀ x),
    ⟨hcomp.dist_base.trans herr, hcomp.distortion.mono subset_rfl herr,
      fun p hp ↦ (hcomp.dense p hp).imp fun x hx ↦ ⟨hx.1, hx.2.trans herr⟩⟩, fun z hz ↦ ?_⟩
  have hz' : z ∈ closedEBall q (ENNReal.ofReal ((A + 1) * t)) :=
    closedEBall_subset_closedEBall (ENNReal.ofReal_le_ofReal (by nlinarith)) hz
  exact (hfst z hz').trans (by nlinarith)

end IntermediateCurvature
