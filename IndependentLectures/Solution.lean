import IndependentChallenge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Isometry
import RicciGeometry.Comparison.BonnetMyers
import RicciGeometry.Comparison.BishopGromovFull
import RicciGeometry.Comparison.Theorem101
import RicciGeometry.Comparison.CalabiYau
import RicciGeometry.Splitting.CheegerGromoll
import RicciGeometry.BV.BishopGromovPerimeterRatios
import RicciGeometry.Measure.SmallBalls
import IntermediateCurvature.Foundations.CurvatureAlgebraRiemann
import IntermediateCurvature.Foundations.RiemannianVolume
import IntermediateCurvature.Geometry.ModelSpace
import IntermediateCurvature.Paper.Split

/-!
# Independent (blind) statements of five headline theorems of the lecture notes

Source: the author's lecture notes (printed page = PDF page).  Basic Riemannian notions
(`RicciLowerBound`, `IsRiemannianVolume`, ...) are reused from `IndependentSpec`
(`IndependentChallenge.lean`).

## Encoding notes (global)
* Universe: `M : Type u`, and the splitting factor `N : Type u` as well.
* Riemannian setting exactly as in `IndependentSpec.VolumeGrowthBound`:
  `[MetricSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]`, the smooth Riemannian
  bundle data, `[IsRiemannianManifold 𝓘(ℝ, E n) M]` (the metric is the Riemannian distance),
  `[CompleteSpace M] [ConnectedSpace M]` (connectedness is the author's ruling; completeness as
  in each statement of the notes).
* "Ric ≥ (n-1)k" is `RicciLowerBound M ((n-1) * k)`: that predicate says `c * ‖v‖^2 ≤ Ric(v,v)`
  for the constant `c`, so `c = (n-1) * k` (with `((n : ℝ) - 1)`).  "Ric ≥ 0" is `RicciLowerBound M 0`.
* `Vol` is a measure `μ` with `[MeasurableSpace M] [BorelSpace M]` and `IsRiemannianVolume μ`;
  balls `B_r(p)` are open balls `Metric.ball p r`.
-/

set_option autoImplicit false

open Bundle MeasureTheory Set Metric Manifold
open scoped ContDiff Manifold ENNReal Real

noncomputable section

namespace IndependentLectures

open IndependentSpec

universe u

/-- The model space `ℝⁿ` with the Euclidean norm. -/
abbrev E (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The model functions `sn_k` (notes, p. 43, used in Laplacian comparison, p. 45 and following):
the solution of `sn'' + k sn = 0`, `sn(0) = 0`, `sn'(0) = 1`, i.e.
`sin(√k t)/√k` for `k > 0`, `t` for `k = 0`, `sinh(√(-k) t)/√(-k)` for `k < 0`. -/
def sn (k t : ℝ) : ℝ :=
  if 0 < k then Real.sin (Real.sqrt k * t) / Real.sqrt k
  else if k = 0 then t
  else Real.sinh (Real.sqrt (-k) * t) / Real.sqrt (-k)

/-- `ω_n`, the Lebesgue measure of the unit ball of `ℝⁿ` (notes p. 31 for `ω_n`, p. 54 Thm 10.1).
Kept in `ℝ≥0∞`; it is finite. -/
def omega (n : ℕ) : ℝ≥0∞ := volume (Metric.ball (0 : E n) 1)

/-- The model volume `v(n,k,r) = n ω_n ∫_0^r sn_k(t)^{n-1} dt` of the ball of radius `r` in the
`n`-dimensional model space of constant curvature `k` (notes p. 45, "Notation"; formula via polar
coordinates `g = dr² + sn_k(r)² g_{S^{n-1}}`, p. 45).  `r : ℝ`. -/
def V (n : ℕ) (k r : ℝ) : ℝ :=
  (n : ℝ) * (omega n).toReal * ∫ t in (0 : ℝ)..r, sn k t ^ (n - 1)

/-- A geodesic line, metric-only (notes Definition 12.3, p. 64): `d(γ(t), γ(s)) = |t - s|` for all
`s, t ∈ ℝ`.  (The notes also require "unit-speed geodesic"; in a Riemannian manifold a
distance-preserving curve is automatically such, so the metric condition is used, as ruled.)
Equivalent to `Isometry γ`. -/
def IsLine {M : Type*} [MetricSpace M] (γ : ℝ → M) : Prop :=
  ∀ s t : ℝ, dist (γ t) (γ s) = |t - s|

/-! ## Bridge: the independent notions against the library's

The lemmas `riemann_eq`, `ricci_eq`, `ricciLowerBound_iff` and `isRiemannianVolume_imp` are copied
from the section `Bridge` of `IndependentSolution.lean` of the project `intermediate_curvature`
(same author, Apache-2.0); the remaining lemmas are new. -/

namespace Bridge

open Bundle VectorField
open scoped RealInnerProductSpace

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

section Curvature

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

theorem riemann_eq (x : M) (u v w : TangentSpace 𝓘(ℝ, 𝔼 n) x) :
    IndependentSpec.riemann x u v w = IntermediateCurvature.riemannCurvature x u v w := by
  simp only [IndependentSpec.riemann, IndependentSpec.nabla,
    IntermediateCurvature.riemannCurvature, FiberBundle.extend_apply_self]

theorem ricci_eq (x : M) (v : TangentSpace 𝓘(ℝ, 𝔼 n) x)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x)) :
    IndependentSpec.ricci x v v =
      ∑ i, ⟪IntermediateCurvature.riemannCurvature x v (e i) (e i), v⟫ := by
  rw [IntermediateCurvature.sum_inner_riemannCurvature_eq_ricci x e v,
    (IntermediateCurvature.curvTensor (E := 𝔼 n) x).ricci_eq_sum
      (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x)) v v]
  simp only [IndependentSpec.ricci, riemann_eq]
  rfl

theorem ricciLowerBound_iff (k : ℝ) :
    IndependentSpec.RicciLowerBound (n := n) M k ↔ IntermediateCurvature.RicciGE n M k := by
  constructor
  · intro h x e v
    rw [← ricci_eq x v e]; exact h x v
  · intro h x v
    obtain ⟨e⟩ : Nonempty (OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x)) :=
      ⟨(stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x)).reindex
        (finCongr finrank_euclideanSpace_fin)⟩
    rw [ricci_eq x v e]; exact h x e v

theorem isRiemannianVolume_imp [MeasurableSpace M] [BorelSpace M] (μ : Measure M)
    (h : IndependentSpec.IsRiemannianVolume (n := n) μ) :
    IntermediateCurvature.IsRiemannianVolume n M μ := by
  intro x A hA hAs
  have hs := h x (extChartAt 𝓘(ℝ, 𝔼 n) x '' A)
    (IntermediateCurvature.measurableSet_extChartAt_image x hA hAs)
    (by rintro _ ⟨y, hy, rfl⟩; exact (extChartAt 𝓘(ℝ, 𝔼 n) x).map_source (hAs hy))
  rw [(extChartAt 𝓘(ℝ, 𝔼 n) x).symm_image_image_of_subset_source hAs] at hs
  exact hs

/-- In dimension `0` the volume of a point is `ω₀ = omega 0` (both are the Lebesgue measure of the
one-point space `ℝ⁰`, the volume density being the square root of an empty determinant). -/
theorem measure_singleton_eq_omega [MeasurableSpace M] (μ : Measure M)
    (hμ : IndependentSpec.IsRiemannianVolume (n := n) μ) (hn : n = 0) (p : M) :
    μ {p} = omega n := by
  subst hn
  have hE : Subsingleton (𝔼 0) := ⟨fun a b => by ext i; exact i.elim0⟩
  have hz : extChartAt 𝓘(ℝ, 𝔼 0) p p ∈ (extChartAt 𝓘(ℝ, 𝔼 0) p).target :=
    (extChartAt 𝓘(ℝ, 𝔼 0) p).map_source (mem_extChartAt_source p)
  have h := hμ p {extChartAt 𝓘(ℝ, 𝔼 0) p p} (measurableSet_singleton _)
    (Set.singleton_subset_iff.2 hz)
  rw [Set.image_singleton, extChartAt_to_inv, lintegral_singleton] at h
  have hd : IndependentSpec.chartVolumeDensity (n := 0) p (extChartAt 𝓘(ℝ, 𝔼 0) p p) = 1 := by
    simp [IndependentSpec.chartVolumeDensity]
  rw [hd, ENNReal.ofReal_one, one_mul] at h
  rw [h, omega]
  congr 1
  ext w
  constructor
  · intro _
    rw [Subsingleton.elim w 0]
    exact Metric.mem_ball_self one_pos
  · intro _
    exact Set.mem_singleton_iff.2 (Subsingleton.elim _ _)

end Curvature

/-- A connected manifold modelled on `ℝ⁰` is a point. -/
theorem subsingleton_of_eq_zero {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ConnectedSpace M] (hn : n = 0) :
    Subsingleton M := by
  subst hn
  have hE : Subsingleton (EuclideanSpace ℝ (Fin 0)) := ⟨fun a b => by ext i; exact i.elim0⟩
  have hopen : ∀ x : M, IsOpen ({x} : Set M) := by
    intro x
    have h : ({x} : Set M) = (chartAt (EuclideanSpace ℝ (Fin 0)) x).source := by
      ext y
      constructor
      · intro hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact mem_chart_source _ _
      · intro hy
        exact Set.mem_singleton_iff.2
          ((chartAt (EuclideanSpace ℝ (Fin 0)) x).injOn hy (mem_chart_source _ _)
            (Subsingleton.elim _ _))
    rw [h]
    exact (chartAt (EuclideanSpace ℝ (Fin 0)) x).open_source
  haveI : DiscreteTopology M := discreteTopology_iff_isOpen_singleton.2 hopen
  exact subsingleton_of_preconnected_totallyDisconnected

/-- The model functions agree: `sn` of the specification is `IntermediateCurvature.sn`. -/
theorem sn_eq : IndependentLectures.sn = IntermediateCurvature.sn := by
  funext k t
  first
    | rfl
    | simp [IndependentLectures.sn, IntermediateCurvature.sn]

/-- The specification's model volume is `IntermediateCurvature.volModel`
(`omega n` is the Lebesgue measure of the unit ball, `sphereArea n = n * omega n`). -/
theorem V_eq (n : ℕ) (k r : ℝ) : V n k r = IntermediateCurvature.volModel n k r := by
  unfold V IntermediateCurvature.volModel IntermediateCurvature.sphereArea omega
  first
    | (rw [sn_eq]; done)
    | (rw [sn_eq]; rfl)

/-- Positivity of the model volume on the window `(0, T_k)`. -/
theorem volModel_pos_window {n : ℕ} (hn : 0 < n) {k t : ℝ} (ht : 0 < t)
    (hk : k ≤ 0 ∨ t < Real.pi / Real.sqrt k) : 0 < IntermediateCurvature.volModel n k t := by
  have h := RicciGeometry.volModel_sub_pos_anyK (κ := k) hn (a := 0) (b := t) le_rfl ht hk
  have h0 : IntermediateCurvature.volModel n k 0 = 0 := by
    simp [IntermediateCurvature.volModel]
  rwa [h0, sub_zero] at h

/-- A metric line of the specification is a line of `MetricOf M` in the library's sense. -/
theorem isLine_metricOf {M : Type*} [MetricSpace M] [ConnectedSpace M] {γ : ℝ → M}
    (hγ : IndependentLectures.IsLine γ) :
    RicciGeometry.IsLine (X := IntermediateCurvature.MetricOf M)
      (fun t => IntermediateCurvature.toMetricOf (γ t)) := by
  intro s t
  have h1 : dist (IntermediateCurvature.toMetricOf (γ s))
      (IntermediateCurvature.toMetricOf (γ t)) = dist (γ s) (γ t) :=
    (IntermediateCurvature.dist_toMetricOf _ _).trans (dist_edist _ _).symm
  rw [h1, dist_comm, hγ s t, abs_sub_comm]

end Bridge

section Riemannian

variable {n : ℕ} {M : Type u} [MetricSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E n) ∞ (E n) (fun x : M ↦ TangentSpace 𝓘(ℝ, E n) x)]
  [IsRiemannianManifold 𝓘(ℝ, E n) M] [CompleteSpace M] [ConnectedSpace M]

/-- **Corollary 8.3 (Bonnet–Myers), p. 45.**  "Let `(Mⁿ, g)` be complete.  If `Ric ≥ (n-1)k` for
some `k > 0`, then `diam(M) ≤ π/√k`."

Encoding: `n ≥ 2` (the author's convention).  Diameter is `Metric.ediam univ` compared with
`ENNReal.ofReal (π/√k)`: the real `Metric.diam` is `0` for unbounded sets, which would make the
bound vacuous, whereas `Metric.ediam` says the (a priori possibly infinite) diameter is `≤ π/√k`. -/
theorem bonnet_myers (hn : 2 ≤ n) (k : ℝ) (hk : 0 < k)
    (hRic : RicciLowerBound (n := n) M (((n : ℝ) - 1) * k)) :
    Metric.ediam (univ : Set M) ≤ ENNReal.ofReal (π / Real.sqrt k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hRic' : IntermediateCurvature.RicciGE (m + 1) M ((m : ℝ) * k) := by
    have h := (Bridge.ricciLowerBound_iff (n := m + 1) (M := M) _).1 hRic
    have e : (((m + 1 : ℕ) : ℝ) - 1) * k = (m : ℝ) * k := by push_cast; ring
    rwa [e] at h
  exact RicciGeometry.bonnetMyers (by omega) hk hRic'

/-- **Theorem 8.5 (Bishop–Gromov), (iii), ratio monotonicity, p. 46.**  "Let `(Mⁿ, g)` be complete,
assume `Ric ≥ (n-1)k` for `k ∈ ℝ`, fix `p ∈ M`.  The function `r ↦ Vol(B_r(p)) / v(n,k,r)` is
non-increasing on `(0, T_k)`", `T_k = π/√k` for `k > 0` and `T_k = ∞` for `k ≤ 0`.

Encoding: `AntitoneOn` of the real ratio `(μ (ball p r)).toReal / V n k r` on
`{r | 0 < r ∧ (0 < k → r < π/√k)}` (open interval `(0,T_k)` as in the notes, p. 46, not the closed
`r ≤ π/√k`; `V` is positive there).  `toReal` is harmless since balls have finite volume
(complete Riemannian manifolds are proper).  `n ≥ 1` is assumed so that `v(n,k,r) > 0` (for
`n = 0` the ratio is `0/0`); the notes do not state the range of `n`.  The limit `= 1` at `0`
and the "in particular" are not included. -/
theorem bishop_gromov_ratio (hn : 1 ≤ n) [MeasurableSpace M] [BorelSpace M] (μ : Measure M)
    (hμ : IsRiemannianVolume (n := n) μ) (k : ℝ)
    (hRic : RicciLowerBound (n := n) M (((n : ℝ) - 1) * k)) (p : M) :
    AntitoneOn (fun r : ℝ => (μ (Metric.ball p r)).toReal / V n k r)
      {r : ℝ | 0 < r ∧ (0 < k → r < π / Real.sqrt k)} := by
  have hRic' : IntermediateCurvature.RicciGE n M (((n : ℝ) - 1) * k) :=
    (Bridge.ricciLowerBound_iff (n := n) (M := M) _).1 hRic
  have hμ' := Bridge.isRiemannianVolume_imp μ hμ
  have hA := RicciGeometry.antitoneOn_measure_eball_div_volModel_of_ricciGE hn hRic' hμ' p
  have hmem : ∀ t : ℝ, (0 < t ∧ (0 < k → t < π / Real.sqrt k)) →
      (k ≤ 0 ∨ t < Real.pi / Real.sqrt k) := by
    intro t ht
    by_cases hk : 0 < k
    · exact Or.inr (ht.2 hk)
    · exact Or.inl (not_lt.1 hk)
  have hvpos : ∀ t : ℝ, (0 < t ∧ (0 < k → t < π / Real.sqrt k)) →
      0 < IntermediateCurvature.volModel n k t := fun t ht =>
    Bridge.volModel_pos_window hn ht.1 (hmem t ht)
  have hfin : ∀ t : ℝ, (0 < t ∧ (0 < k → t < π / Real.sqrt k)) →
      μ (Metric.eball p (ENNReal.ofReal t)) ≠ ⊤ := fun t ht =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (RicciGeometry.measure_eball_le_volModel_of_ricciGE hn hRic' hμ' p ht.1 (hmem t ht))
  have key : ∀ t : ℝ, (0 < t ∧ (0 < k → t < π / Real.sqrt k)) →
      (μ (Metric.ball p t)).toReal / V n k t =
        (μ (Metric.eball p (ENNReal.ofReal t)) /
          ENNReal.ofReal (IntermediateCurvature.volModel n k t)).toReal := by
    intro t ht
    rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (hvpos t ht).le, Metric.eball_ofReal,
      Bridge.V_eq]
  have hne : ∀ t : ℝ, (0 < t ∧ (0 < k → t < π / Real.sqrt k)) →
      μ (Metric.eball p (ENNReal.ofReal t)) /
        ENNReal.ofReal (IntermediateCurvature.volModel n k t) ≠ ⊤ := fun t ht =>
    (ENNReal.div_lt_top (hfin t ht) (ENNReal.ofReal_pos.2 (hvpos t ht)).ne').ne
  intro r hr s hs hrs
  have h : μ (Metric.eball p (ENNReal.ofReal s)) /
        ENNReal.ofReal (IntermediateCurvature.volModel n k s) ≤
      μ (Metric.eball p (ENNReal.ofReal r)) /
        ENNReal.ofReal (IntermediateCurvature.volModel n k r) :=
    hA ⟨hr.1, hmem r hr⟩ ⟨hs.1, hmem s hs⟩ hrs
  show (μ (Metric.ball p s)).toReal / V n k s ≤ (μ (Metric.ball p r)).toReal / V n k r
  rw [key r hr, key s hs]
  exact ENNReal.toReal_mono (hne r hr) h

/-- **Theorem 10.1 (1), p. 54.**  "Let `(Mⁿ, g)` be complete with `Ric ≥ 0`.  For every `r > 0` and
`p ∈ M`, `|B_r(p)| ≤ ω_n rⁿ`."  Open balls; the inequality is in `ℝ≥0∞`. -/
theorem volume_ball_le_euclidean [MeasurableSpace M] [BorelSpace M] (μ : Measure M)
    (hμ : IsRiemannianVolume (n := n) μ) (hRic : RicciLowerBound (n := n) M 0)
    (p : M) (r : ℝ) (hr : 0 < r) :
    μ (Metric.ball p r) ≤ omega n * ENNReal.ofReal (r ^ n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · haveI : Subsingleton M := Bridge.subsingleton_of_eq_zero (M := M) rfl
    have h1 : Metric.ball p r ⊆ {p} := fun y _ => Set.mem_singleton_iff.2 (Subsingleton.elim y p)
    calc μ (Metric.ball p r) ≤ μ {p} := measure_mono h1
      _ = omega 0 := Bridge.measure_singleton_eq_omega μ hμ rfl p
      _ = omega 0 * ENNReal.ofReal (r ^ 0) := by simp
  · have hRic' : IntermediateCurvature.RicciGE n M 0 :=
      (Bridge.ricciLowerBound_iff (n := n) (M := M) 0).1 hRic
    have h := RicciGeometry.measure_eball_le_unitBallVolume_mul_pow_of_ricciGE_zero hpos hRic'
      (Bridge.isRiemannianVolume_imp μ hμ) p hr
    rw [Metric.eball_ofReal] at h
    have hω : omega n = ENNReal.ofReal (RicciGeometry.unitBallVolume n) := by
      have h2 := RicciGeometry.volume_ball_eq_unitBallVolume (n := n) hpos (0 : E n)
        (r := 1) zero_le_one
      simpa [omega] using h2
    rw [hω, ← ENNReal.ofReal_mul (RicciGeometry.unitBallVolume_pos (Nat.cast_nonneg n)).le]
    exact h

/-- **Theorem 10.1 (2) (Calabi–Yau), p. 54.**  "If `M` is noncompact, then for a fixed `p ∈ M`
there exists a constant `C(M,p)` such that `|B_r(p)| ≥ C r` for every `r ≥ 1`."

Encoding: noncompactness is `¬ CompactSpace M`.  The notes' constant is taken `C > 0` (with
`C = 0` the statement would be trivial); the bound is `ENNReal.ofReal (C * r) ≤ μ (ball p r)`. -/
theorem linear_volume_growth (hnc : ¬ CompactSpace M) [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) (hμ : IsRiemannianVolume (n := n) μ) (hRic : RicciLowerBound (n := n) M 0)
    (p : M) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → ENNReal.ofReal (C * r) ≤ μ (Metric.ball p r) := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · haveI : Subsingleton M := Bridge.subsingleton_of_eq_zero (M := M) rfl
    exact absurd (inferInstance : CompactSpace M) hnc
  · have hRic' : IntermediateCurvature.RicciGE n M 0 :=
      (Bridge.ricciLowerBound_iff (n := n) (M := M) 0).1 hRic
    obtain ⟨C, hC, h⟩ := RicciGeometry.exists_pos_mul_le_measure_eball_of_ricciGE_zero hpos hRic'
      hnc (Bridge.isRiemannianVolume_imp μ hμ) p
    refine ⟨C, hC, fun r hr => ?_⟩
    have h' := h r hr
    rwa [Metric.eball_ofReal] at h'

/-- **Theorem 12.5 (Cheeger–Gromoll splitting), p. 64, metric form.**  "Let `(M, g)` be complete,
with `Ric ≥ 0`.  If `M` has a line, then `(M, g)` is isometric to `(ℝ × N, dt² + g_N)`."

Encoding: metric form only.  A line is `γ : ℝ → M` with `IsLine γ` (Definition 12.3, p. 64).
The conclusion: there is a metric space `N` (same universe `u` as `M`) and an isometric
equivalence `M ≃ᵢ WithLp 2 (ℝ × N)`, where `WithLp 2 (ℝ × N)` carries the `ℓ²` product metric
`d² = dt² + d_N²`.  No further property of `N` (completeness, Riemannian structure) is claimed. -/
theorem cheeger_gromoll_splitting (hRic : RicciLowerBound (n := n) M 0)
    (hline : ∃ γ : ℝ → M, IsLine γ) :
    ∃ (N : Type u) (_ : MetricSpace N), Nonempty (M ≃ᵢ WithLp 2 (ℝ × N)) := by
  obtain ⟨γ, hγ⟩ := hline
  have hRic' : IntermediateCurvature.RicciGE n M 0 :=
    (Bridge.ricciLowerBound_iff (n := n) (M := M) 0).1 hRic
  have hL : RicciGeometry.IsGeodesicLine (n := n) γ :=
    RicciGeometry.isGeodesicLine_iff.2 (Bridge.isLine_metricOf hγ)
  obtain ⟨u, -, -, e, -, -⟩ := RicciGeometry.cheeger_gromoll_isometryEquiv hRic' hL
  first
    | exact ⟨u ⁻¹' {0}, inferInstance, ⟨e⟩⟩
    | exact ⟨u ⁻¹' {0}, inferInstance,
        ⟨{ e.toEquiv with isometry_toFun := fun x y => by convert e.isometry x y }⟩⟩

end Riemannian

end IndependentLectures
