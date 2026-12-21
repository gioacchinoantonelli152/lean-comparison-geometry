import IndependentChallenge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Isometry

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
  sorry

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
  sorry

/-- **Theorem 10.1 (1), p. 54.**  "Let `(Mⁿ, g)` be complete with `Ric ≥ 0`.  For every `r > 0` and
`p ∈ M`, `|B_r(p)| ≤ ω_n rⁿ`."  Open balls; the inequality is in `ℝ≥0∞`. -/
theorem volume_ball_le_euclidean [MeasurableSpace M] [BorelSpace M] (μ : Measure M)
    (hμ : IsRiemannianVolume (n := n) μ) (hRic : RicciLowerBound (n := n) M 0)
    (p : M) (r : ℝ) (hr : 0 < r) :
    μ (Metric.ball p r) ≤ omega n * ENNReal.ofReal (r ^ n) := by
  sorry

/-- **Theorem 10.1 (2) (Calabi–Yau), p. 54.**  "If `M` is noncompact, then for a fixed `p ∈ M`
there exists a constant `C(M,p)` such that `|B_r(p)| ≥ C r` for every `r ≥ 1`."

Encoding: noncompactness is `¬ CompactSpace M`.  The notes' constant is taken `C > 0` (with
`C = 0` the statement would be trivial); the bound is `ENNReal.ofReal (C * r) ≤ μ (ball p r)`. -/
theorem linear_volume_growth (hnc : ¬ CompactSpace M) [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) (hμ : IsRiemannianVolume (n := n) μ) (hRic : RicciLowerBound (n := n) M 0)
    (p : M) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → ENNReal.ofReal (C * r) ≤ μ (Metric.ball p r) := by
  sorry

/-- **Theorem 12.5 (Cheeger–Gromoll splitting), p. 64, metric form.**  "Let `(M, g)` be complete,
with `Ric ≥ 0`.  If `M` has a line, then `(M, g)` is isometric to `(ℝ × N, dt² + g_N)`."

Encoding: metric form only.  A line is `γ : ℝ → M` with `IsLine γ` (Definition 12.3, p. 64).
The conclusion: there is a metric space `N` (same universe `u` as `M`) and an isometric
equivalence `M ≃ᵢ WithLp 2 (ℝ × N)`, where `WithLp 2 (ℝ × N)` carries the `ℓ²` product metric
`d² = dt² + d_N²`.  No further property of `N` (completeness, Riemannian structure) is claimed. -/
theorem cheeger_gromoll_splitting (hRic : RicciLowerBound (n := n) M 0)
    (hline : ∃ γ : ℝ → M, IsLine γ) :
    ∃ (N : Type u) (_ : MetricSpace N), Nonempty (M ≃ᵢ WithLp 2 (ℝ × N)) := by
  sorry

end Riemannian

end IndependentLectures
