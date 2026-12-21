module

public import RicciGeometry.GromovHausdorff.Ray
public import Mathlib.Topology.UniformSpace.Dini

/-!
# Busemann functions, metric part (lecture notes, Lemma 12.6, Definition 12.7, Remark 12.8)

For a ray `γ` (`[0, ∞) = ℝ≥0`) the functions `b_t(x) = d(x, γ(t)) - t` are 1-Lipschitz, bounded by
`d(x, γ(0))` and nonincreasing in `t` (Lemma 12.6); the Busemann function
`b_γ(x) = lim_{t → ∞} b_t(x)` (Definition 12.7) is 1-Lipschitz, equals `-s` at `γ(s)`, and
`b_t → b_γ` locally uniformly (Remark 12.8). Everything is stated for a ray in a pseudometric
space in the metric reading `IsRay`; on a connected manifold one applies it to
`MetricOf M` (on a disconnected one `d = ∞` off the component of `γ`, and the printed (A) fails).
The last section is the metric half of Claim 1 of the Cheeger–Gromoll proof (p. 66).

* `busemannApprox`, `busemann` — the definitions (through `edist`, so they are defined on any
  pseudo-extended-metric space and agree with `busemann` of `MetricOf M`).
* `abs_busemannApprox_le`, `lipschitzWith_busemannApprox`, `antitone_busemannApprox`.
* `tendsto_busemann`, `lipschitzWith_busemann`, `busemann_ray`,
  `tendstoLocallyUniformly_busemann`.
* `busemann_add_busemann_neg_nonneg`, `busemann_add_busemann_neg_line` — Claim 1, metric half.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped NNReal

universe u

namespace RicciGeometry

/-- `b_t(x) = d(x, γ(t)) - t` (Lemma 12.6). -/
def busemannApprox {X : Type u} [PseudoEMetricSpace X] (γ : ℝ≥0 → X) (t : ℝ≥0) (x : X) : ℝ :=
  (edist x (γ t)).toReal - t

/-- The Busemann function `b_γ(x) = lim_{t → ∞} b_t(x)` (Definition 12.7). -/
def busemann {X : Type u} [PseudoEMetricSpace X] (γ : ℝ≥0 → X) (x : X) : ℝ :=
  limUnder atTop fun t : ℝ≥0 ↦ busemannApprox γ t x

section Metric

variable {X : Type u} [PseudoMetricSpace X] {γ : ℝ≥0 → X}

theorem busemannApprox_eq (γ : ℝ≥0 → X) (t : ℝ≥0) (x : X) :
    busemannApprox γ t x = dist x (γ t) - t := by
  simp [busemannApprox, dist_edist]

/-- **Lemma 12.6 (A)**: `|b_t(x)| ≤ d(x, γ(0))`. -/
theorem abs_busemannApprox_le (hγ : IsRay γ) (t : ℝ≥0) (x : X) :
    |busemannApprox γ t x| ≤ dist x (γ 0) := by
  rw [busemannApprox_eq, abs_le]
  have h1 := dist_triangle x (γ 0) (γ t)
  have h2 := dist_triangle_left (γ 0) (γ t) x
  have h3 := hγ.dist_zero t
  rw [dist_comm] at h3
  constructor <;> linarith

/-- **Lemma 12.6 (B)**: `b_t` is 1-Lipschitz. -/
theorem lipschitzWith_busemannApprox (γ : ℝ≥0 → X) (t : ℝ≥0) :
    LipschitzWith 1 (busemannApprox γ t) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [busemannApprox_eq, NNReal.coe_one, one_mul, Real.dist_eq]
  rw [abs_le]
  have h1 := dist_triangle x y (γ t)
  have h2 := dist_triangle y x (γ t)
  rw [dist_comm y x] at h2
  constructor <;> linarith

/-- **Lemma 12.6 (C)**: `t ↦ b_t(x)` is nonincreasing. -/
theorem antitone_busemannApprox (hγ : IsRay γ) (x : X) :
    Antitone fun t ↦ busemannApprox γ t x := by
  intro s t hst
  simp only [busemannApprox_eq]
  have h1 := dist_triangle x (γ s) (γ t)
  have h2 := hγ s t
  have h3 : |(s : ℝ) - t| = t - s := by
    rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))
  rw [h3] at h2
  linarith

/-- **Definition 12.7**: `b_t(x) → b_γ(x)` (finite by (A) and (C)). -/
theorem tendsto_busemann (hγ : IsRay γ) (x : X) :
    Tendsto (fun t ↦ busemannApprox γ t x) atTop (𝓝 (busemann γ x)) := by
  have hbdd : BddBelow (Set.range fun t ↦ busemannApprox γ t x) :=
    ⟨-dist x (γ 0), by
      rintro _ ⟨t, rfl⟩
      exact neg_le_of_abs_le (abs_busemannApprox_le hγ t x)⟩
  have := tendsto_atTop_ciInf (antitone_busemannApprox hγ x) hbdd
  rwa [this.limUnder_eq.symm] at this

/-- **Remark 12.8**: `b_γ` is 1-Lipschitz. -/
theorem lipschitzWith_busemann (hγ : IsRay γ) : LipschitzWith 1 (busemann γ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul]
  refine le_of_tendsto' ((tendsto_busemann hγ x).dist (tendsto_busemann hγ y)) fun t ↦ ?_
  simpa using (lipschitzWith_busemannApprox γ t).dist_le_mul x y

/-- **Remark 12.8**: `b_γ(γ(s)) = -s`. -/
theorem busemann_ray (hγ : IsRay γ) (s : ℝ≥0) : busemann γ (γ s) = -s := by
  refine tendsto_nhds_unique (tendsto_busemann hγ (γ s)) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [busemannApprox_eq, hγ s t, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 ht))]
  ring

/-- **Remark 12.8**: `b_t → b_γ` locally uniformly (Dini; the `b_t` are antitone in `t`). -/
theorem tendstoLocallyUniformly_busemann (hγ : IsRay γ) :
    TendstoLocallyUniformly (fun t ↦ busemannApprox γ t) (busemann γ) atTop :=
  Antitone.tendstoLocallyUniformly_of_forall_tendsto
    (fun t ↦ (lipschitzWith_busemannApprox γ t).continuous)
    (fun _ _ h x ↦ antitone_busemannApprox hγ x h)
    (lipschitzWith_busemann hγ).continuous (tendsto_busemann hγ)

/-- **Remark 12.8**, compact form: `b_t → b_γ` uniformly on every compact set. -/
theorem tendstoUniformlyOn_busemann (hγ : IsRay γ) {K : Set X} (hK : IsCompact K) :
    TendstoUniformlyOn (fun t ↦ busemannApprox γ t) (busemann γ) atTop K :=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
    ((tendstoLocallyUniformly_busemann hγ).tendstoLocallyUniformlyOn)

end Metric

/-! ### Claim 1 of the Cheeger–Gromoll proof, metric half (p. 66)

For a line `γ`, with the rays `γ₊(t) = γ(t)` and `γ₋(t) = γ(-t)`: `b₊ + b₋ ≥ 0` (triangle
inequality) and `b₊ + b₋ = 0` on the line. -/

section Line

variable {X : Type u} [PseudoMetricSpace X] {γ : ℝ → X}

/-- The reversed half of a line is a ray. -/
theorem IsLine.isRay_neg (h : IsLine γ) : IsRay fun t : ℝ≥0 ↦ γ (-(t : ℝ)) :=
  fun s t ↦ by rw [h, neg_sub_neg, abs_sub_comm]

/-- **Claim 1** (metric half): `b₊ + b₋ ≥ 0`. -/
theorem busemann_add_busemann_neg_nonneg (h : IsLine γ) (x : X) :
    0 ≤ busemann (fun t : ℝ≥0 ↦ γ t) x + busemann (fun t : ℝ≥0 ↦ γ (-(t : ℝ))) x := by
  refine ge_of_tendsto' ((tendsto_busemann h.isRay x).add (tendsto_busemann h.isRay_neg x))
    fun t ↦ ?_
  simp only [busemannApprox_eq]
  have h1 := dist_triangle_left (γ t) (γ (-(t : ℝ))) x
  have h2 : dist (γ t) (γ (-(t : ℝ))) = 2 * t := by
    rw [h, sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity)]
  linarith

/-- **Claim 1** (metric half): `b₊ + b₋ = 0` on the line. -/
theorem busemann_add_busemann_neg_line (h : IsLine γ) (s : ℝ) :
    busemann (fun t : ℝ≥0 ↦ γ t) (γ s) + busemann (fun t : ℝ≥0 ↦ γ (-(t : ℝ))) (γ s) = 0 := by
  refine tendsto_nhds_unique ((tendsto_busemann h.isRay _).add (tendsto_busemann h.isRay_neg _))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (⟨|s|, abs_nonneg s⟩ : ℝ≥0)] with t ht
  have ht' : |s| ≤ (t : ℝ) := NNReal.coe_le_coe.2 ht
  simp only [busemannApprox_eq]
  rw [h, h, abs_sub_comm s, sub_neg_eq_add, abs_of_nonneg (by linarith [le_abs_self s]),
    abs_of_nonneg (by linarith [neg_abs_le s])]
  ring

end Line

end RicciGeometry
