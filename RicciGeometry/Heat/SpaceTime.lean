module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The space-time layer

Space-time convention: a space-time function is a curried `u : ℝ → M → ℝ`, jointly `C^∞` on `(0, ∞) × M`
in the product model, i.e. `ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry u) (Ioi 0 ×ˢ univ)`.
This file derives:

* `contMDiff_spaceSlice`, `contDiffOn_timeSlice`: the space slices `u t` and the time slices
  `s ↦ u s x` are smooth;
* `contMDiffOn_spaceTime_iff_chart`: this is equivalent to the chart form
  `∀ x₀, ContDiffOn ℝ ∞ (fun q ↦ u q.1 ((extChartAt x₀).symm q.2)) (Ioi 0 ×ˢ (extChartAt x₀).target)`;
* `contMDiffOn_timeDeriv`: `(t, x) ↦ deriv (fun s ↦ u s x) t` is again of the same form;
* `nonneg_of_hasDerivAt_of_eventually_le_left`, `nonneg_of_hasDerivAt_of_isMaxOn_Ioc`: one-sided time maximum
  (a function with `g s ≤ g t` for `s < t` near `t` has `g' (t) ≥ 0`).
-/

@[expose] public section

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

section Slices

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (𝔼 n) M]

/-- Space slices of a space-time smooth function are smooth. -/
theorem contMDiff_spaceSlice {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry u) (Ioi 0 ×ˢ univ))
    {t : ℝ} (ht : 0 < t) : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (u t) := by
  intro x
  have h := (hu (t, x) ⟨ht, trivial⟩).contMDiffAt
    (prod_mem_nhds (Ioi_mem_nhds ht) univ_mem)
  exact h.comp x (contMDiffAt_const.prodMk contMDiffAt_id)

/-- Time slices of a space-time smooth function are smooth on `(0, ∞)`. -/
theorem contDiffOn_timeSlice {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry u) (Ioi 0 ×ˢ univ))
    (x : M) : ContDiffOn ℝ ∞ (fun s ↦ u s x) (Ioi 0) := by
  have h : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (fun s ↦ uncurry u (s, x)) (Ioi 0) :=
    hu.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun s hs ↦ ⟨hs, trivial⟩)
  exact contMDiffOn_iff_contDiffOn.mp h

variable [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]

/-- Smoothness in the product model, read in the chart `extChartAt x₀` of the second factor. -/
theorem contDiffWithinAt_chart_of_contMDiffWithinAt {f : ℝ × M → ℝ} {s : Set (ℝ × M)}
    (x₀ : M) {t : ℝ} {x : M} (hx : x ∈ (chartAt (𝔼 n) x₀).source)
    (h : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ f s (t, x)) :
    ContDiffWithinAt ℝ ∞ (fun q : ℝ × 𝔼 n ↦ f (q.1, (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm q.2))
      {q : ℝ × 𝔼 n | (q.1, (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm q.2) ∈ s}
      (t, extChartAt 𝓘(ℝ, 𝔼 n) x₀ x) := by
  have hx' : ((t, x) : ℝ × M) ∈ (chartAt (ModelProd ℝ (𝔼 n)) ((t, x₀) : ℝ × M)).source := by
    simpa [chartAt] using hx
  have h' := ((contMDiffWithinAt_iff_of_mem_source (x := ((t, x₀) : ℝ × M)) (y := f (t, x))
    hx' (mem_chart_source ℝ (f (t, x)))).1 h).2
  have hs' : ⇑(extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) ((t, x₀) : ℝ × M)).symm =
      Prod.map id (⇑(extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) := by
    rw [extChartAt_prod]
    funext q
    simp
    rfl
  have hp' : (extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) ((t, x₀) : ℝ × M)) (t, x) =
      (t, extChartAt 𝓘(ℝ, 𝔼 n) x₀ x) := by
    rw [extChartAt_prod]
    simp
  rw [hs', hp'] at h'
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, ModelWithCorners.range_eq_univ,
    inter_univ, Function.id_comp] at h'
  exact h'

/-- Chart form (D) implies product-model smoothness (A). -/
theorem contMDiffOn_spaceTime_of_chart {u : ℝ → M → ℝ}
    (h : ∀ x₀ : M, ContDiffOn ℝ ∞
      (fun q : ℝ × 𝔼 n ↦ u q.1 ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm q.2))
      (Ioi 0 ×ˢ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry u) (Ioi 0 ×ˢ univ) := by
  intro p hp
  obtain ⟨t, x⟩ := p
  have hG : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞
      (fun q : ℝ × 𝔼 n ↦ u q.1 ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm q.2))
      (Ioi 0 ×ˢ (extChartAt 𝓘(ℝ, 𝔼 n) x).target) := by
    have := (h x).contMDiffOn
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at this
  have hid : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (id : ℝ → ℝ) (Ioi (0 : ℝ)) := contMDiff_id.contMDiffOn
  have hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) ∞
      (Prod.map id (extChartAt 𝓘(ℝ, 𝔼 n) x)) (Ioi (0 : ℝ) ×ˢ (chartAt (𝔼 n) x).source) :=
    hid.prodMap contMDiffOn_extChartAt
  have hcomp := hG.comp hΦ (fun q hq ↦ ⟨hq.1, (extChartAt 𝓘(ℝ, 𝔼 n) x).map_source
    (by rw [extChartAt_source]; exact hq.2)⟩)
  have hc : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry u)
      (Ioi (0 : ℝ) ×ˢ (chartAt (𝔼 n) x).source) := by
    refine hcomp.congr fun q hq ↦ ?_
    obtain ⟨a, b⟩ := q
    simp only [comp_apply, Prod.map_apply, id_eq, uncurry]
    rw [(extChartAt 𝓘(ℝ, 𝔼 n) x).left_inv (by rw [extChartAt_source]; exact hq.2)]
  refine (hc (t, x) ⟨hp.1, mem_chart_source _ _⟩).mono_of_mem_nhdsWithin ?_
  refine mem_nhdsWithin.2 ⟨univ ×ˢ (chartAt (𝔼 n) x).source,
    isOpen_univ.prod (chartAt (𝔼 n) x).open_source, ⟨trivial, mem_chart_source _ _⟩, ?_⟩
  rintro q ⟨⟨_, hq2⟩, hq1, _⟩
  exact ⟨hq1, hq2⟩

/-- (A) is equivalent to the chart form (D). -/
theorem contMDiffOn_spaceTime_iff_chart {u : ℝ → M → ℝ} :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry u) (Ioi 0 ×ˢ univ) ↔
      ∀ x₀ : M, ContDiffOn ℝ ∞
        (fun q : ℝ × 𝔼 n ↦ u q.1 ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm q.2))
        (Ioi 0 ×ˢ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) := by
  refine ⟨fun hu x₀ q hq ↦ ?_, contMDiffOn_spaceTime_of_chart⟩
  obtain ⟨q1, q2⟩ := q
  obtain ⟨hq1, hq2⟩ := hq
  have hx : (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm q2 ∈ (chartAt (𝔼 n) x₀).source := by
    rw [← extChartAt_source 𝓘(ℝ, 𝔼 n)]
    exact (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target hq2
  have h := contDiffWithinAt_chart_of_contMDiffWithinAt x₀ hx
    (hu (q1, (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm q2) ⟨hq1, trivial⟩)
  rw [(extChartAt 𝓘(ℝ, 𝔼 n) x₀).right_inv hq2] at h
  refine h.mono ?_
  rintro ⟨a, b⟩ ⟨ha, _⟩
  exact ⟨ha, trivial⟩

/-- The time derivative of a space-time smooth function is again space-time smooth. -/
theorem contMDiffOn_timeDeriv {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry u) (Ioi 0 ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞
      (uncurry fun t x ↦ deriv (fun s ↦ u s x) t) (Ioi 0 ×ˢ univ) := by
  refine contMDiffOn_spaceTime_of_chart fun x₀ ↦ ?_
  have hD := contMDiffOn_spaceTime_iff_chart.1 hu x₀
  set U : ℝ × (𝔼 n) → ℝ := fun q ↦ u q.1 ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm q.2) with hU
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :=
    isOpen_Ioi.prod (isOpen_extChartAt_target x₀)
  have h1 : ContDiffOn ℝ ∞ (fun q ↦ fderiv ℝ U q (1, 0))
      (Ioi (0 : ℝ) ×ˢ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :=
    (hD.fderiv_of_isOpen hopen (by simp)).clm_apply contDiffOn_const
  refine h1.congr fun q hq ↦ ?_
  have hd : DifferentiableAt ℝ U q := (hD.contDiffAt (hopen.mem_nhds hq)).differentiableAt (by simp)
  have h2 : HasDerivAt (fun s : ℝ ↦ ((s, q.2) : ℝ × 𝔼 n)) ((1, 0) : ℝ × 𝔼 n) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  have h3 := hd.hasFDerivAt.comp_hasDerivAt q.1 h2
  exact h3.deriv

end Slices

section TimeMax

/-- One-sided time maximum: if `g` is differentiable at `t` and `g s ≤ g t` for all `s < t` near `t`,
then `0 ≤ g' t`. -/
theorem nonneg_of_hasDerivAt_of_eventually_le_left {g : ℝ → ℝ} {g' t : ℝ}
    (hg : HasDerivAt g g' t) (hmax : ∀ᶠ s in 𝓝[<] t, g s ≤ g t) : 0 ≤ g' := by
  have hs : Tendsto (slope g t) (𝓝[<] t) (𝓝 g') :=
    (hasDerivAt_iff_tendsto_slope.1 hg).mono_left (nhdsLT_le_nhdsNE t)
  refine ge_of_tendsto hs ?_
  filter_upwards [hmax, self_mem_nhdsWithin] with s hs1 hs2
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (by linarith) (by linarith [show s < t from hs2])

/-- One-sided time maximum on an interval `(a, t]`: if `g s ≤ g t` for all `s ∈ (a, t]` with
`a < t`, and `g` is differentiable at `t`, then `0 ≤ g' t`. -/
theorem nonneg_of_hasDerivAt_of_isMaxOn_Ioc {g : ℝ → ℝ} {g' a t : ℝ} (hat : a < t)
    (hg : HasDerivAt g g' t) (hmax : ∀ s ∈ Ioc a t, g s ≤ g t) : 0 ≤ g' := by
  refine nonneg_of_hasDerivAt_of_eventually_le_left hg ?_
  filter_upwards [Ioo_mem_nhdsLT hat] with s hs using hmax s ⟨hs.1, hs.2.le⟩

end TimeMax

end RicciGeometry
