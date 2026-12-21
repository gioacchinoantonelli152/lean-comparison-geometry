module

public import RicciGeometry.Soul.BusemannInf
public import RicciGeometry.Soul.AsymptoticRay
public import RicciGeometry.Metric.RayCluster

/-!
# Proposition 13.6 (4), (5): asymptotic rays of `f` and the boundary of `{f ≥ a}`

Lecture notes, Lecture 13, p. 73.
No curvature hypothesis.

* `exists_isGeodesicRay_busemannInf_sub` (4): choose `γ_j ∈ R_o` with `b_{γ_j}(x) < f(x) + 1/(j+1)`,
  the asymptotic rays `σ_j` from `x` of Lemma 13.4, Step 1, and a cluster ray `σ`
  (`exists_isRay_cluster`); `f(x) - t ≤ f(σ_j t) ≤ b_{γ_j}(x) - t` and the 1-Lipschitz property of `f`
  give `f(σ t) = f(x) - t`.
* (5): `interior {f ≥ a} = {f > a}`, `frontier {f ≥ a} = {f = a}` and
  `d(x, ∂C_a) = f(x) - a` by the ray of (4) and the 1-Lipschitz property.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

section Complete
variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

/-- `f` is 1-Lipschitz, in the form `|f x - f y| ≤ d(x, y)`. -/
theorem abs_busemannInf_sub_le (hnc : ¬ CompactSpace M) (o x y : M) :
    |busemannInf (n := n) o x - busemannInf (n := n) o y| ≤ (edist x y).toReal := by
  have hL : LipschitzWith 1 (fun z : MetricOf M ↦ busemannInf (n := n) o (ofMetricOf z)) :=
    lipschitzWith_busemannInf (n := n) hnc o
  have h := hL.dist_le_mul (toMetricOf x) (toMetricOf y)
  rw [NNReal.coe_one, one_mul, dist_toMetricOf, Real.dist_eq] at h
  exact h

/-- **Proposition 13.6 (4)** (p. 73; no curvature hypothesis). -/
theorem exists_isGeodesicRay_busemannInf_sub (hnc : ¬ CompactSpace M) (o x : M) :
    ∃ σ : ℝ≥0 → M, IsGeodesicRay (n := n) σ ∧ σ 0 = x ∧
      ∀ t : ℝ≥0, busemannInf (n := n) o (σ t) = busemannInf (n := n) o x - t := by
  have : ProperSpace (MetricOf M) := properSpace_metricOf 𝓘(ℝ, 𝔼 n) M
  obtain ⟨γ₀, hγ₀⟩ := exists_mem_raysFrom (n := n) hnc o
  have hne : ((fun γ ↦ busemann γ x) '' raysFrom (n := n) o).Nonempty := ⟨_, γ₀, hγ₀, rfl⟩
  -- the approximating rays
  have hex : ∀ j : ℕ, ∃ γ ∈ raysFrom (n := n) o,
      busemann γ x < busemannInf (n := n) o x + 1 / ((j : ℝ) + 1) := fun j ↦ by
    obtain ⟨_, ⟨γ, hγ, rfl⟩, h⟩ := exists_lt_of_csInf_lt hne
      (show sInf ((fun γ ↦ busemann γ x) '' raysFrom (n := n) o) <
        busemannInf (n := n) o x + 1 / ((j : ℝ) + 1) by
          show busemannInf (n := n) o x < _
          have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
          linarith)
    exact ⟨γ, hγ, h⟩
  choose γ hγ hγx using hex
  have hσ : ∀ j : ℕ, ∃ σ : ℝ≥0 → M, IsGeodesicRay (n := n) σ ∧ σ 0 = x ∧
      ∀ t : ℝ≥0, busemann (γ j) (σ t) = busemann (γ j) x - t := fun j ↦
    exists_isGeodesicRay_busemann_sub (hγ j).1 x
  choose σ hσray hσ0 hσb using hσ
  have hσ' : ∀ j, IsRay (X := MetricOf M) (fun t ↦ toMetricOf (σ j t)) := fun j ↦
    isGeodesicRay_iff.1 (hσray j)
  obtain ⟨η, hη0, hη, -, happrox⟩ := exists_isRay_cluster (X := MetricOf M) (toMetricOf x)
    isClosed_univ (fun j s ↦ toMetricOf (σ j s)) (fun j ↦ (j : ℝ))
    (fun T ↦ ⟨⌈T⌉₊, fun j hj ↦ (Nat.le_ceil T).trans (by exact_mod_cast hj)⟩)
    (fun j s ↦ mem_univ _)
    (fun j s ↦ by
      have := (hσ' j).dist_zero s
      rw [show σ j 0 = x from hσ0 j] at this
      exact this.le)
    (fun j s t _ _ ↦ hσ' j s t)
  refine ⟨fun t ↦ ofMetricOf (η t), isGeodesicRay_iff.2 hη, hη0, fun t ↦ ?_⟩
  show busemannInf (n := n) o (ofMetricOf (η t)) = _
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 / ε)
  obtain ⟨j, hj, hd⟩ := happrox {t} (ε / 2) hε2 J
  have hd := hd t (by simp)
  have hjJ : (J : ℝ) ≤ j := by exact_mod_cast hj
  have hsm : 1 / ((j : ℝ) + 1) < ε / 2 := by
    have h1 : 2 / ε < (j : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ (by positivity)] at h1
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
  -- f(σ_j t) is within 1/(j+1) of f x - t
  have hdt : (edist x (σ j t)).toReal = t := by
    have h := (hσ' j).dist_zero t
    rw [show σ j 0 = x from hσ0 j, dist_comm] at h
    rw [← dist_toMetricOf]; exact h
  have hlip := abs_busemannInf_sub_le (n := n) hnc o x (σ j t)
  rw [hdt, abs_le] at hlip
  have hup : busemannInf (n := n) o (σ j t) ≤ busemann (γ j) (σ j t) :=
    (isGLB_busemannInf (n := n) hnc o (σ j t)).1 ⟨_, hγ j, rfl⟩
  have hb1 := hσb j t
  have hx1 := hγx j
  -- f(η t) vs f(σ_j t)
  have hlip2 := abs_busemannInf_sub_le (n := n) hnc o (ofMetricOf (η t)) (σ j t)
  have hdd : (edist (ofMetricOf (η t)) (σ j t)).toReal < ε / 2 := by
    rw [← dist_toMetricOf]; exact hd
  rw [abs_le] at hlip2
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [hlip.1, hlip.2, hlip2.1, hlip2.2]

/-- **Proposition 13.6 (5)** (p. 73). -/
theorem interior_superlevel_busemannInf (hnc : ¬ CompactSpace M) (o : M) {a : ℝ}
    (ha : ∃ x : M, a ≤ busemannInf (n := n) o x) :
    interior {x | a ≤ busemannInf (n := n) o x} = {x | a < busemannInf (n := n) o x} := by
  have _ := ha
  have hcont : Continuous (busemannInf (n := n) o) := (lipschitzWith_busemannInf hnc o).continuous
  apply Subset.antisymm
  · intro x hx
    show a < busemannInf (n := n) o x
    have hxC : a ≤ busemannInf (n := n) o x := interior_subset hx
    by_contra hlt
    have hxa : busemannInf (n := n) o x = a := le_antisymm (not_lt.1 hlt) hxC
    obtain ⟨σ, hσ, hσ0, hσf⟩ := exists_isGeodesicRay_busemannInf_sub (n := n) hnc o x
    have hnhds : {x | a ≤ busemannInf (n := n) o x} ∈ 𝓝 x := mem_interior_iff_mem_nhds.1 hx
    have hnhds' : ({x | a ≤ busemannInf (n := n) o x} : Set (MetricOf M)) ∈ 𝓝 (toMetricOf x) :=
      hnhds
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds'
    set t : ℝ≥0 := (ε / 2).toNNReal with ht
    have htr : (t : ℝ) = ε / 2 := by rw [ht, Real.coe_toNNReal _ (by positivity)]
    have hd : dist (toMetricOf (σ t)) (toMetricOf x) = t := by
      have h : dist (toMetricOf (σ t)) (toMetricOf (σ 0)) = |(t : ℝ) - ((0 : ℝ≥0) : ℝ)| :=
        (isGeodesicRay_iff.1 hσ) t 0
      rw [show σ 0 = x from hσ0, NNReal.coe_zero, sub_zero, NNReal.abs_eq] at h
      exact h
    have hmem : toMetricOf (σ t) ∈ Metric.ball (toMetricOf x) ε := by
      rw [mem_ball, hd, htr]; linarith
    have h1 : a ≤ busemannInf (n := n) o (σ t) := hball hmem
    rw [hσf t, hxa] at h1
    have : (0 : ℝ) < t := by rw [htr]; positivity
    linarith
  · refine interior_maximal (fun x (hx : a < busemannInf (n := n) o x) ↦ hx.le) ?_
    exact isOpen_lt continuous_const hcont

theorem frontier_superlevel_busemannInf (hnc : ¬ CompactSpace M) (o : M) {a : ℝ}
    (ha : ∃ x : M, a ≤ busemannInf (n := n) o x) :
    frontier {x | a ≤ busemannInf (n := n) o x} = {x | busemannInf (n := n) o x = a} := by
  have hcl : IsClosed {x | a ≤ busemannInf (n := n) o x} :=
    isClosed_le continuous_const (lipschitzWith_busemannInf (n := n) hnc o).continuous
  rw [hcl.frontier_eq, interior_superlevel_busemannInf hnc o ha]
  ext x
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
  constructor
  · rintro ⟨h1, h2⟩; exact le_antisymm h2 h1
  · intro h; exact ⟨h.ge, h.le⟩

theorem infEDist_frontier_superlevel_busemannInf (hnc : ¬ CompactSpace M) (o : M) {a : ℝ}
    (ha : ∃ x : M, a ≤ busemannInf (n := n) o x) {x : M} (hx : a ≤ busemannInf (n := n) o x) :
    Metric.infEDist x (frontier {y | a ≤ busemannInf (n := n) o y}) =
      ENNReal.ofReal (busemannInf (n := n) o x - a) := by
  have hfr := frontier_superlevel_busemannInf hnc o ha
  apply le_antisymm
  · obtain ⟨σ, hσ, hσ0, hσf⟩ := exists_isGeodesicRay_busemannInf_sub (n := n) hnc o x
    set t : ℝ≥0 := (busemannInf (n := n) o x - a).toNNReal with ht
    have htr : (t : ℝ) = busemannInf (n := n) o x - a := by
      rw [ht, Real.coe_toNNReal _ (by linarith)]
    have hy : σ t ∈ frontier {y | a ≤ busemannInf (n := n) o y} := by
      rw [hfr]
      show busemannInf (n := n) o (σ t) = a
      rw [hσf t, htr]; ring
    refine (Metric.infEDist_le_edist_of_mem hy).trans (le_of_eq ?_)
    have h := hσ.edist_eq t 0
    rw [show σ 0 = x from hσ0, NNReal.coe_zero, sub_zero, NNReal.abs_eq] at h
    rw [edist_comm, h, htr]
  · rw [Metric.le_infEDist]
    intro y hy
    rw [hfr] at hy
    have hy' : busemannInf (n := n) o y = a := hy
    have h := abs_busemannInf_sub_le (n := n) hnc o x y
    rw [hy'] at h
    calc ENNReal.ofReal (busemannInf (n := n) o x - a)
        ≤ ENNReal.ofReal (edist x y).toReal :=
          ENNReal.ofReal_le_ofReal ((le_abs_self _).trans h)
      _ = edist x y := ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace x y)

end Complete

end RicciGeometry
