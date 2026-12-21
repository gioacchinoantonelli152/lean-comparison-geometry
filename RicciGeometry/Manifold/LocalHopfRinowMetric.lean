module

public import RicciGeometry.Manifold.LocalHopfRinowMetricAux
public import IntermediateCurvature.Metric.LengthSpaceRiemannian

/-!
# Local Hopf-Rinow, metric part

In an emetric length space
(`IntermediateCurvature.IsLengthSpace`), if `D = d(x,y) < ⊤` and `closedEBall y D` is compact, then
`x` and `y` are joined by a shortest path `σ : [0,D] → closedEBall y D`,
`d(σ s, σ t) = |s - t|`. No completeness and no connectedness are used.

* `exists_edist_eq_le_of_isLengthSpace`: intermediate points on almost minimizing curves
  (emetric form of `IsLengthSpace.exists_dist_eq_le`);
* `exists_goodMidpoint_of_isLengthSpace`: exact midpoints of "good" pairs, inside the compact ball;
* `exists_shortestPath_of_isCompact`: the local shortest path;
* `closure_eball_eq_closedEBall_of_isLengthSpace`, `closure_eball_eq_closedEBall`: closure of the
  open ball of radius `r > 0` is the closed ball (length spaces; Riemannian manifolds).
-/

@[expose] public section

open Set Filter Topology Metric Manifold Bundle IntermediateCurvature
open scoped ENNReal NNReal Manifold ContDiff

noncomputable section

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Emetric

variable {X : Type*} [PseudoEMetricSpace X]

/-- In a length space, along an almost minimizing curve there are points `z` with prescribed
distance `a ≤ d(x,y)` from `x` and `d(z,y) ≤ d(x,y) - a + ε` (finite `d(x,y)`). -/
theorem exists_edist_eq_le_of_isLengthSpace (h : IsLengthSpace X) {x y : X} (hxy : edist x y ≠ ⊤)
    {a ε : ℝ} (ha : 0 ≤ a) (hay : ENNReal.ofReal a ≤ edist x y) (hε : 0 < ε) :
    ∃ z, edist x z = ENNReal.ofReal a ∧
      edist z y ≤ edist x y - ENNReal.ofReal a + ENNReal.ofReal ε := by
  obtain ⟨γ, hc, h0, h1, hv⟩ := h.exists_lt (x := x) (y := y)
    (r := edist x y + ENNReal.ofReal ε)
    (ENNReal.lt_add_right hxy (ENNReal.ofReal_pos.2 hε).ne')
  have hfin : ∀ t ∈ Icc (0 : ℝ) 1, edist x (γ t) ≠ ⊤ := by
    intro t ht
    have := eVariationOn.edist_le γ (left_mem_Icc.2 zero_le_one) ht
    rw [h0] at this
    exact ne_top_of_le_ne_top (ne_top_of_lt hv) this
  have hf : ContinuousOn (fun t => (edist x (γ t)).toReal) (Icc 0 1) :=
    ENNReal.continuousOn_toReal.comp
      ((continuous_const.edist continuous_id).comp_continuousOn hc) hfin
  have hay' : a ≤ (edist x y).toReal := (ENNReal.ofReal_le_iff_le_toReal hxy).1 hay
  obtain ⟨t, ht, hta⟩ := intermediate_value_Icc zero_le_one hf
    (show a ∈ Icc ((edist x (γ 0)).toReal) ((edist x (γ 1)).toReal) by
      rw [h0, h1, edist_self]; exact ⟨by simp [ha], hay'⟩)
  have hxt : edist x (γ t) = ENNReal.ofReal a := by
    simp only at hta
    rw [← hta, ENNReal.ofReal_toReal (hfin t ht)]
  refine ⟨γ t, hxt, ?_⟩
  have hA : edist (γ 0) (γ t) ≤ eVariationOn γ (Icc 0 t) :=
    eVariationOn.edist_le γ (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1)
  have hB : edist (γ t) (γ 1) ≤ eVariationOn γ (Icc t 1) :=
    eVariationOn.edist_le γ (left_mem_Icc.2 ht.2) (right_mem_Icc.2 ht.2)
  have hsum : eVariationOn γ (Icc 0 t) + eVariationOn γ (Icc t 1) = eVariationOn γ (Icc 0 1) := by
    simpa using eVariationOn.Icc_add_Icc γ (s := univ) ht.1 ht.2 (mem_univ t)
  have key : ENNReal.ofReal a + edist (γ t) y ≤ edist x y + ENNReal.ofReal ε := by
    have := (add_le_add hA hB).trans_lt (hsum ▸ hv)
    rw [h0, h1, hxt] at this
    exact this.le
  rw [ENNReal.sub_add_eq_add_sub hay ENNReal.ofReal_ne_top]
  exact ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top key

/-- **Good midpoints.** Let `closedEBall y D` be compact, `D < ⊤`, and let `(a, b)` be a *good*
pair: `d(a,b) + d(b,y) ≤ D`. Then `a, b` have an exact midpoint in `closedEBall y D`. -/
theorem exists_goodMidpoint_of_isLengthSpace (h : IsLengthSpace X) {y : X} {D : ℝ≥0∞} (hD : D ≠ ⊤)
    (hK : IsCompact (closedEBall y D)) {a b : X} (hgood : edist a b + edist b y ≤ D) :
    ∃ z ∈ closedEBall y D, edist a z = edist a b / 2 ∧ edist z b = edist a b / 2 := by
  have hab : edist a b ≠ ⊤ := ne_top_of_le_ne_top hD ((le_self_add).trans hgood)
  rcases eq_or_ne (edist a b) 0 with h0 | h0
  · refine ⟨a, ?_, by simp [h0], by simp [h0]⟩
    rw [mem_closedEBall]
    calc edist a y ≤ edist a b + edist b y := edist_triangle _ _ _
      _ ≤ D := hgood
  set d := edist a b with hd
  have hdr : 0 < d.toReal := ENNReal.toReal_pos h0 hab
  have hdd : ENNReal.ofReal d.toReal = d := ENNReal.ofReal_toReal hab
  have hhalf : ENNReal.ofReal (d.toReal / 2) = d / 2 := by
    rw [ENNReal.ofReal_div_of_pos two_pos, hdd]; simp
  -- approximate midpoints
  have hz : ∀ k : ℕ, ∃ z, edist a z = d / 2 ∧
      edist z b ≤ d / 2 + ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
    intro k
    obtain ⟨z, hz1, hz2⟩ := exists_edist_eq_le_of_isLengthSpace h (x := a) (y := b) hab (a := d.toReal / 2)
      (ε := 1 / ((k : ℝ) + 1)) (by positivity)
      (by rw [hhalf]; exact ENNReal.half_le_self.trans hd.le |>.trans le_rfl) (by positivity)
    refine ⟨z, by rw [hz1, hhalf], ?_⟩
    rw [hhalf] at hz2
    have : d - d / 2 = d / 2 := ENNReal.sub_half hab
    rwa [this] at hz2
  choose zs hzs1 hzs2 using hz
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < d.toReal / 2 by positivity)
  have hmem : ∀ k, zs (k + N) ∈ closedEBall y D := by
    intro k
    rw [mem_closedEBall]
    have hk : ENNReal.ofReal (1 / (((k + N : ℕ) : ℝ) + 1)) ≤ d / 2 := by
      rw [← hhalf]
      refine ENNReal.ofReal_le_ofReal ?_
      have : (1 : ℝ) / (((k + N : ℕ) : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      linarith
    calc edist (zs (k + N)) y ≤ edist (zs (k + N)) b + edist b y := edist_triangle _ _ _
      _ ≤ (d / 2 + ENNReal.ofReal (1 / (((k + N : ℕ) : ℝ) + 1))) + edist b y :=
          add_le_add (hzs2 _) le_rfl
      _ ≤ (d / 2 + d / 2) + edist b y := add_le_add (add_le_add le_rfl hk) le_rfl
      _ ≤ D := by rw [ENNReal.add_halves]; exact hgood
  obtain ⟨z, hzK, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  refine ⟨z, hzK, ?_, ?_⟩
  · have h1 : Tendsto (fun n => edist a (zs (φ n + N))) atTop (𝓝 (edist a z)) :=
      tendsto_const_nhds.edist hlim
    have h2 : Tendsto (fun n => edist a (zs (φ n + N))) atTop (𝓝 (d / 2)) := by
      simp_rw [hzs1]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  · have hza : edist a z = d / 2 := by
      have h1 : Tendsto (fun n => edist a (zs (φ n + N))) atTop (𝓝 (edist a z)) :=
        tendsto_const_nhds.edist hlim
      have h2 : Tendsto (fun n => edist a (zs (φ n + N))) atTop (𝓝 (d / 2)) := by
        simp_rw [hzs1]; exact tendsto_const_nhds
      exact tendsto_nhds_unique h1 h2
    have hle : edist z b ≤ d / 2 := by
      have hT : Tendsto (fun n => edist (zs (φ n + N)) b) atTop (𝓝 (edist z b)) :=
        hlim.edist tendsto_const_nhds
      have hB : Tendsto (fun n : ℕ => d / 2 + ENNReal.ofReal (1 / (((φ n + N : ℕ) : ℝ) + 1)))
          atTop (𝓝 (d / 2)) := by
        have h3 : Tendsto (fun n : ℕ => (1 : ℝ) / (((φ n + N : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (tendsto_atTop_mono (fun n => Nat.le_add_right (φ n) N) hφ.tendsto_atTop)
        have h4 := (ENNReal.tendsto_ofReal h3)
        rw [ENNReal.ofReal_zero] at h4
        simpa using (tendsto_const_nhds (x := d / 2)).add h4
      exact le_of_tendsto_of_tendsto' hT hB fun n => hzs2 _
    have htri : d ≤ edist a z + edist z b := edist_triangle _ _ _
    rw [hza] at htri
    have : d / 2 ≤ edist z b := by
      refine (ENNReal.add_le_add_iff_left (a := d / 2) (ENNReal.div_ne_top hab two_ne_zero)).1 ?_
      rwa [ENNReal.add_halves]
    exact le_antisymm hle this

end Emetric

section ShortestPath

variable {X : Type*} [EMetricSpace X]

/-- **Local shortest path (metric part of the local Hopf-Rinow theorem).** In an emetric length
space, if `D = d(x,y) < ⊤` and the closed ball `B̄_D(y)` is compact, then there is a unit-speed
shortest path `σ : [0,D] → B̄_D(y)` from `x` to `y`. No completeness or connectedness is used. -/
theorem exists_shortestPath_of_isCompact (h : IsLengthSpace X) {x y : X}
    (hxy : edist x y ≠ ⊤) (hK : IsCompact (closedEBall y (edist x y))) :
    ∃ σ : ℝ → X, σ 0 = x ∧ σ (edist x y).toReal = y ∧
      (∀ s ∈ Icc (0 : ℝ) (edist x y).toReal, σ s ∈ closedEBall y (edist x y)) ∧
      ∀ s ∈ Icc (0 : ℝ) (edist x y).toReal, ∀ t ∈ Icc (0 : ℝ) (edist x y).toReal,
        edist (σ s) (σ t) = ENNReal.ofReal |s - t| := by
  set D := edist x y with hD
  rcases eq_or_ne D 0 with h0 | h0
  · have hxy0 : x = y := edist_eq_zero.1 h0
    refine ⟨fun _ => x, rfl, by simp [hxy0], fun s hs => ?_, fun s hs t ht => ?_⟩
    · exact mem_closedEBall.2 le_rfl
    · rw [h0, ENNReal.toReal_zero] at hs ht
      obtain rfl : s = 0 := le_antisymm hs.2 hs.1
      obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      simp
  set S : Set X := closedEBall y D with hS
  have hxS : x ∈ S := mem_closedEBall.2 le_rfl
  have hyS : y ∈ S := by rw [hS, mem_closedEBall]; simp
  have hfin : ∀ a b : S, edist a b ≠ ⊤ := by
    intro a b
    have ha : edist (a : X) y ≤ D := mem_closedEBall.1 a.2
    have hb : edist (b : X) y ≤ D := mem_closedEBall.1 b.2
    rw [Subtype.edist_eq]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hxy, hxy⟩ |> fun h2 =>
      ENNReal.add_ne_top.2 ⟨h2, h2⟩) ?_
    calc edist (a : X) b ≤ edist (a : X) y + edist y b := edist_triangle _ _ _
      _ ≤ (D + D) + (D + D) := by
          rw [edist_comm y]
          exact add_le_add (ha.trans le_self_add) (hb.trans le_self_add)
  let _ : PseudoMetricSpace S := PseudoEMetricSpace.toPseudoMetricSpace hfin
  have : CompactSpace S := isCompact_iff_compactSpace.1 hK
  let P : S → S → Prop := fun a b => edist (a : X) b + edist (b : X) y ≤ D
  have hmid : ∀ a b : S, P a b → ∃ z : S, dist a z = dist a b / 2 ∧ dist z b = dist a b / 2 ∧
      P a z ∧ P z b := by
    intro a b hab
    obtain ⟨z, hzS, hz1, hz2⟩ := exists_goodMidpoint_of_isLengthSpace h hxy hK hab
    refine ⟨⟨z, hzS⟩, ?_, ?_, ?_, ?_⟩
    · rw [dist_edist, dist_edist]
      change (edist (a : X) z).toReal = (edist (a : X) b).toReal / 2
      rw [hz1, ENNReal.toReal_div]; simp
    · rw [dist_edist, dist_edist]
      change (edist z (b : X)).toReal = (edist (a : X) b).toReal / 2
      rw [hz2, ENNReal.toReal_div]; simp
    · change edist (a : X) z + edist z y ≤ D
      calc edist (a : X) z + edist z y
          ≤ edist (a : X) b / 2 + (edist (a : X) b / 2 + edist (b : X) y) := by
            rw [hz1]
            refine add_le_add le_rfl ?_
            calc edist z y ≤ edist z (b : X) + edist (b : X) y := edist_triangle _ _ _
              _ = _ := by rw [hz2]
        _ = edist (a : X) b + edist (b : X) y := by
            rw [← add_assoc, ENNReal.add_halves]
        _ ≤ D := hab
    · change edist z (b : X) + edist (b : X) y ≤ D
      calc edist z (b : X) + edist (b : X) y ≤ edist (a : X) b + edist (b : X) y := by
            rw [hz2]; exact add_le_add ENNReal.half_le_self le_rfl
        _ ≤ D := hab
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := exists_constSpeed_geodesic_of_good_midpoints P hmid ⟨x, hxS⟩
    ⟨y, hyS⟩ (by change edist x y + edist y y ≤ D; simp [hD])
  have hDpos : 0 < D.toReal := ENNReal.toReal_pos h0 hxy
  have hdist : dist (⟨x, hxS⟩ : S) ⟨y, hyS⟩ = D.toReal := by
    rw [dist_edist]; rfl
  have hmem : ∀ s ∈ Icc (0 : ℝ) D.toReal, s / D.toReal ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨div_nonneg hs.1 hDpos.le, (div_le_one hDpos).2 hs.2⟩
  refine ⟨fun s => (γ (s / D.toReal) : X), ?_, ?_, fun s hs => (γ _).2, fun s hs t ht => ?_⟩
  · simp only [zero_div, hγ0]
  · simp only [div_self hDpos.ne', hγ1]
  · have := hγ _ (hmem s hs) _ (hmem t ht)
    rw [hdist] at this
    change edist (γ (s / D.toReal)) (γ (t / D.toReal)) = _
    rw [edist_dist, this, ← sub_div, abs_div, abs_of_pos hDpos, div_mul_cancel₀ _ hDpos.ne']

end ShortestPath

section Closure

variable {X : Type*} [PseudoEMetricSpace X]

/-- In a length space the closure of the open ball of radius `r > 0` is the closed ball. -/
theorem closure_eball_eq_closedEBall_of_isLengthSpace (h : IsLengthSpace X) (p : X) {r : ℝ}
    (hr : 0 < r) :
    closure (eball p (ENNReal.ofReal r)) = closedEBall p (ENNReal.ofReal r) := by
  refine subset_antisymm (closure_minimal eball_subset_closedEBall ?_) fun z hz => ?_
  · show IsClosed {z : X | edist z p ≤ ENNReal.ofReal r}
    exact isClosed_le (continuous_id.edist continuous_const) continuous_const
  rw [mem_closedEBall] at hz
  rw [EMetric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ0, h0pos, hδ0⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  have hδ0pos : (0 : ℝ) < δ0 := by exact_mod_cast ENNReal.coe_pos.1 h0pos
  set δ : ℝ := min r (δ0 / 3) with hδ
  have hδpos : 0 < δ := lt_min hr (by positivity)
  have hδr : δ ≤ r := min_le_left _ _
  have hδ3 : δ ≤ δ0 / 3 := min_le_right _ _
  by_cases hlt : edist z p < ENNReal.ofReal r
  · exact ⟨z, hlt, by simpa using hε⟩
  have hzp : edist p z = ENNReal.ofReal r := by
    rw [edist_comm]; exact le_antisymm hz (not_lt.1 hlt)
  have hfin : edist p z ≠ ⊤ := by rw [hzp]; exact ENNReal.ofReal_ne_top
  obtain ⟨w, hw1, hw2⟩ := exists_edist_eq_le_of_isLengthSpace h hfin (a := r - δ) (ε := δ) (by linarith)
    (by rw [hzp]; exact ENNReal.ofReal_le_ofReal (by linarith)) hδpos
  refine ⟨w, ?_, ?_⟩
  · rw [mem_eball, edist_comm, hw1]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).2 (by linarith)
  · have h1 : edist w z ≤ ENNReal.ofReal δ + ENNReal.ofReal δ := by
      refine hw2.trans ?_
      rw [hzp, ← ENNReal.ofReal_sub _ (by linarith), show r - (r - δ) = δ by ring]
    rw [edist_comm]
    refine h1.trans_lt ?_
    rw [← ENNReal.ofReal_add hδpos.le hδpos.le]
    calc ENNReal.ofReal (δ + δ) ≤ ENNReal.ofReal δ0 :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ = (δ0 : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
      _ < ε := hδ0

end Closure

section Riemannian

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- Closure of an open ball = closed ball in a Riemannian manifold (a length space), `0 < r`. -/
theorem closure_eball_eq_closedEBall [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] (p : M) {r : ℝ}
    (hr : 0 < r) :
    closure (eball p (ENNReal.ofReal r)) = closedEBall p (ENNReal.ofReal r) :=
  closure_eball_eq_closedEBall_of_isLengthSpace
    (isLengthSpace_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) M) p hr

end Riemannian

end RicciGeometry
