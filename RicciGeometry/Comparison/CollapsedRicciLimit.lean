module

public import RicciGeometry.Comparison.NCRicciLimit

/-!
# Ricci limits and collapsed Ricci limits as classes

`IsRicciLimit n X x`: `(X, x)` is a pointed Gromov-Hausdorff limit (Definition 9.6) of the pointed
components of complete Riemannian `n`-manifolds with `Ric ≥ −1` (no volume clause);
`IsCollapsedRicciLimit n X x`: the same, with `Vol(B_1(p_i)) → 0`.

* `IsNCRicciLimit.toIsRicciLimit`, `IsCollapsedRicciLimit.toIsRicciLimit`;
* geodesic, recentring, tangent cones (`IsRicciLimit.tangentCone` volume-free;
  `IsCollapsedRicciLimit.tangentCone`: collapse persists, by relative Bishop-Gromov).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u u' v w

namespace RicciGeometry

open IntermediateCurvature OpenSubset Rescale

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local instance instLocallyConnectedSpaceEuclideanCRL (n : ℕ) :
    LocallyConnectedSpace (𝔼 n) := inferInstance

/-- **Pointed Ricci limits** in manifold universe `u` (bundled existential, no volume clause). -/
def IsRicciLimit (n : ℕ) (X : Type w) [MetricSpace X] [ProperSpace X] (x : X) : Prop :=
  ∃ (M : ℕ → Type u) (_ : ∀ i, EMetricSpace (M i)) (_ : ∀ i, ChartedSpace (𝔼 n) (M i))
    (_ : ∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i))
    (_ : ∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x))
    (_ : ∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n)
      (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x))
    (_ : ∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)) (_ : ∀ i, CompleteSpace (M i))
    (_ : ∀ i, MeasurableSpace (M i)) (_ : ∀ i, BorelSpace (M i)),
    (∀ i, RicciGE n (M i) (-1)) ∧ ∃ p : ∀ i, M i,
    PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x

/-- **Pointed collapsed Ricci limits** in manifold universe `u`: `Ric ≥ −1`, `Vol(B_1(p_i)) → 0`
(the negation of the volume hypothesis of Corollary 16.21 along the sequence). -/
def IsCollapsedRicciLimit (n : ℕ) (X : Type w) [MetricSpace X] [ProperSpace X] (x : X) : Prop :=
  ∃ (M : ℕ → Type u) (_ : ∀ i, EMetricSpace (M i)) (_ : ∀ i, ChartedSpace (𝔼 n) (M i))
    (_ : ∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i))
    (_ : ∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x))
    (_ : ∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n)
      (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x))
    (_ : ∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)) (_ : ∀ i, CompleteSpace (M i))
    (_ : ∀ i, MeasurableSpace (M i)) (_ : ∀ i, BorelSpace (M i)),
    (∀ i, RicciGE n (M i) (-1)) ∧ ∃ p : ∀ i, M i,
    Tendsto (fun i ↦ (notesVolume n (M i) (eball (p i) (ENNReal.ofReal 1))).toReal) atTop (𝓝 0) ∧
    PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x

section Volume

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

/-- **Relative Bishop-Gromov (upper bound).** If `Ric ≥ −1`, `d(x, p) + s ≤ D`, `1 ≤ D`, then
`|B_s(x)| ≤ (V(n, −1, D) / V(n, −1, 1)) |B_1(p)|`. -/
theorem ballVolume_notesVolume_le (hn : 1 ≤ n) (hRic : RicciGE n M (-1)) {p x : M} {s D : ℝ}
    (hfin : edist x p ≠ ⊤) (hs : 0 < s) (hsD : (edist x p).toReal + s ≤ D) (hD1 : 1 ≤ D) :
    ballVolume (notesVolume n M) x s ≤
      volModel n (-1) D / volModel n (-1) 1 * ballVolume (notesVolume n M) p 1 := by
  have hRicN := ricciGE_normalize hn hRic
  have hD0 : 0 < D := one_pos.trans_le hD1
  have hsub : eball x (ENNReal.ofReal s) ⊆ eball p (ENNReal.ofReal D) := by
    intro z hz
    rw [mem_eball'] at hz ⊢
    calc edist p z ≤ edist p x + edist x z := edist_triangle _ _ _
      _ < edist p x + ENNReal.ofReal s := ENNReal.add_lt_add_left (by rwa [edist_comm]) hz
      _ = ENNReal.ofReal ((edist x p).toReal + s) := by
          rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hs.le, ENNReal.ofReal_toReal hfin,
            edist_comm]
      _ ≤ ENNReal.ofReal D := ENNReal.ofReal_le_ofReal hsD
  have hfinD : notesVolume n M (eball p (ENNReal.ofReal D)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (measure_eball_le_volModel_of_ricciGE hn hRicN isRiemannianVolume_notesVolume p hD0
        (Or.inl (by norm_num)))
  have h1 : ballVolume (notesVolume n M) x s ≤ ballVolume (notesVolume n M) p D :=
    ENNReal.toReal_mono hfinD (measure_mono hsub)
  have hBG := ballVolume_div_volModel_antitone hn (by norm_num) hRicN
    isRiemannianVolume_notesVolume p one_pos hD1
  have hV1 := volModel_pos hn (by norm_num : (-1 : ℝ) ≤ 0) one_pos
  have hVD := volModel_pos hn (by norm_num : (-1 : ℝ) ≤ 0) hD0
  have h2 : ballVolume (notesVolume n M) p D ≤
      volModel n (-1) D / volModel n (-1) 1 * ballVolume (notesVolume n M) p 1 := by
    rw [div_le_iff₀ hVD] at hBG
    calc ballVolume (notesVolume n M) p D
        ≤ ballVolume (notesVolume n M) p 1 / volModel n (-1) 1 * volModel n (-1) D := hBG
      _ = volModel n (-1) D / volModel n (-1) 1 * ballVolume (notesVolume n M) p 1 := by ring
  exact h1.trans h2

end Volume

namespace IsNCRicciLimit

/-- A noncollapsed Ricci limit is a Ricci limit. -/
theorem toIsRicciLimit {n : ℕ} {X : Type w} [MetricSpace X] [ProperSpace X] {x : X}
    (h : IsNCRicciLimit.{u, w} n X x) : IsRicciLimit.{u, w} n X x := by
  obtain ⟨M, _, _, _, _, _, _, _, _, _, hRic, p, -, hconv⟩ := h
  exact ⟨M, fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ inferInstance,
    fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ inferInstance,
    fun i ↦ inferInstance, fun i ↦ inferInstance, hRic, p, hconv⟩

end IsNCRicciLimit

namespace IsCollapsedRicciLimit

/-- A collapsed Ricci limit is a Ricci limit. -/
theorem toIsRicciLimit {n : ℕ} {X : Type w} [MetricSpace X] [ProperSpace X] {x : X}
    (h : IsCollapsedRicciLimit.{u, w} n X x) : IsRicciLimit.{u, w} n X x := by
  obtain ⟨M, _, _, _, _, _, _, _, _, _, hRic, p, -, hconv⟩ := h
  exact ⟨M, fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ inferInstance,
    fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ inferInstance,
    fun i ↦ inferInstance, fun i ↦ inferInstance, hRic, p, hconv⟩

end IsCollapsedRicciLimit

namespace IsRicciLimit

variable {n : ℕ} {X : Type w} [MetricSpace X] [ProperSpace X] {x : X}

/-- A Ricci limit is a geodesic space. -/
theorem isGeodesicSpace (h : IsRicciLimit.{u, w} n X x) : IsGeodesicSpace X := by
  obtain ⟨M, _, _, _, _, _, _, _, _, _, hRic, p, hconv⟩ := h
  exact isGeodesicSpace_of_pointedGHCloseConverges
    (fun i ↦ isGeodesicSpace_pointedComponent (p i)) hconv.pointedGHCloseConverges

/-- **Recentring.** A Ricci limit is a Ricci limit at every base point. -/
theorem recenter (h : IsRicciLimit.{u, w} n X x) (x' : X) : IsRicciLimit.{u, w} n X x' := by
  obtain ⟨M, _, _, _, _, _, _, _, _, _, hRic, p, hconv⟩ := h
  obtain ⟨Z, _, hc, hsep, Ψi, Ψ, hΨi, hΨ, hclause⟩ := id hconv
  obtain ⟨b, hb⟩ := exists_seq_near_of_clause hΨi hclause x'
  have hbc := PointedGHCloseConverges.of_near_base hΨi hΨ hclause hb
  refine ⟨M, fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ inferInstance,
    fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ inferInstance,
    fun i ↦ inferInstance, fun i ↦ inferInstance, hRic, fun i ↦ pcVal (b i), ?_⟩
  exact (IsNCRicciLimit.pointedGHCloseConverges_recenterComponent hbc).pointedGHConverges

/-- **Tangent cones of Ricci limits** are Ricci limits (volume-free version of N2), through the
manifolds `Rescale (s_j)⁻¹ (M_{k_j})`. -/
theorem tangentCone (h : IsRicciLimit.{u, w} n X x) {x' : X} {C : Type w}
    [MetricSpace C] [ProperSpace C] {o : C} (hC : IsTangentCone X x' C o) :
    IsRicciLimit.{u, w} n C o := by
  have hX : IsGeodesicSpace X := h.isGeodesicSpace
  obtain ⟨M, _, _, _, _, _, _, _, _, _, hRic, p, hconv⟩ := h
  obtain ⟨r, hr, hr0, φ, hφ, hconvC⟩ := hC
  have hCg : IsGeodesicSpace C := isGeodesicSpace_of_pointedGHCloseConverges
    (fun j ↦ isGeodesicSpace_rescaled hX) hconvC.pointedGHCloseConverges
  obtain ⟨Z, _, hc, hsep, Ψi, Ψ, hΨi, hΨ, hclause⟩ := id hconv
  obtain ⟨k, z', q, hk, hz', hq, hconvq⟩ := exists_blowup_approx (n := n) (M := M) (p := p) hΨi hΨ
    hclause (ms := fun i ↦ i) (fun a b hab ↦ hab) hCg hr (φ := φ) hconvC o (R := 1) one_pos
    (ε := fun j ↦ 1 / ((j : ℝ) + 1)) (fun j ↦ by positivity) (fun _ _ _ _ ↦ True)
    (fun _ _ ↦ Eventually.of_forall fun _ _ _ ↦ trivial)
  set s : ℕ → ℝ := fun j ↦ 1 * r (φ j) with hs_def
  have hs : ∀ j, 0 < s j := fun j ↦ by simp only [hs_def, one_mul]; exact hr _
  have hs0 : Tendsto s atTop (𝓝 0) := by
    have := hr0.comp hφ.tendsto_atTop
    simp only [hs_def, one_mul]
    exact this
  have hconvq' : PointedGHCloseConverges
      (X := fun j ↦ Rescaled (s j) (PointedComponent n (p (k j))))
      (fun j ↦ toRescaled (s j) (q j)) o := by
    have := hconvq.of_scale (c := 1) one_pos (fun j ↦ id) (fun j ↦ Function.surjective_id)
      (fun j x y ↦ by simp) (ofRescaled : Rescaled 1 C → C) (fun a ↦ ⟨toRescaled 1 a, rfl⟩)
      (fun a b ↦ by rw [one_mul, dist_rescaled one_pos]; simp)
      (fun j ↦ toRescaled (s j) (q j)) (fun j ↦ rfl)
    simpa using this
  obtain ⟨J, hJ⟩ := eventually_atTop.1
    (hs0.eventually (ge_mem_nhds (zero_lt_one : (0 : ℝ) < 1)))
  have hψ : StrictMono (fun i : ℕ ↦ i + J) := fun a b hab ↦ by simpa using hab
  have hconvt := hconvq'.comp_strictMono hψ
  have hF : ∀ i, Fact (0 < (s (i + J))⁻¹) := fun i ↦ ⟨inv_pos.2 (hs _)⟩
  refine ⟨fun i ↦ Rescale (s (i + J))⁻¹ (M (k (i + J))), fun i ↦ inferInstance,
    fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ inferInstance,
    fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ inferInstance,
    fun i ↦ ricciGE_rescale_inv_neg_one (hJ _ (by omega)) (hRic _),
    fun i ↦ toRescale (s (i + J))⁻¹ (pcVal (q (i + J))), ?_⟩
  exact pointedGHConverges_of_rescaleComponent (M := fun i ↦ M (k (i + J)))
    (p := fun i ↦ p (k (i + J))) (q := fun i ↦ q (i + J)) (s := fun i ↦ s (i + J))
    (fun i ↦ hs _) hconvt

end IsRicciLimit

namespace IsCollapsedRicciLimit

variable {n : ℕ} {X : Type w} [MetricSpace X] [ProperSpace X] {x : X}

/-- A collapsed Ricci limit is a geodesic space. -/
theorem isGeodesicSpace (h : IsCollapsedRicciLimit.{u, w} n X x) : IsGeodesicSpace X :=
  h.toIsRicciLimit.isGeodesicSpace

/-- **Recentring** (`n ≥ 1`): a collapsed Ricci limit is a collapsed Ricci limit at every base
point; `Vol(B_1(b_i)) ≤ (V(D+1)/V(1)) Vol(B_1(p_i))`. -/
theorem recenter (hn : 1 ≤ n) (h : IsCollapsedRicciLimit.{u, w} n X x) (x' : X) :
    IsCollapsedRicciLimit.{u, w} n X x' := by
  obtain ⟨M, _, _, _, _, _, _, _, _, _, hRic, p, hv, hconv⟩ := h
  obtain ⟨Z, _, hc, hsep, Ψi, Ψ, hΨi, hΨ, hclause⟩ := id hconv
  obtain ⟨b, hb⟩ := exists_seq_near_of_clause hΨi hclause x'
  have hbc := PointedGHCloseConverges.of_near_base hΨi hΨ hclause hb
  obtain ⟨i₀, hi₀⟩ := hclause 1 one_pos 1 one_pos
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ((eventually_ge_atTop i₀).and
    (hb.eventually (ge_mem_nhds (zero_lt_one : (0 : ℝ) < 1))))
  set D0 : ℝ := dist x x' + 2 with hD0
  have hbd : ∀ i ≥ J, dist (PointedComponent.base n (p i)) (b i) ≤ D0 := fun i hi ↦ by
    obtain ⟨h1, h2⟩ := hJ i hi
    have h3 := (hi₀ i h1).1
    rw [← (hΨi i).dist_eq]
    have := dist_triangle4 (Ψi i (PointedComponent.base n (p i))) (Ψ x) (Ψ x') (Ψi i (b i))
    rw [hΨ.dist_eq, dist_comm (Ψ x') (Ψi i (b i))] at this
    linarith
  have hψ : StrictMono (fun i : ℕ ↦ i + J) := fun a b hab ↦ by simpa using hab
  have hbc' := (hbc.comp_strictMono hψ)
  set K : ℝ := volModel n (-1) (D0 + 1) / volModel n (-1) 1 with hK
  refine ⟨fun i ↦ M (i + J), fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ inferInstance,
    fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ inferInstance,
    fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ hRic _,
    fun i ↦ pcVal (b (i + J)), ?_, ?_⟩
  · have hle : ∀ i, (notesVolume n (M (i + J)) (eball (pcVal (b (i + J))) (ENNReal.ofReal 1))).toReal
        ≤ K * (notesVolume n (M (i + J)) (eball (p (i + J)) (ENNReal.ofReal 1))).toReal := fun i ↦ by
      have hfin : edist (pcVal (b (i + J))) (p (i + J)) ≠ ⊤ :=
        edist_pc_ne_top (b (i + J)) (PointedComponent.base n (p (i + J)))
      have hD : (edist (pcVal (b (i + J))) (p (i + J))).toReal + 1 ≤ D0 + 1 := by
        have e : (edist (pcVal (b (i + J))) (p (i + J))).toReal =
            dist (b (i + J)) (PointedComponent.base n (p (i + J))) :=
          (dist_pc (b (i + J)) (PointedComponent.base n (p (i + J)))).symm
        rw [e, dist_comm]
        linarith [hbd (i + J) (by omega)]
      exact ballVolume_notesVolume_le hn (hRic _) hfin one_pos hD
        (by linarith [dist_nonneg (x := x) (y := x')])
    have hlim := ((hv.comp (tendsto_add_atTop_nat J)).const_mul K)
    rw [mul_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun i ↦ ENNReal.toReal_nonneg) hle
  · exact (IsNCRicciLimit.pointedGHCloseConverges_recenterComponent hbc').pointedGHConverges

/-- **Tangent cones of collapsed Ricci limits are collapsed Ricci limits** (`n ≥ 1`): the
rescaled unit-ball volumes are `s_j^{-n} |B_{s_j}(q_j)| ≤ s_j^{-n} (V(D+1)/V(1)) |B_1(p_{k_j})|`,
and `k_j` is chosen with `|B_1(p_{k_j})| ≤ s_j^n/(j+1)`. -/
theorem tangentCone (hn : 1 ≤ n) (h : IsCollapsedRicciLimit.{u, w} n X x) {x' : X} {C : Type w}
    [MetricSpace C] [ProperSpace C] {o : C} (hC : IsTangentCone X x' C o) :
    IsCollapsedRicciLimit.{u, w} n C o := by
  have hX : IsGeodesicSpace X := h.isGeodesicSpace
  obtain ⟨M, _, _, _, _, _, _, _, _, _, hRic, p, hv, hconv⟩ := h
  obtain ⟨r, hr, hr0, φ, hφ, hconvC⟩ := hC
  have hCg : IsGeodesicSpace C := isGeodesicSpace_of_pointedGHCloseConverges
    (fun j ↦ isGeodesicSpace_rescaled hX) hconvC.pointedGHCloseConverges
  obtain ⟨Z, _, hc, hsep, Ψi, Ψ, hΨi, hΨ, hclause⟩ := id hconv
  obtain ⟨k, z', q, hk, hz', hq, hconvq⟩ := exists_blowup_approx (n := n) (M := M) (p := p) hΨi hΨ
    hclause (ms := fun i ↦ i) (fun a b hab ↦ hab) hCg hr (φ := φ) hconvC o (R := 1) one_pos
    (ε := fun j ↦ 1 / ((j : ℝ) + 1)) (fun j ↦ by positivity)
    (fun j _ k _ ↦ (notesVolume n (M k) (eball (p k) (ENNReal.ofReal 1))).toReal ≤
      (1 * r (φ j)) ^ n / ((j : ℝ) + 1))
    (fun j _ ↦ by
      have hpos : 0 < (1 * r (φ j)) ^ n / ((j : ℝ) + 1) := by
        have := hr (φ j)
        positivity
      exact (hv.eventually (ge_mem_nhds hpos)).mono fun k hk _ _ ↦ hk)
  set s : ℕ → ℝ := fun j ↦ 1 * r (φ j) with hs_def
  have hs : ∀ j, 0 < s j := fun j ↦ by simp only [hs_def, one_mul]; exact hr _
  have hs0 : Tendsto s atTop (𝓝 0) := by
    have := hr0.comp hφ.tendsto_atTop
    simp only [hs_def, one_mul]
    exact this
  have hconvq' : PointedGHCloseConverges
      (X := fun j ↦ Rescaled (s j) (PointedComponent n (p (k j))))
      (fun j ↦ toRescaled (s j) (q j)) o := by
    have := hconvq.of_scale (c := 1) one_pos (fun j ↦ id) (fun j ↦ Function.surjective_id)
      (fun j x y ↦ by simp) (ofRescaled : Rescaled 1 C → C) (fun a ↦ ⟨toRescaled 1 a, rfl⟩)
      (fun a b ↦ by rw [one_mul, dist_rescaled one_pos]; simp)
      (fun j ↦ toRescaled (s j) (q j)) (fun j ↦ rfl)
    simpa using this
  obtain ⟨i₀, hi₀⟩ := hclause 1 one_pos 1 one_pos
  set D0 : ℝ := dist x x' + 3 with hD0
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ((hk.eventually_ge_atTop i₀).and
    ((hs0.eventually (ge_mem_nhds (zero_lt_one : (0 : ℝ) < 1))).and hz'))
  have hbd : ∀ j ≥ J, dist (PointedComponent.base n (p (k j))) (q j) ≤ D0 ∧ s j ≤ 1 :=
    fun j hj ↦ by
    obtain ⟨h1, h2, h3⟩ := hJ j hj
    have h4 := (hi₀ (k j) h1).1
    have h5 := (hq j).1
    have hε1 : 1 / ((j : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
    have h6 : dist x' (z' j) ≤ 1 := by
      refine h3.trans ?_
      rw [dist_self, zero_add, one_mul]
      simpa [hs_def] using h2
    refine ⟨?_, h2⟩
    rw [← (hΨi (k j)).dist_eq]
    have := dist_triangle4 (Ψi (k j) (PointedComponent.base n (p (k j)))) (Ψ x) (Ψ (z' j))
      (Ψi (k j) (q j))
    rw [hΨ.dist_eq, dist_comm (Ψ (z' j)) (Ψi (k j) (q j))] at this
    have h7 := dist_triangle x x' (z' j)
    linarith
  have hψ : StrictMono (fun i : ℕ ↦ i + J) := fun a b hab ↦ by simpa using hab
  have hconvt := hconvq'.comp_strictMono hψ
  have hF : ∀ i, Fact (0 < (s (i + J))⁻¹) := fun i ↦ ⟨inv_pos.2 (hs _)⟩
  set K : ℝ := volModel n (-1) (D0 + 1) / volModel n (-1) 1 with hK
  have hK0 : 0 ≤ K := div_nonneg
    (volModel_pos hn (by norm_num : (-1 : ℝ) ≤ 0) (by positivity)).le
    (volModel_pos hn (by norm_num : (-1 : ℝ) ≤ 0) one_pos).le
  refine ⟨fun i ↦ Rescale (s (i + J))⁻¹ (M (k (i + J))), fun i ↦ inferInstance,
    fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ inferInstance,
    fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ inferInstance,
    fun i ↦ ricciGE_rescale_inv_neg_one (hbd _ (by omega)).2 (hRic _),
    fun i ↦ toRescale (s (i + J))⁻¹ (pcVal (q (i + J))), ?_, ?_⟩
  · have hle : ∀ i, (notesVolume n (Rescale (s (i + J))⁻¹ (M (k (i + J))))
        (eball (toRescale (s (i + J))⁻¹ (pcVal (q (i + J)))) (ENNReal.ofReal 1))).toReal ≤
        K * (1 / (((i + J : ℕ) : ℝ) + 1)) := fun i ↦ by
      have hfin : edist (pcVal (q (i + J))) (p (k (i + J))) ≠ ⊤ :=
        edist_pc_ne_top (q (i + J)) (PointedComponent.base n (p (k (i + J))))
      have hD : (edist (pcVal (q (i + J))) (p (k (i + J)))).toReal + s (i + J) ≤ D0 + 1 := by
        have e : (edist (pcVal (q (i + J))) (p (k (i + J)))).toReal =
            dist (q (i + J)) (PointedComponent.base n (p (k (i + J)))) :=
          (dist_pc (q (i + J)) (PointedComponent.base n (p (k (i + J))))).symm
        rw [e, dist_comm]
        linarith [(hbd (i + J) (by omega)).1, (hbd (i + J) (by omega)).2]
      have h1 := ballVolume_notesVolume_le hn (hRic (k (i + J))) hfin (hs (i + J)) hD
        (by linarith [dist_nonneg (x := x) (y := x')])
      have h2 : ballVolume (notesVolume n (M (k (i + J)))) (p (k (i + J))) 1 ≤
          (s (i + J)) ^ n / (((i + J : ℕ) : ℝ) + 1) := (hq (i + J)).2
      have h3 := ballVolume_notesVolume_rescale (n := n) (M := M (k (i + J))) (hs (i + J))
        (pcVal (q (i + J)))
      have hsn : 0 < (s (i + J)) ^ n := pow_pos (hs _) n
      have h4 : ((s (i + J))⁻¹) ^ n * ballVolume (notesVolume n (M (k (i + J))))
          (pcVal (q (i + J))) (s (i + J)) ≤ K * (1 / (((i + J : ℕ) : ℝ) + 1)) := by
        calc ((s (i + J))⁻¹) ^ n * ballVolume (notesVolume n (M (k (i + J))))
              (pcVal (q (i + J))) (s (i + J))
            ≤ ((s (i + J))⁻¹) ^ n * (K * ((s (i + J)) ^ n / (((i + J : ℕ) : ℝ) + 1))) := by
              exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hK0))
                (pow_nonneg (inv_nonneg.2 (hs _).le) n)
          _ = K * (1 / (((i + J : ℕ) : ℝ) + 1)) := by
              rw [inv_pow]; field_simp
      exact h3.le.trans h4
    have hlim : Tendsto (fun i : ℕ ↦ K * (1 / (((i + J : ℕ) : ℝ) + 1))) atTop (𝓝 0) := by
      have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat J)).const_mul K
      rwa [mul_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun i ↦ ENNReal.toReal_nonneg) hle
  · exact pointedGHConverges_of_rescaleComponent (M := fun i ↦ M (k (i + J)))
      (p := fun i ↦ p (k (i + J))) (q := fun i ↦ q (i + J)) (s := fun i ↦ s (i + J))
      (fun i ↦ hs _) hconvt

end IsCollapsedRicciLimit

end RicciGeometry
