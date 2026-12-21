module

public import RicciGeometry.Soul.PropagationAux
public import RicciGeometry.Soul.PropagationSlice
public import RicciGeometry.Soul.ConeMapMid

/-!
# Lemma 13.7, item 4: propagation along geodesics

Lecture notes, Lemma 13.7 (p. 74), item 4, sketch p. 75.

* `geodesic_mem_relInt_of_forall_lt` -- closedness step: if `c(s) ∈ ri C` for `s ∈ [0, r)` and
  `c(1) ∈ C`, then `c(r) ∈ ri C` (`0 < r < 1`);
* `geodesic_mem_relInt` -- **Lemma 13.7 (4)**: if `c(0) ∈ ri C` and `c(1) ∈ C` then
  `c([0, 1)) ⊆ ri C`.

Proof of the closedness step. For `r₁ < r` close to `r`, `x₁ = c(r₁) ∈ N`; the geodesic from `x₁`
(unit vector `ν`) is minimizing for a short time (uniform normal balls near `c(r)`). Take the apex
`q = γ(t₀)` on this minimizing segment beyond `c(r)` (so `D exp_q` is injective on the whole reversed
segment: `injective_dExp_reverse` at the end, `injective_dExp_of_segDom` inside), a slice `H ⊂ N`
(`k-1`)-dimensional through `x₁` transverse to `c'(r₁)` (which is tangent to `N` by
`mem_range_mfderiv_of_segment`). The cone from `q` over `H` is a `k`-dimensional submanifold of `C`
(`exists_coneSubmanifold_mid`) containing `c(r)`; hence `c(r) ∈ ri C`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open Bundle Manifold Set Filter Function Metric Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

variable {C : Set M}

/-- **Closedness step of Lemma 13.7 (4).** If `c(s) ∈ ri C` for all `s ∈ [0, r)` (`0 < r < 1`) and
`c(1) ∈ C`, then `c(r) ∈ ri C`. -/
theorem geodesic_mem_relInt_of_forall_lt (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) {x : M} {v : 𝔼 n} (hx : x ∈ relInt (n := n) C)
    (h1 : geodesic x v 1 ∈ C) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hlt : ∀ s ∈ Ico (0 : ℝ) r, geodesic x v s ∈ relInt (n := n) C) :
    geodesic x v r ∈ relInt (n := n) C := by
  have hcc := continuous_geodesic_curve (n := n) x v
  have hcC : ∀ t ∈ Icc (0 : ℝ) 1, geodesic x v t ∈ C := fun t ht ↦
    htc x v (relInt_subset C hx) (mem_geodesicDomain_univ x v 1) h1 t ht
  have hrC : geodesic x v r ∈ C := hcC r ⟨hr.1.le, hr.2.le⟩
  by_cases hv : v = 0
  · subst hv
    have : geodesic x (0 : 𝔼 n) r = x := by
      rw [← expMap_smul_eq (E := 𝔼 n) x 0 r, smul_zero]
      exact expMap_zero x
    rw [this]
    exact hx
  by_cases hk : setDim (n := n) C = 0
  · exact subset_relInt_of_isEmbeddedSubmanifold (singleton_subset_iff.2 hrC)
      (by rw [hk]; exact isEmbeddedSubmanifold_singleton _) rfl
  obtain ⟨j, hj⟩ : ∃ j, setDim (n := n) C = j + 1 := ⟨setDim (n := n) C - 1, by omega⟩
  have hnpos : 0 < n := by have := setDim_le (n := n) (M := M) C; omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Module.finrank ℝ (𝔼 n) = m + 1 :=
    ⟨n - 1, by rw [finrank_euclideanSpace_fin]; omega⟩
  set a : ℝ := @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v with ha
  have hapos : 0 < a := lt_of_le_of_ne (tnorm_nonneg x v) (Ne.symm ((tnorm_eq_zero x).not.mpr hv))
  -- uniform normal balls near `c(r)` and the choice of `r₁ < r`
  obtain ⟨ρ, hρ, hρev⟩ := exists_uniform_isNormalBall (E := 𝔼 n) (geodesic x v r)
  have hev : ∀ᶠ τ in 𝓝 r, ∃ e : OpenPartialHomeomorph (𝔼 n) M,
      IsNormalBall (𝔼 n) (geodesic x v τ) ρ e := hcc.continuousAt.eventually hρev
  obtain ⟨δ, hδ, hδev⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min (δ / 2) (min (r / 2) (ρ / (4 * a))) := ⟨_, rfl⟩
  have hηpos : 0 < η := hηdef ▸ lt_min (half_pos hδ) (lt_min (half_pos hr.1) (by positivity))
  have hη1 : η ≤ δ / 2 := hηdef ▸ min_le_left _ _
  have hη2 : η ≤ r / 2 := hηdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ ρ / (4 * a) := hηdef ▸ (min_le_right _ _).trans (min_le_right _ _)
  set r₁ : ℝ := r - η with hr₁def
  have hr₁0 : 0 < r₁ := by rw [hr₁def]; linarith
  have hr₁r : r₁ < r := by rw [hr₁def]; linarith
  obtain ⟨e₁, he₁⟩ := hδev (y := r₁) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hx₁N : geodesic x v r₁ ∈ relInt (n := n) C := hlt r₁ ⟨hr₁0.le, hr₁r⟩
  have hσs : a * (r - r₁) ≤ ρ / 4 := by
    have : r - r₁ = η := by rw [hr₁def]; ring
    rw [this]
    calc a * η ≤ a * (ρ / (4 * a)) := mul_le_mul_of_nonneg_left hη3 hapos.le
      _ = ρ / 4 := by field_simp
  -- the unit vector at `x₁ = c(r₁)`
  obtain ⟨ν, hν, hνgeo⟩ := geodesic_unit_reparam (n := n) (x := x) hv r₁
  have hν0 : ν ≠ 0 := by
    rintro rfl
    have h0 : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (geodesic x v r₁)) _ (0 : 𝔼 n) = 0 :=
      (tnorm_eq_zero _).2 rfl
    rw [h0] at hν
    exact zero_ne_one hν
  have hνg : ∀ σ : ℝ, geodesic (geodesic x v r₁) ν σ = geodesic x v (r₁ + a⁻¹ * σ) := hνgeo
  -- a chart of `N` at `x₁` and the local agreement of `N` and `C`
  have hN : IsEmbeddedSubmanifold (n := n) (j + 1) (relInt (n := n) C) := by
    have := isEmbeddedSubmanifold_relInt hne htc hcpt
    rwa [hj] at this
  obtain ⟨U₁, W, φN, hl, hx₁U₁⟩ := hN _ hx₁N
  have himg : φN '' W = relInt (n := n) C ∩ U₁ := hl.2.2.2.2.1
  obtain ⟨w₁, hw₁W, hw₁x⟩ : geodesic x v r₁ ∈ φN '' W := himg ▸ ⟨hx₁N, hx₁U₁⟩
  obtain ⟨U, hU, hx₁U, hUeq⟩ := exists_relInt_inter_eq hne htc hcpt _ hx₁N
  have hUN : C ∩ U ⊆ relInt (n := n) C := fun z hz ↦ by
    rw [← hUeq] at hz; exact hz.1
  -- tangency: `ν ∈ range Dφ_N(w₁)`
  have hO : IsOpen (U ∩ U₁) := hU.inter hl.1
  obtain ⟨δ', hδ', hδ'ev⟩ := Metric.eventually_nhds_iff.1
    (hcc.continuousAt.eventually (hO.mem_nhds (show geodesic x v r₁ ∈ U ∩ U₁ from ⟨hx₁U, hx₁U₁⟩)))
  obtain ⟨r₂, hr₂def⟩ : ∃ r₂ : ℝ, r₂ = min (r₁ + δ' / 2) ((r₁ + r) / 2) := ⟨_, rfl⟩
  have hr₂1 : r₁ < r₂ := hr₂def ▸ lt_min (by linarith) (by linarith)
  have hr₂2 : r₂ < r := hr₂def ▸ lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hr₂3 : r₂ ≤ r₁ + δ' / 2 := hr₂def ▸ min_le_left _ _
  have hexpu : ∀ t : ℝ, expMap (E := 𝔼 n) (geodesic x v r₁) (t • ((a * (r₂ - r₁)) • ν) : 𝔼 n) =
      geodesic x v (r₁ + t * (r₂ - r₁)) := by
    intro t
    rw [smul_smul, expMap_smul_eq (E := 𝔼 n), hνg]
    congr 1
    field_simp
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
      expMap (E := 𝔼 n) (φN w₁) (t • ((a * (r₂ - r₁)) • ν) : 𝔼 n) ∈ U ∩ U₁ := by
    intro t ht
    rw [hw₁x, hexpu]
    refine hδ'ev ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> nlinarith [ht.1, ht.2]
  have huN : expMap (E := 𝔼 n) (φN w₁) ((a * (r₂ - r₁)) • ν : 𝔼 n) ∈ relInt (n := n) C := by
    have h := hexpu 1
    rw [one_smul] at h
    rw [hw₁x, h]
    have : r₁ + 1 * (r₂ - r₁) = r₂ := by ring
    rw [this]
    exact hlt r₂ ⟨by linarith, hr₂2⟩
  obtain ⟨ξ, hξ⟩ := mem_range_mfderiv_of_segment htc (relInt_subset C) hl hw₁W hUN hseg huN
  have hνrange : ν ∈ Set.range
      (mfderiv 𝓘(ℝ, 𝔼 (j + 1)) 𝓘(ℝ, 𝔼 n) φN w₁ : (𝔼 (j + 1)) →L[ℝ] (𝔼 n)) := by
    refine ⟨(a * (r₂ - r₁))⁻¹ • ξ, ?_⟩
    have hne0 : a * (r₂ - r₁) ≠ 0 := (mul_pos hapos (by linarith)).ne'
    rw [map_smul, hξ]
    show (a * (r₂ - r₁))⁻¹ • ((a * (r₂ - r₁)) • ν : 𝔼 n) = ν
    rw [smul_smul, inv_mul_cancel₀ hne0, one_smul]
  -- the slice
  obtain ⟨φ, hφs, hφ0, hφN, hφinj, hφR⟩ := exists_slice hl hw₁W hνrange hν0
  -- the apex `q` on the minimizing segment beyond `c(r)`
  obtain ⟨t₂, ht₂def⟩ : ∃ t₂ : ℝ, t₂ = min ((r + 1) / 2) (r₁ + ρ / (2 * a)) := ⟨_, rfl⟩
  have ht₂r : r < t₂ := by
    rw [ht₂def]
    refine lt_min (by linarith [hr.2]) ?_
    have : a * (r - r₁) < ρ / 2 := by linarith
    have h2 : r - r₁ < ρ / (2 * a) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    linarith
  have ht₂1 : t₂ < 1 := lt_of_le_of_lt (ht₂def ▸ min_le_left _ _) (by linarith [hr.2])
  have ht₂ρ : a * (t₂ - r₁) ≤ ρ / 2 := by
    have h1 : t₂ - r₁ ≤ ρ / (2 * a) := by
      have := (ht₂def ▸ min_le_right _ _ : t₂ ≤ r₁ + ρ / (2 * a))
      linarith
    calc a * (t₂ - r₁) ≤ a * (ρ / (2 * a)) := mul_le_mul_of_nonneg_left h1 hapos.le
      _ = ρ / 2 := by field_simp
  set σs : ℝ := a * (r - r₁) with hσsdef
  set s : ℝ := a * (t₂ - r₁) with hsdef
  have hσspos : 0 < σs := mul_pos hapos (by linarith)
  have hσss : σs < s := by
    rw [hσsdef, hsdef]
    exact mul_lt_mul_of_pos_left (by linarith) hapos
  have hsρ : s < ρ := by linarith [hρ]
  have hsseg : (s • ν : 𝔼 n) ∈ segDom (𝔼 n) (geodesic x v r₁) := by
    refine mem_segDom_of_isNormalBall he₁ ?_
    rw [tnorm_unit_smul _ hν (by linarith)]
    exact hsρ
  obtain ⟨t₀, ht₀def⟩ : ∃ t₀ : ℝ, t₀ = (σs + s) / 2 := ⟨_, rfl⟩
  have ht₀ : t₀ ∈ Ioo 0 s := ⟨by rw [ht₀def]; linarith, by rw [ht₀def]; linarith⟩
  have ht₀σ : σs < t₀ := by rw [ht₀def]; linarith
  obtain ⟨hθ, hxq, hsegq, -⟩ := reverse_facts (E := 𝔼 n) hν hsseg ht₀
  have hinjq := injective_dExp_reverse (E := 𝔼 n) hm hν hsseg ht₀
  have hrad := dExp_reverse_radial (n := n) (M := M) (geodesic x v r₁) ν t₀
  set q : M := (geodesicFlow (⟨geodesic x v r₁, ν⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) t₀).1 with hq
  set θ : 𝔼 n := -(geodesicFlow (⟨geodesic x v r₁, ν⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) t₀).2
    with hθdef
  have hqg : q = geodesic x v (r₁ + a⁻¹ * t₀) := hνg t₀
  have hqC : q ∈ C := by
    rw [hqg]
    refine hcC _ ⟨add_nonneg hr₁0.le (mul_nonneg (inv_pos.2 hapos).le ht₀.1.le), ?_⟩
    have : a⁻¹ * t₀ < t₂ - r₁ := by
      have h1 : a⁻¹ * t₀ < a⁻¹ * s := mul_lt_mul_of_pos_left ht₀.2 (inv_pos.2 hapos)
      have h2 : a⁻¹ * s = t₂ - r₁ := by rw [hsdef]; field_simp
      linarith
    linarith
  -- the point `c(r)` on the reversed ray
  have hy₀ : geodesic x v r = expMap (E := 𝔼 n) q ((t₀ - σs) • θ : 𝔼 n) := by
    rw [expMap_smul_eq (E := 𝔼 n) q θ (t₀ - σs)]
    have h1 := geodesic_reverse (⟨geodesic x v r₁, ν⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) t₀ (t₀ - σs)
    have h2 : geodesic q θ (t₀ - σs) = geodesic (geodesic x v r₁) ν σs := by
      refine h1.trans ?_
      congr 1
      ring
    rw [h2, hνg]
    congr 1
    rw [hσsdef]
    field_simp
    ring
  have hinjmid := injective_dExp_of_segDom (E := 𝔼 n) hm hθ hsegq (t := t₀ - σs)
    ⟨by linarith, by linarith⟩
  have ht₀pos : 0 < t₀ := ht₀.1
  set s₀ : ℝ := (t₀ - σs) / t₀ with hs₀def
  have hs₀ : s₀ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (by linarith) ht₀pos, ?_⟩
    rw [hs₀def, div_lt_one ht₀pos]
    linarith
  have hs₀eq : (s₀ • (t₀ • θ) : 𝔼 n) = (t₀ - σs) • θ := by
    rw [smul_smul, hs₀def, div_mul_cancel₀ _ ht₀pos.ne']
  have hφv : φ 0 = expMap (E := 𝔼 n) q (t₀ • θ : 𝔼 n) := hφ0.trans (hw₁x.trans hxq.symm)
  have hR : (dExp q (t₀ • θ : 𝔼 n) (t₀ • θ : 𝔼 n) : 𝔼 n) ∉ Set.range
      (mfderiv 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) φ 0 : (𝔼 j) →L[ℝ] (𝔼 n)) := by
    intro hmem
    have h2 : ((-t₀) • ν : 𝔼 n) = (dExp q (t₀ • θ : 𝔼 n) (t₀ • θ : 𝔼 n) : 𝔼 n) :=
      (neg_smul t₀ ν).trans hrad.symm
    exact hφR (-t₀) (neg_ne_zero.2 ht₀pos.ne') (h2.symm ▸ hmem)
  obtain ⟨Q, hQC, hQ, hyQ⟩ := exists_coneSubmanifold_mid htc hqC hinjq hs₀
    ((congrArg (fun u : 𝔼 n ↦ Injective (dExp q u)) hs₀eq.symm).mp hinjmid) hφs hφv (hφN.mono fun w hw ↦ relInt_subset C hw) hφinj hR
  have hyQ' : geodesic x v r ∈ Q := by
    rw [hy₀, ← hs₀eq]; exact hyQ
  exact subset_relInt_of_isEmbeddedSubmanifold hQC (by rw [hj]; exact hQ) hyQ'

/-- **Lemma 13.7 (4).** If `c = geodesic x v` has `c(0) = x ∈ ri C` and `c(1) ∈ C`, then
`c(t) ∈ ri C` for `t ∈ [0, 1)`. -/
theorem geodesic_mem_relInt (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) {x : M} {v : TangentSpace 𝓘(ℝ, 𝔼 n) x}
    (hx : x ∈ relInt (n := n) C) (h1 : geodesic x v 1 ∈ C) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    geodesic x v t ∈ relInt (n := n) C := by
  by_contra hcon
  have hcc := continuous_geodesic_curve (n := n) x v
  have hcC : ∀ t ∈ Icc (0 : ℝ) 1, geodesic x v t ∈ C := fun t ht ↦
    htc x v (relInt_subset C hx) (mem_geodesicDomain_univ (E := 𝔼 n) x v 1) h1 t ht
  set T : Set ℝ := {τ | τ ∈ Ico (0 : ℝ) 1 ∧ geodesic x v τ ∉ relInt (n := n) C} with hT
  have hTne : T.Nonempty := ⟨t, ht, hcon⟩
  have hTbdd : BddBelow T := ⟨0, fun τ hτ ↦ hτ.1.1⟩
  set r : ℝ := sInf T with hrdef
  have hrt : r ≤ t := csInf_le hTbdd ⟨ht, hcon⟩
  have hr0 : 0 ≤ r := le_csInf hTne fun τ hτ ↦ hτ.1.1
  have hr1 : r < 1 := hrt.trans_lt ht.2
  have hlt : ∀ s ∈ Ico (0 : ℝ) r, geodesic x v s ∈ relInt (n := n) C := by
    intro s hs
    by_contra hs'
    have : r ≤ s := csInf_le hTbdd ⟨⟨hs.1, hs.2.trans hr1⟩, hs'⟩
    linarith [hs.2]
  have hrN : geodesic x v r ∈ relInt (n := n) C := by
    rcases hr0.eq_or_lt with h | h
    · rw [← h, geodesic_zero]; exact hx
    · exact geodesic_mem_relInt_of_forall_lt hne htc hcpt hx h1 ⟨h, hr1⟩ hlt
  obtain ⟨U, hU, hrU, hUeq⟩ := exists_relInt_inter_eq hne htc hcpt _ hrN
  have hev : ∀ᶠ τ in 𝓝 r, geodesic x v τ ∈ U :=
    hcc.continuousAt.eventually_mem (hU.mem_nhds hrU)
  obtain ⟨η, hη, hηU⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨τ, hτT, hτlt⟩ := exists_lt_of_csInf_lt hTne (show sInf T < r + η by linarith)
  have hτr : r ≤ τ := csInf_le hTbdd hτT
  have hτU := hηU (show dist τ r < η by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hτC : geodesic x v τ ∈ C := hcC τ ⟨hτT.1.1, hτT.1.2.le⟩
  apply hτT.2
  have : geodesic x v τ ∈ C ∩ U := ⟨hτC, hτU⟩
  rw [← hUeq] at this
  exact this.1

end RicciGeometry
