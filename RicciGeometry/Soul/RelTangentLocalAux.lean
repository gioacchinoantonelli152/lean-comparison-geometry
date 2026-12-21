module

public import RicciGeometry.Soul.RelTangentDef
public import RicciGeometry.Soul.TotallyGeodesicAux
public import RicciGeometry.Soul.ConeMapEmbedAux
public import IntermediateCurvature.Analysis.LaplacianComparison
public import IntermediateCurvature.Geometry.SegmentDomain
public import IntermediateCurvature.Geometry.ConjugateSymm

/-!
# Local picture of `C` near a point: auxiliary lemmas

Lecture notes, Lemma 13.7, items 6-8 (pp. 74-77): `E_p := T_pW` for `W = exp_a(T_aN) ∩ U`.

* `mem_range_mfderiv_of_eventually_mem` -- a smooth curve `t ↦ exp_p(tu)` that lies in a local
  parametrization `φ(W)` for small `t ≥ 0` (with `p = φ w₀`) has `u ∈ range Dφ(w₀)`;
* `mem_submanifoldTangent_of_expMap_mem` -- if `a ∈ N` and `exp_a u ∈ C`, then `u ∈ T_aN`
  (item 4 and the previous lemma);
* `exists_dExp_injective_of_mem_relBd` -- every `p ∈ bd C` is `exp_a u` with `a ∈ N` and `D exp_a(u)`
  injective (`a` the midpoint of a minimizing segment from `p` to a point of `N`; reversal trick).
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
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

/-- **A one-sided curve `t ↦ exp_p(tu)` inside a local parametrization is tangent to it.** If
`φ` parametrizes `N` near `p = φ w₀` and `exp_p(tu) ∈ φ(W)` for all small `t ≥ 0`, then
`u ∈ range Dφ(w₀)`. -/
theorem mem_range_mfderiv_of_eventually_mem {N U₁ : Set M} {k : ℕ} {W : Set (𝔼 k)}
    {φ : (𝔼 k) → M} (hl : IsLocalParam (n := n) k N U₁ W φ) {w₀ : 𝔼 k} (hw₀ : w₀ ∈ W)
    {u : 𝔼 n}
    (hev : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∃ w ∈ W, φ w = expMap (E := 𝔼 n) (φ w₀) (t • u : 𝔼 n)) :
    u ∈ Set.range (mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ w₀ : (𝔼 k) →L[ℝ] (𝔼 n)) := by
  obtain ⟨-, hW, hφ, hinj, -, -⟩ := id hl
  set p : M := φ w₀ with hp
  have hφat : ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ φ w₀ := hφ.contMDiffAt (hW.mem_nhds hw₀)
  obtain ⟨hΦc, hΦd⟩ := hasFDerivAt_extChartAt_comp (n := n) hφat
  set e : M → 𝔼 n := ⇑(extChartAt 𝓘(ℝ, 𝔼 n) p) with he
  set D : (𝔼 k) →L[ℝ] (𝔼 n) := (mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ w₀ : (𝔼 k) →L[ℝ] (𝔼 n)) with hD
  obtain ⟨P, hP⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    (f := D) (hinj w₀ hw₀)
  set h : (𝔼 k) → (𝔼 k) := fun w ↦ P (e (φ w)) with hh
  have hhc : ContDiffAt ℝ ∞ h w₀ := P.contDiff.contDiffAt.comp w₀ hΦc
  have hhd : HasFDerivAt h (P.comp D) w₀ := P.hasFDerivAt.comp w₀ hΦd
  have hPD : P.comp D = ((ContinuousLinearEquiv.refl ℝ (𝔼 k) : (𝔼 k) ≃L[ℝ] (𝔼 k)) :
      (𝔼 k) →L[ℝ] (𝔼 k)) := ContinuousLinearMap.ext hP
  rw [hPD] at hhd
  let R := hhc.toOpenPartialHomeomorph h hhd (by simp)
  have hw₀R : w₀ ∈ R.source := hhc.mem_toOpenPartialHomeomorph_source hhd (by simp)
  have hRh : ∀ w, R w = h w := fun _ ↦ rfl
  -- the open set of `M` cutting out `R.source`
  obtain ⟨O, hO, hOW⟩ := exists_isOpen_of_isLocalParam hl R.open_source
  have hpO : p ∈ O := (hOW w₀ hw₀).2 hw₀R
  -- the segment
  set c : ℝ → M := fun t ↦ expMap (E := 𝔼 n) p (t • u : 𝔼 n) with hc
  have hc0 : c 0 = p := by simp only [hc, zero_smul]; exact expMap_zero p
  have hccont : Continuous c :=
    (continuous_expMap_fiber (E := 𝔼 n) p).comp (continuous_id.smul continuous_const)
  have hcO : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ O := hccont.continuousAt.eventually_mem (by
    rw [hc0]; exact hO.mem_nhds hpO)
  have hcOW : ∀ᶠ t in 𝓝[≥] (0 : ℝ), c t ∈ O := hcO.filter_mono nhdsWithin_le_nhds
  have hev' : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∃ w ∈ R.source, φ w = c t := by
    filter_upwards [hev, hcOW] with t ⟨w, hwW, hw⟩ htO
    exact ⟨w, (hOW w hwW).1 (hw ▸ htO), hw⟩
  -- the curves `γ` and `Γ`
  set γ : ℝ → 𝔼 n := fun t ↦ e (c t) with hγ
  set Γ : ℝ → 𝔼 n := fun t ↦ e (φ (R.symm (P (γ t)))) with hΓ
  have hγ0 : γ 0 = e p := by simp only [hγ, hc0]
  have hγd : HasDerivAt γ u 0 := by
    have h0 : HasDerivAt (fun t : ℝ ↦ t • u) u 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const u
    have hl : HasFDerivAt (expChart (E := 𝔼 n) p) (ContinuousLinearMap.id ℝ (𝔼 n))
        ((fun t : ℝ ↦ t • u) 0) := by
      simpa using hasFDerivAt_expChart_zero (E := 𝔼 n) p
    have h4 := hl.comp_hasDerivAt (0 : ℝ) h0
    exact h4
  have hagen : P (γ 0) = R w₀ := by
    rw [hγ0, hRh]
  have haT : P (γ 0) ∈ R.target := hagen ▸ R.map_source hw₀R
  have hsymm0 : R.symm (P (γ 0)) = w₀ := by rw [hagen]; exact R.left_inv hw₀R
  have hRd : HasFDerivAt R ((ContinuousLinearEquiv.refl ℝ (𝔼 k) : (𝔼 k) ≃L[ℝ] (𝔼 k)) :
      (𝔼 k) →L[ℝ] (𝔼 k)) (R.symm (P (γ 0))) := by rw [hsymm0]; exact hhd
  have hRs := R.hasFDerivAt_symm haT hRd
  have h1 : HasDerivAt (fun t ↦ P (γ t)) (P u) 0 := P.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγd
  have h2 : HasDerivAt (fun t ↦ R.symm (P (γ t))) (P u) 0 := by
    have h2' := hRs.comp_hasDerivAt (0 : ℝ) h1
    exact h2'
  have hΦd' : HasFDerivAt (fun w ↦ e (φ w)) D (R.symm (P (γ 0))) := by
    rw [hsymm0]; exact hΦd
  have h3 : HasDerivAt Γ (D (P u)) 0 := by
    have h3' := hΦd'.comp_hasDerivAt (0 : ℝ) h2
    exact h3'
  -- agreement on `[0, δ)`
  have hΓγ : ∀ᶠ t in 𝓝[≥] (0 : ℝ), γ t = Γ t := by
    filter_upwards [hev'] with t ⟨w, hwR, hw⟩
    have : R.symm (P (γ t)) = w := by
      have h4 : P (γ t) = R w := by rw [hRh]; simp only [hh, hγ, hw]
      rw [h4]; exact R.left_inv hwR
    show e (c t) = e (φ (R.symm (P (γ t))))
    rw [this, hw]
  have hΓγ0 : γ 0 = Γ 0 := hΓγ.self_of_nhdsWithin (Set.mem_Ici.2 le_rfl)
  have h5 : HasDerivWithinAt γ (D (P u)) (Ici (0 : ℝ)) 0 :=
    h3.hasDerivWithinAt.congr_of_eventuallyEq hΓγ hΓγ0
  have h6 := UniqueDiffWithinAt.eq_deriv (Ici (0 : ℝ)) (uniqueDiffWithinAt_Ici 0) hγd.hasDerivWithinAt h5
  exact ⟨P u, h6.symm⟩


variable [ConnectedSpace M] {C : Set M}

/-- **If `a ∈ ri C` and `exp_a u ∈ C`, then `u ∈ T_a(ri C)`.** The segment `s ↦ exp_a(su)`,
`0 ≤ s < 1`, lies in `ri C` (Lemma 13.7 (4)), hence is tangent to it at `a`. -/
theorem mem_submanifoldTangent_of_expMap_mem (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) {a : M} (ha : a ∈ relInt (n := n) C) {u : 𝔼 n}
    (hu : expMap (E := 𝔼 n) a u ∈ C) :
    u ∈ submanifoldTangent (n := n) (setDim (n := n) C) (relInt (n := n) C) a := by
  obtain ⟨U₁, W, φ, hl, haU₁⟩ := isEmbeddedSubmanifold_relInt hne htc hcpt a ha
  have hmem : a ∈ φ '' W := by
    have := hl.2.2.2.2.1
    exact this ▸ ⟨ha, haU₁⟩
  obtain ⟨w₀, hw₀, rfl⟩ := hmem
  have h1 : geodesic (φ w₀) u 1 ∈ C := by
    rw [← expMap_smul_eq, one_smul]; exact hu
  have hccont : Continuous fun t : ℝ ↦ expMap (E := 𝔼 n) (φ w₀) (t • u : 𝔼 n) :=
    (continuous_expMap_fiber (E := 𝔼 n) (φ w₀)).comp (continuous_id.smul continuous_const)
  have hU₁ev : ∀ᶠ t in 𝓝 (0 : ℝ), expMap (E := 𝔼 n) (φ w₀) (t • u : 𝔼 n) ∈ U₁ :=
    hccont.continuousAt.eventually_mem (by
      show U₁ ∈ 𝓝 (expMap (E := 𝔼 n) (φ w₀) ((0 : ℝ) • u : 𝔼 n))
      have h0 : expMap (E := 𝔼 n) (φ w₀) ((0 : ℝ) • u : 𝔼 n) = φ w₀ := by
        simp only [zero_smul]; exact expMap_zero _
      rw [h0]
      exact hl.1.mem_nhds haU₁)
  have hev : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∃ w ∈ W, φ w = expMap (E := 𝔼 n) (φ w₀) (t • u : 𝔼 n) := by
    filter_upwards [Ico_mem_nhdsGE (zero_lt_one' ℝ), hU₁ev.filter_mono nhdsWithin_le_nhds]
      with t ht htU
    have hN : expMap (E := 𝔼 n) (φ w₀) (t • u : 𝔼 n) ∈ relInt (n := n) C := by
      rw [expMap_smul_eq]
      exact geodesic_mem_relInt hne htc hcpt ha h1 ht
    have : expMap (E := 𝔼 n) (φ w₀) (t • u : 𝔼 n) ∈ φ '' W := by
      rw [hl.2.2.2.2.1]; exact ⟨hN, htU⟩
    obtain ⟨w, hwW, hw⟩ := this
    exact ⟨w, hwW, hw⟩
  rw [submanifoldTangent_eq_range hl hw₀]
  exact mem_range_mfderiv_of_eventually_mem hl hw₀ hev

/-- **Every point of `bd C` is `exp_a u` with `a ∈ ri C` and `D exp_a(u)` injective.** Take a
minimizing segment from `p` to a point `y ∈ ri C`, and `a` its midpoint: `a ∈ ri C` by item 4, and
`D exp_a` is injective at the reversed half-segment (non-conjugacy at the far end). -/
theorem exists_dExp_injective_of_mem_relBd (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) {p : M} (hp : p ∈ relBd (n := n) C) :
    ∃ a ∈ relInt (n := n) C, ∃ u : 𝔼 n, expMap (E := 𝔼 n) a u = p ∧
      Injective (dExp (E := 𝔼 n) a u) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    have hk : setDim (n := 0) C = 0 := Nat.le_zero.1 (setDim_le (n := 0) C)
    exact hp.2 (subset_relInt_of_isEmbeddedSubmanifold (singleton_subset_iff.2 hp.1)
      (by rw [hk]; exact isEmbeddedSubmanifold_singleton _) (mem_singleton p))
  obtain ⟨y, hy⟩ := relInt_nonempty (n := n) hne
  have hyC : y ∈ C := relInt_subset C hy
  have hpy : p ≠ y := fun h ↦ hp.2 (h ▸ hy)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Module.finrank ℝ (𝔼 n) = m + 1 :=
    ⟨n - 1, by rw [finrank_euclideanSpace_fin]; omega⟩
  obtain ⟨v, hvseg, hexp⟩ := exists_mem_segDom_expMap_eq (E := 𝔼 n) p y
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hpy ((expMap_zero (E := 𝔼 n) p).symm.trans hexp)
  set s : ℝ := @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ v with hs
  have hspos : 0 < s := lt_of_le_of_ne (tnorm_nonneg p v)
    (Ne.symm ((tnorm_eq_zero p).not.mpr hv0))
  set ν : 𝔼 n := s⁻¹ • v with hνdef
  have hν : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ ν = 1 := by
    rw [hνdef, tnorm_smul, abs_of_pos (inv_pos.mpr hspos), ← hs, inv_mul_cancel₀ hspos.ne']
  have hsν : (s • ν : 𝔼 n) = v := by
    rw [hνdef, smul_smul, mul_inv_cancel₀ hspos.ne', one_smul]
  have hsegν : (s • ν : 𝔼 n) ∈ segDom (𝔼 n) p := hsν ▸ hvseg
  have ht₀ : s / 2 ∈ Ioo 0 s := ⟨by linarith, by linarith⟩
  obtain ⟨-, hxq, -, -⟩ := reverse_facts (E := 𝔼 n) hν hsegν ht₀
  have hinjq := injective_dExp_reverse (E := 𝔼 n) hm hν hsegν ht₀
  set q : M := (geodesicFlow (⟨p, ν⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) (s / 2)).1 with hq
  set θ : 𝔼 n := -(geodesicFlow (⟨p, ν⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) (s / 2)).2 with hθdef
  have hqexp : q = expMap (E := 𝔼 n) p ((s / 2) • ν : 𝔼 n) := (expMap_smul_eq p ν (s / 2)).symm
  have h1 : geodesic p v 1 = y := by
    rw [← expMap_smul_eq, one_smul]; exact hexp
  have hqN : q ∈ relInt (n := n) C := by
    have hq' : q = geodesic p v (s / 2 / s) := by
      rw [hqexp, show ((s / 2) • ν : 𝔼 n) = ((s / 2 / s) • v : 𝔼 n) by
        rw [hνdef, smul_smul, ← div_eq_mul_inv], expMap_smul_eq]
    rcases geodesic_relInt_dichotomy hne htc hcpt (v := v) hp.1 (by rw [h1]; exact hyC) with hd | hd
    · rw [hq']
      exact hd _ ⟨by positivity, by rw [div_lt_one hspos]; linarith⟩
    · exfalso
      have := hd 1 ⟨zero_le_one, le_rfl⟩
      rw [h1] at this
      exact this.2 hy
  exact ⟨q, hqN, (s / 2) • θ, hxq, hinjq⟩

end RicciGeometry
