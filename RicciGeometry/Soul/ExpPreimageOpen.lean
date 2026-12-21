module

public import RicciGeometry.Soul.ExpPreimageLocal

/-!
# Lemma 13.7, p. 77: `exp_p⁻¹(ri C)` is open in `E_p`

Lecture notes, Lemma 13.7, p. 77 ("`exp_p⁻¹(N)` is open in `T_cP`", read `T_pC = E_p`).

* `exists_exit_time` -- if `exp_p(δ w) ∈ ri C` but `exp_p w ∉ ri C`, the ray `t ↦ exp_p(t w)` meets
  `bd C` at some time `τ ∈ [δ, 1]` (the supremum of the times it stays in `ri C`; continuation
  `exists_ray_mem_relInt_continue`);
* `isOpen_expMap_preimage_relInt` -- for `p ∈ C`, `{v ∈ E_p | exp_p v ∈ ri C}` is open in `E_p`.

Proof of the openness. By `exists_isOpen_localExpPreimage` there is a neighbourhood `P` of `0` with
`{v ∈ E_p | v ∈ P ∧ exp_p v ∈ ri C}` open in `E_p`. For `v` with `exp_p v ∈ ri C`, pick `δ ∈ (0, 1]`
with `δ v ∈ P`; then `δ v' ∈ P ∩ exp_p⁻¹(ri C)` for `v'` near `v`. If `v_j → v` had
`exp_p v_j ∉ ri C`, the exit times `τ_j ∈ [δ, 1]` give points of the closed set `bd C` converging to
`exp_p(τ v) ∈ ri C` (item 4, `expMap_smul_mem_relInt_of_mem`): a contradiction.

This does not use a "uniform totally geodesic on compact segments" statement: the sup argument needs
only item 3 pointwise (inside `exists_ray_mem_relInt_continue`).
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
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] {C : Set M}

/-- **Exit time of a ray from `ri C`.** If `p ∈ C`, `exp_p(δ w) ∈ ri C` (`0 < δ ≤ 1`) and
`exp_p w ∉ ri C`, then `exp_p(τ w) ∈ bd C` for some `τ ∈ [δ, 1]`. -/
theorem exists_exit_time (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) {p : M} (hp : p ∈ C) {w : 𝔼 n} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδN : expMap (E := 𝔼 n) p (δ • w : 𝔼 n) ∈ relInt (n := n) C)
    (h1 : expMap (E := 𝔼 n) p w ∉ relInt (n := n) C) :
    ∃ τ : ℝ, τ ∈ Icc δ 1 ∧ expMap (E := 𝔼 n) p (τ • w : 𝔼 n) ∈ relBd (n := n) C := by
  set N := relInt (n := n) C with hN
  set T : Set ℝ := {t | t ∈ Ioc (0 : ℝ) 1 ∧ expMap (E := 𝔼 n) p (t • w : 𝔼 n) ∈ N} with hT
  have hdown : ∀ t ∈ T, ∀ s ∈ Ioc (0 : ℝ) t, s ∈ T := by
    intro t ht s hs
    have htpos : 0 < t := ht.1.1
    have hts : s / t ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hs.1 htpos, (div_le_one htpos).2 hs.2⟩
    refine ⟨⟨hs.1, hs.2.trans ht.1.2⟩, ?_⟩
    have := expMap_smul_mem_relInt_of_mem hne htc hcpt hp (v := (t • w : 𝔼 n)) ht.2 hts
    rwa [smul_smul, div_mul_cancel₀ _ htpos.ne'] at this
  have hδT : δ ∈ T := ⟨⟨hδ0, hδ1⟩, hδN⟩
  have hbdd : BddAbove T := ⟨1, fun t ht ↦ ht.1.2⟩
  set τ : ℝ := sSup T with hτ
  have hδτ : δ ≤ τ := le_csSup hbdd hδT
  have hτ1 : τ ≤ 1 := csSup_le ⟨δ, hδT⟩ fun t ht ↦ ht.1.2
  have hτpos : 0 < τ := lt_of_lt_of_le hδ0 hδτ
  have hbelow : ∀ s ∈ Ioo (0 : ℝ) τ, s ∈ T := by
    intro s hs
    obtain ⟨t, ht, hst⟩ := exists_lt_of_lt_csSup ⟨δ, hδT⟩ hs.2
    exact hdown t ht s ⟨hs.1, hst.le⟩
  have hτnot : τ ∉ T := by
    intro hτT
    have hτ1' : τ < 1 := by
      refine lt_of_le_of_ne hτ1 fun h ↦ h1 ?_
      have := hτT.2
      rwa [h, one_smul] at this
    have hall : ∀ t ∈ Ioc (τ - τ) τ, expMap (E := 𝔼 n) p (t • w : 𝔼 n) ∈ N := by
      intro t ht
      rw [sub_self] at ht
      rcases ht.2.eq_or_lt with h | h
      · rw [h]; exact hτT.2
      · exact (hbelow t ⟨ht.1, h⟩).2
    obtain ⟨ε, hε, hεN⟩ := exists_ray_mem_relInt_continue hne htc hcpt hτpos hall
    set t : ℝ := min (τ + ε / 2) 1 with ht
    have htτ : τ < t := lt_min (by linarith) hτ1'
    have htT : t ∈ T := ⟨⟨by linarith, min_le_right _ _⟩,
      hεN t ⟨htτ, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩⟩
    exact absurd (le_csSup hbdd htT) (not_le.2 htτ)
  have hτnotN : expMap (E := 𝔼 n) p (τ • w : 𝔼 n) ∉ N := fun h ↦ hτnot ⟨⟨hτpos, hτ1⟩, h⟩
  have hcont : Continuous fun t : ℝ ↦ expMap (E := 𝔼 n) p (t • w : 𝔼 n) :=
    (continuous_expMap_fiber (E := 𝔼 n) p).comp (continuous_id.smul continuous_const)
  have hcl : expMap (E := 𝔼 n) p (τ • w : 𝔼 n) ∈ closure N := by
    refine map_mem_closure (f := fun t : ℝ ↦ expMap (E := 𝔼 n) p (t • w : 𝔼 n)) (s := Ioo (0 : ℝ) τ) hcont ?_ fun s hs ↦ (hbelow s hs).2
    rw [closure_Ioo hτpos.ne]
    exact ⟨hτpos.le, le_rfl⟩
  have hC : expMap (E := 𝔼 n) p (τ • w : 𝔼 n) ∈ C :=
    closure_minimal (relInt_subset (n := n) C) hcpt.isClosed hcl
  exact ⟨τ, ⟨hδτ, hτ1⟩, hC, hτnotN⟩

/-- **Exercise on p. 77.** For `p ∈ C`, `{v ∈ E_p | exp_p v ∈ ri C}` is open in `E_p`. -/
theorem isOpen_expMap_preimage_relInt (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) {p : M} (hp : p ∈ C) :
    IsOpen {v : relTangent (n := n) C p |
      expMap (E := 𝔼 n) p ((v : 𝔼 n) : TangentSpace 𝓘(ℝ, 𝔼 n) p) ∈ relInt (n := n) C} := by
  obtain ⟨P, hPo, h0P, hPopen⟩ := exists_isOpen_localExpPreimage hne htc hcpt hp
  set N := relInt (n := n) C with hN
  set E : Submodule ℝ (𝔼 n) := relTangent (n := n) C p with hE
  set S : Set E := {v | (v : 𝔼 n) ∈ P ∧ expMap (E := 𝔼 n) p (v : 𝔼 n) ∈ N} with hS
  set O : Set E := {v | expMap (E := 𝔼 n) p ((v : 𝔼 n) : TangentSpace 𝓘(ℝ, 𝔼 n) p) ∈ N} with hO
  rw [isOpen_iff_mem_nhds]
  intro v hv
  have hv' : expMap (E := 𝔼 n) p (v : 𝔼 n) ∈ N := hv
  -- a small scale `δ`
  have hδev : ∀ᶠ t in 𝓝 (0 : ℝ), t • (v : 𝔼 n) ∈ P :=
    (continuous_id.smul continuous_const : Continuous fun t : ℝ ↦ t • (v : 𝔼 n)).continuousAt.eventually_mem
      (by simpa using hPo.mem_nhds h0P)
  obtain ⟨δ, ⟨hδev', hδ⟩⟩ := ((hδev.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have hδ0 : 0 < δ := hδ.1
  have hδ1 : δ ≤ 1 := hδ.2.le
  have hδN : expMap (E := 𝔼 n) p (δ • (v : 𝔼 n) : 𝔼 n) ∈ N :=
    expMap_smul_mem_relInt_of_mem hne htc hcpt hp (v := (v : 𝔼 n)) hv' ⟨hδ0, hδ1⟩
  have hδS : δ • v ∈ S := ⟨hδev', hδN⟩
  have hW1 : ∀ᶠ v' in 𝓝 v, δ • v' ∈ S :=
    (continuous_id.const_smul δ : Continuous fun v' : E ↦ δ • v').continuousAt.eventually_mem
      (hPopen.mem_nhds hδS)
  have key : ∀ᶠ v' in 𝓝 v, v' ∈ O := by
    by_contra hcon
    have hfreq : ∃ᶠ v' in 𝓝 v, v' ∉ O := Filter.not_eventually.1 hcon
    have hfreq2 : ∃ᶠ v' in 𝓝 v, v' ∉ O ∧ δ • v' ∈ S := hfreq.and_eventually hW1
    have hmem : v ∈ closure {v' : E | v' ∉ O ∧ δ • v' ∈ S} := mem_closure_iff_frequently.2 hfreq2
    obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.1 hmem
    have hex : ∀ j, ∃ τ : ℝ, τ ∈ Icc δ 1 ∧
        expMap (E := 𝔼 n) p (τ • (u j : 𝔼 n) : 𝔼 n) ∈ relBd (n := n) C := fun j ↦
      exists_exit_time hne htc hcpt hp hδ0 hδ1 (hu j).2.2 (hu j).1
    choose τ hτ hτB using hex
    obtain ⟨τs, hτs, φ, hφ, hφt⟩ := isCompact_Icc.tendsto_subseq hτ
    have hz : Tendsto (fun j ↦ expMap (E := 𝔼 n) p (τ (φ j) • (u (φ j) : 𝔼 n) : 𝔼 n)) atTop
        (𝓝 (expMap (E := 𝔼 n) p (τs • (v : 𝔼 n) : 𝔼 n))) := by
      have h1 : Tendsto (fun j ↦ (u (φ j) : 𝔼 n)) atTop (𝓝 (v : 𝔼 n)) :=
        (continuous_subtype_val.tendsto v).comp (hut.comp hφ.tendsto_atTop)
      exact ((continuous_expMap_fiber (E := 𝔼 n) p).tendsto _).comp (hφt.smul h1)
    have hcl := isClosed_relBd hne htc hcpt
    have hmemB : expMap (E := 𝔼 n) p (τs • (v : 𝔼 n) : 𝔼 n) ∈ relBd (n := n) C :=
      hcl.mem_of_tendsto hz (Filter.Eventually.of_forall fun j ↦ hτB (φ j))
    have hτs0 : 0 < τs := lt_of_lt_of_le hδ0 hτs.1
    exact hmemB.2 (expMap_smul_mem_relInt_of_mem hne htc hcpt hp (v := (v : 𝔼 n)) hv'
      ⟨hτs0, hτs.2⟩)
  exact key

end RicciGeometry
