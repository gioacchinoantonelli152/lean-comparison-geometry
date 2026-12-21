module

public import RicciGeometry.Soul.RelIntBasic
public import RicciGeometry.Soul.LocalAgreement
public import RicciGeometry.Soul.SubmanifoldOpen
public import RicciGeometry.Manifold.HopfRinowNotes

/-!
# Supporting facts for Lemma 13.8 (dimension reduction)

Lecture notes, Lecture 13, Lemma 13.8 (p. 77).

* `distRelBd`, `IsConcaveOnSet`, `relBdSuperlevel` -- `ρ_C = d(·, bd C)`, concavity on a set along
  geodesic segments with endpoints in the set, and `C^t = {x ∈ C | t ≤ ρ_C x}`;
* `DistBdConcaveFacts` -- the concavity of `ρ_C` on `C` (Lemma 13.7, last item), as a named
  proposition used by the conditional helper theorems of `DimensionReduction` and `SoulExists`;
* continuity and positivity of `ρ_C`;
* `exists_mem_relInt_inter_lt` -- the printed observation `(*)` of p. 78: arbitrarily near a point
  `x ∈ ri C`, there are points `y ∈ ri C` with `ρ_C y < ρ_C x`;
* `isEmbeddedSubmanifold_inter_isOpen` -- an open part of an embedded submanifold is embedded.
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

/-- `ρ_C(x) = d(x, bd C)`. -/
def distRelBd (C : Set M) (x : M) : ℝ := (Metric.infEDist x (relBd (n := n) C)).toReal

/-- Concave on a set: along every geodesic segment with endpoints in the set. -/
def IsConcaveOnSet (C : Set M) (f : M → ℝ) : Prop :=
  ∀ (x : M) (v : TangentSpace 𝓘(ℝ, 𝔼 n) x), x ∈ C → geodesic x v 1 ∈ C →
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun s ↦ f (geodesic x v s))

/-- `C^t` (Lemma 13.8). -/
def relBdSuperlevel (C : Set M) (t : ℝ) : Set M := {x | x ∈ C ∧ t ≤ distRelBd (n := n) C x}

/-- The concavity of `ρ_C = d(·, bd C)` on `C` (Lemma 13.7, last item). It enters the helper
theorems of Lemma 13.8 and Thm 13.1 as a hypothesis, discharged by `isConcaveOnSet_distRelBd`. -/
def DistBdConcaveFacts (C : Set M) : Prop := IsConcaveOnSet (n := n) C (distRelBd (n := n) C)

section Complete

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

variable {C : Set M}

include n in
theorem edist_ne_top_soul (x y : M) : edist x y ≠ ⊤ := by
  obtain ⟨u, -, h, -⟩ := exists_expMap_eq_edist_of_completeSpace (E := 𝔼 n) x y
  rw [h]
  exact ENNReal.ofReal_ne_top

theorem infEDist_relBd_ne_top (hbd : (relBd (n := n) C).Nonempty) (x : M) :
    Metric.infEDist x (relBd (n := n) C) ≠ ⊤ := by
  obtain ⟨b, hb⟩ := hbd
  exact ne_top_of_le_ne_top (edist_ne_top_soul (n := n) x b) (Metric.infEDist_le_edist_of_mem hb)

theorem continuous_distRelBd (hbd : (relBd (n := n) C).Nonempty) :
    Continuous (distRelBd (n := n) C) :=
  ENNReal.continuousOn_toReal.comp_continuous Metric.continuous_infEDist
    fun x ↦ infEDist_relBd_ne_top hbd x

theorem distRelBd_nonneg (x : M) : 0 ≤ distRelBd (n := n) C x := ENNReal.toReal_nonneg

theorem distRelBd_pos (hbd : (relBd (n := n) C).Nonempty) (hBcl : IsClosed (relBd (n := n) C))
    {x : M} (hx : x ∈ relInt (n := n) C) : 0 < distRelBd (n := n) C x := by
  have hne : Metric.infEDist x (relBd (n := n) C) ≠ 0 := by
    intro h
    have h1 : x ∈ closure (relBd (n := n) C) := Metric.mem_closure_iff_infEDist_zero.2 h
    rw [hBcl.closure_eq] at h1
    exact h1.2 hx
  exact ENNReal.toReal_pos hne (infEDist_relBd_ne_top hbd x)

theorem distRelBd_eq_zero_of_mem_relBd {x : M} (hx : x ∈ relBd (n := n) C) :
    distRelBd (n := n) C x = 0 := by
  simp [distRelBd, Metric.infEDist_zero_of_mem hx]

theorem distRelBd_le_toReal_edist {x p : M} (hp : p ∈ relBd (n := n) C) :
    distRelBd (n := n) C x ≤ (edist x p).toReal :=
  ENNReal.toReal_mono (edist_ne_top_soul (n := n) x p) (Metric.infEDist_le_edist_of_mem hp)

/-- **The observation `(*)` of p. 78.** For `x ∈ ri C` and a neighbourhood `U` of `x`, there is
`y ∈ ri C ∩ U` with `ρ_C y < ρ_C x`: take the geodesic from a closest point of `bd C` to `x`. -/
theorem exists_mem_relInt_inter_lt (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) (hbd : (relBd (n := n) C).Nonempty) {x : M}
    (hx : x ∈ relInt (n := n) C) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ y ∈ relInt (n := n) C ∩ U, distRelBd (n := n) C y < distRelBd (n := n) C x := by
  have hBcl := isClosed_relBd hne htc hcpt
  have hBcpt : IsCompact (relBd (n := n) C) := hcpt.of_isClosed_subset hBcl (relBd_subset C)
  obtain ⟨p, hpB, hpx⟩ := hBcpt.exists_infEDist_eq_edist hbd x
  obtain ⟨u, hux, hud, hseg⟩ := exists_expMap_eq_edist_of_completeSpace (E := 𝔼 n) p x
  have hρx : distRelBd (n := n) C x = @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u := by
    rw [distRelBd, hpx, edist_comm, hud]
    exact ENNReal.toReal_ofReal (@norm_nonneg (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u)
  have hpos := distRelBd_pos hbd hBcl hx
  have hg1 : geodesic p u 1 = x := by
    rw [← expMap_smul_eq (E := 𝔼 n) p u 1, one_smul]
    exact hux
  have hpC : p ∈ C := relBd_subset C hpB
  have hint : ∀ t ∈ Ioo (0 : ℝ) 1, geodesic p u t ∈ relInt (n := n) C := by
    rcases geodesic_relInt_dichotomy hne htc hcpt (v := u) hpC
      (by rw [hg1]; exact relInt_subset C hx) with h | h
    · exact h
    · exfalso
      have := h 1 ⟨zero_le_one, le_rfl⟩
      rw [hg1] at this
      exact this.2 hx
  have hcont : Tendsto (geodesic p u) (𝓝 (1 : ℝ)) (𝓝 x) := by
    have := (continuous_geodesic_curve (n := n) p u).continuousAt (x := (1 : ℝ)).tendsto
    rwa [hg1] at this
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), geodesic p u t ∈ U ∧ t ∈ Ioo (0 : ℝ) 1 :=
    (((hcont.mono_left nhdsWithin_le_nhds).eventually hU).and (Ioo_mem_nhdsLT (by norm_num)))
  obtain ⟨t, htU, ht⟩ := hev.exists
  refine ⟨geodesic p u t, ⟨hint t ht, htU⟩, ?_⟩
  have h1 := distRelBd_le_toReal_edist (n := n) (C := C) (x := geodesic p u t) hpB
  have h2 := hseg t ⟨ht.1.le, ht.2.le⟩
  rw [expMap_smul_eq (E := 𝔼 n) p u t] at h2
  rw [edist_comm, h2, ENNReal.toReal_ofReal (mul_nonneg ht.1.le
    (@norm_nonneg (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u))] at h1
  rw [hρx] at hpos ⊢
  nlinarith [ht.2]

/-- An open part of an embedded `k`-submanifold is an embedded `k`-submanifold. -/
theorem isEmbeddedSubmanifold_inter_isOpen {k : ℕ} {N : Set M}
    (h : IsEmbeddedSubmanifold (n := n) k N) {V : Set M} (hV : IsOpen V) :
    IsEmbeddedSubmanifold (n := n) k (N ∩ V) := by
  rintro p ⟨hpN, hpV⟩
  obtain ⟨U, W, φ, ⟨hU, hW, hφ, hinj, himg, hemb⟩, hpU⟩ := h p hpN
  have hW' : IsOpen (W ∩ φ ⁻¹' V) := hφ.continuousOn.isOpen_inter_preimage hW hV
  refine ⟨U ∩ V, W ∩ φ ⁻¹' V, φ, ⟨hU.inter hV, hW', hφ.mono inter_subset_left,
    fun w hw ↦ hinj w hw.1, ?_, ?_⟩, ⟨hpU, hpV⟩⟩
  · ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      have : φ w ∈ N ∩ U := himg ▸ mem_image_of_mem φ hw.1
      exact ⟨⟨this.1, hw.2⟩, this.2, hw.2⟩
    · rintro ⟨⟨hyN, hyV⟩, hyU, -⟩
      have : y ∈ φ '' W := himg ▸ ⟨hyN, hyU⟩
      obtain ⟨w, hw, rfl⟩ := this
      exact ⟨w, ⟨hw, hyV⟩, rfl⟩
  · have hsub : W ∩ φ ⁻¹' V ⊆ W := inter_subset_left
    exact hemb.comp (Topology.IsEmbedding.inclusion hsub)

end Complete

end RicciGeometry
