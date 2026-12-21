module

public import RicciGeometry.Soul.SoulFiltration
public import RicciGeometry.Soul.NormalBundle
public import RicciGeometry.Soul.InwardVector
public import RicciGeometry.Heat.DaviesWeight

/-!
# The soul has no critical point of the distance

* `exists_soul_noCriticalPoints` -- the soul built on p. 78 satisfies `NoCriticalPointsOfDist`:
  for `p ∉ S` the filtration gives a compact totally convex `C` with `p ∈ bd C`, `S ⊆ ri C`,
  and the inward vector of Lemma 13.7 (9) is inward in the sense of `IsInwardAt`.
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

/-- Inward vectors from a filtration step: if `S` is compact and nonempty, `p ∉ S`, and `C` is a
compact totally convex set with `p ∈ bd C` and `S ⊆ ri C`, then `p` has an inward vector. -/
theorem exists_isInwardAt_of_filtration {S C : Set M} (hSne : S.Nonempty) (hS : IsCompact S)
    (hCne : C.Nonempty) (htc : IsTotallyConvex (n := n) C) (hC : IsCompact C)
    {p : M} (hpS : p ∉ S) (hp : p ∈ relBd (n := n) C) (hSC : S ⊆ relInt (n := n) C) :
    ∃ w : TangentSpace 𝓘(ℝ, 𝔼 n) p, IsInwardAt (n := n) S p w := by
  obtain ⟨e, he⟩ := exists_inward_vector hCne htc hC hp
  refine ⟨e, fun u hu hgeo ↦ ?_⟩
  have hpos : 0 < Metric.infEDist p S :=
    Metric.infEDist_pos_iff_notMem_closure.2 (by rw [hS.isClosed.closure_eq]; exact hpS)
  have hne : Metric.infEDist p S ≠ ⊤ := by
    obtain ⟨a, ha⟩ := hSne
    exact ne_top_of_le_ne_top (edist_ne_top_of_connectedSpace p a)
      (Metric.infEDist_le_edist_of_mem ha)
  have hd : 0 < (Metric.infEDist p S).toReal := ENNReal.toReal_pos hpos.ne' hne
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu
    exact zero_ne_one hu
  refine he u hu0 ⟨(Metric.infEDist p S).toReal, hd, ?_⟩
  have := hSC hgeo
  exact (congrArg (· ∈ relInt (n := n) C)
    (expMap_smul_eq (E := 𝔼 n) p u (Metric.infEDist p S).toReal)).mpr this

/-- **The soul has no critical point of `d(·, S)`** (p. 79 step 1): the soul built on p. 78
satisfies `NoCriticalPointsOfDist`. -/
theorem exists_soul_noCriticalPoints (hnc : ¬ CompactSpace M) (hK : NonnegSectionalCurvature n M) :
    ∃ S : Set M, IsCompact S ∧ IsConnected S ∧ ∃ k : ℕ, k < n ∧
      IsEmbeddedSubmanifold (n := n) k S ∧ IsTotallyGeodesicSet (n := n) k S ∧
      IsTotallyConvex (n := n) S ∧ NoCriticalPointsOfDist (n := n) S := by
  obtain ⟨S, hSc, hSconn, k, hk, hSe, hSg, hStc, hfilt⟩ := exists_soul_filtration hnc hK
  refine ⟨S, hSc, hSconn, k, hk, hSe, hSg, hStc, fun p hpS ↦ ?_⟩
  obtain ⟨C, hCc, hCtc, hpC, hSC⟩ := hfilt p hpS
  exact exists_isInwardAt_of_filtration hSconn.nonempty hSc ⟨p, hpC.1⟩ hCtc hCc hpS hpC hSC

end RicciGeometry
