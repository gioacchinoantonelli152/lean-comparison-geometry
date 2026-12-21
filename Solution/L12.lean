import RicciGeometry.Analysis.ConcaveSupport
import RicciGeometry.Soul.BusemannConcave
import RicciGeometry.Soul.DistSqConcave
import RicciGeometry.Soul.BusemannInf
import RicciGeometry.Soul.BusemannInfCompact
import RicciGeometry.Soul.BusemannInfRay
import RicciGeometry.Soul.SoulDiffeo
import RicciGeometry.Soul.LocalAgreement
import RicciGeometry.Soul.TotallyGeodesic
import RicciGeometry.Soul.Propagation
import RicciGeometry.Soul.RelIntBasic
import RicciGeometry.Soul.RelTangentCont
import RicciGeometry.Soul.RelTangentDef
import RicciGeometry.Soul.InwardCone
import RicciGeometry.Soul.InwardVector
import RicciGeometry.Soul.RelTangentLocal
import RicciGeometry.Soul.SoulTheorem
import RicciGeometry.Soul.GromollMeyer

/-!
# Solution, Lecture 12: The soul theorem

The theorems of `Challenge/L12.lean`, stated identically and proved from the library.
-/

set_option autoImplicit false

namespace RicciGeometry

section ConcaveSupport

open Set Filter Topology

/-- Catalogue entry 12.4 (Concavity from upper support functions). -/
theorem _root_.Challenge.L12.concaveOn_of_forall_upper_support {I : Set ℝ} (hI : I.OrdConnected)
    {u : ℝ → ℝ}
    (hu : ContinuousOn u I)
    (hsupp : ∀ t₀ ∈ interior I, ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧ Ioo (t₀ - ε) (t₀ + ε) ⊆ I ∧
      ∃ h : ℝ → ℝ, ContDiffOn ℝ 2 h (Ioo (t₀ - ε) (t₀ + ε)) ∧
        (∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), u t ≤ h t) ∧ u t₀ = h t₀ ∧ deriv (deriv h) t₀ ≤ η) :
    ConcaveOn ℝ I u :=
  RicciGeometry.concaveOn_of_forall_upper_support hI hu hsupp

/-- Catalogue entry 12.5 (Local concavity implies concavity). -/
theorem _root_.Challenge.L12.concaveOn_of_locally_concaveOn {I : Set ℝ} (hI : I.OrdConnected)
    {u : ℝ → ℝ}
    (hu : ContinuousOn u I)
    (hloc : ∀ t₀ ∈ interior I, ∃ ε : ℝ, 0 < ε ∧ Ioo (t₀ - ε) (t₀ + ε) ⊆ I ∧
      ConcaveOn ℝ (Ioo (t₀ - ε) (t₀ + ε)) u) :
    ConcaveOn ℝ I u :=
  RicciGeometry.concaveOn_of_locally_concaveOn hI hu hloc

end ConcaveSupport

section Busemann

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal
open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

/-- Catalogue entry 12.6 (Busemann functions are concave). -/
theorem _root_.Challenge.L12.isConcaveAlongGeodesics_busemann
    (hK : NonnegSectionalCurvature n M)
    {γ : ℝ≥0 → M} (hγ : IsGeodesicRay (n := n) γ) :
    IsConcaveAlongGeodesics (n := n) (busemann γ) :=
  RicciGeometry.isConcaveAlongGeodesics_busemann hK hγ

/-- Catalogue entry 12.7 (Distance squared minus parameter squared is concave). -/
theorem _root_.Challenge.L12.concaveOn_edist_sq_sub_sq (hK : NonnegSectionalCurvature n M)
    (p x : M)
    {v : TangentSpace 𝓘(ℝ, 𝔼 n) x} (hv : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v = 1) :
    ConcaveOn ℝ univ (fun s : ℝ ↦ (edist p (geodesic x v s)).toReal ^ 2 - s ^ 2) :=
  RicciGeometry.concaveOn_edist_sq_sub_sq hK p x hv

/-- Catalogue entry 12.8 (The function `f = inf_γ b_γ` and its superlevel sets): `f` is the
greatest lower bound of the Busemann functions of the rays from `o`. -/
theorem _root_.Challenge.L12.isGLB_busemannInf (hnc : ¬ CompactSpace M) (o x : M) :
    IsGLB ((fun γ ↦ busemann γ x) '' raysFrom (n := n) o) (busemannInf (n := n) o x) :=
  RicciGeometry.isGLB_busemannInf hnc o x

/-- Catalogue entry 12.8 (The function `f = inf_γ b_γ` and its superlevel sets): `f` is
`1`-Lipschitz. -/
theorem _root_.Challenge.L12.lipschitzWith_busemannInf (hnc : ¬ CompactSpace M) (o : M) :
    LipschitzWith 1 (busemannInf (n := n) o) :=
  RicciGeometry.lipschitzWith_busemannInf hnc o

/-- Catalogue entry 12.8 (The function `f = inf_γ b_γ` and its superlevel sets): `f` is concave
along geodesics. -/
theorem _root_.Challenge.L12.isConcaveAlongGeodesics_busemannInf
    (hK : NonnegSectionalCurvature n M)
    (hnc : ¬ CompactSpace M) (o : M) :
    IsConcaveAlongGeodesics (n := n) (busemannInf (n := n) o) :=
  RicciGeometry.isConcaveAlongGeodesics_busemannInf hK hnc o

/-- Catalogue entry 12.8 (The function `f = inf_γ b_γ` and its superlevel sets): the superlevel
sets are totally convex. -/
theorem _root_.Challenge.L12.isTotallyConvex_superlevel_busemannInf
    (hK : NonnegSectionalCurvature n M)
    (hnc : ¬ CompactSpace M) (o : M) (a : ℝ) :
    IsTotallyConvex (n := n) {x | a ≤ busemannInf (n := n) o x} :=
  RicciGeometry.isTotallyConvex_superlevel_busemannInf hK hnc o a

/-- Catalogue entry 12.8 (The function `f = inf_γ b_γ` and its superlevel sets): the superlevel
sets are compact. -/
theorem _root_.Challenge.L12.isCompact_superlevel_busemannInf (hK : NonnegSectionalCurvature n M)
    (hnc : ¬ CompactSpace M) (o : M) (a : ℝ) :
    IsCompact {x | a ≤ busemannInf (n := n) o x} :=
  RicciGeometry.isCompact_superlevel_busemannInf hK hnc o a

/-- Catalogue entry 12.8 (The function `f = inf_γ b_γ` and its superlevel sets): `f` attains its
maximum. -/
theorem _root_.Challenge.L12.exists_isMaxOn_busemannInf (hK : NonnegSectionalCurvature n M)
    (hnc : ¬ CompactSpace M) (o : M) :
    ∃ x₀ : M, ∀ x : M, busemannInf (n := n) o x ≤ busemannInf (n := n) o x₀ :=
  RicciGeometry.exists_isMaxOn_busemannInf hK hnc o

/-- Catalogue entry 12.8 (The function `f = inf_γ b_γ` and its superlevel sets): from every point
there is a geodesic ray along which `f` decreases at unit speed. -/
theorem _root_.Challenge.L12.exists_isGeodesicRay_busemannInf_sub (hnc : ¬ CompactSpace M)
    (o x : M) :
    ∃ σ : ℝ≥0 → M, IsGeodesicRay (n := n) σ ∧ σ 0 = x ∧
      ∀ t : ℝ≥0, busemannInf (n := n) o (σ t) = busemannInf (n := n) o x - t :=
  RicciGeometry.exists_isGeodesicRay_busemannInf_sub hnc o x

/-- Catalogue entry 12.8 (The function `f = inf_γ b_γ` and its superlevel sets): the interior of a
superlevel set. -/
theorem _root_.Challenge.L12.interior_superlevel_busemannInf (hnc : ¬ CompactSpace M) (o : M)
    {a : ℝ}
    (ha : ∃ x : M, a ≤ busemannInf (n := n) o x) :
    interior {x | a ≤ busemannInf (n := n) o x} = {x | a < busemannInf (n := n) o x} :=
  RicciGeometry.interior_superlevel_busemannInf hnc o ha

/-- Catalogue entry 12.8 (The function `f = inf_γ b_γ` and its superlevel sets): the frontier of a
superlevel set. -/
theorem _root_.Challenge.L12.frontier_superlevel_busemannInf (hnc : ¬ CompactSpace M) (o : M)
    {a : ℝ}
    (ha : ∃ x : M, a ≤ busemannInf (n := n) o x) :
    frontier {x | a ≤ busemannInf (n := n) o x} = {x | busemannInf (n := n) o x = a} :=
  RicciGeometry.frontier_superlevel_busemannInf hnc o ha

/-- Catalogue entry 12.8 (The function `f = inf_γ b_γ` and its superlevel sets): the distance to
the frontier of a superlevel set. -/
theorem _root_.Challenge.L12.infEDist_frontier_superlevel_busemannInf (hnc : ¬ CompactSpace M)
    (o : M) {a : ℝ}
    (ha : ∃ x : M, a ≤ busemannInf (n := n) o x) {x : M} (hx : a ≤ busemannInf (n := n) o x) :
    Metric.infEDist x (frontier {y | a ≤ busemannInf (n := n) o y}) =
      ENNReal.ofReal (busemannInf (n := n) o x - a) :=
  RicciGeometry.infEDist_frontier_superlevel_busemannInf hnc o ha hx

/-- Catalogue entry 12.8 (The function `f = inf_γ b_γ` and its superlevel sets): the superlevel
sets are closed. -/
theorem _root_.Challenge.L12.isClosed_superlevel_busemannInf (hnc : ¬ CompactSpace M) (o : M)
    (a : ℝ) :
    IsClosed {x | a ≤ busemannInf (n := n) o x} :=
  RicciGeometry.isClosed_superlevel_busemannInf hnc o a

end Busemann

section Soul

set_option linter.unusedSectionVars false

open Bundle Manifold Set Filter Function Metric Topology
open scoped Manifold ContDiff Topology ENNReal NNReal
open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

variable {C : Set M}

/-- Catalogue entry 12.3 (The soul theorem). -/
theorem _root_.Challenge.L12.soul_theorem (hnc : ¬ CompactSpace M)
    (hK : NonnegSectionalCurvature n M) :
    ∃ S : Set M, IsCompact S ∧ IsConnected S ∧ ∃ k : ℕ, k < n ∧
      IsEmbeddedSubmanifold (n := n) k S ∧ IsTotallyGeodesicSet (n := n) k S ∧
      IsTotallyConvex (n := n) S ∧ IsDiffeomorphicToNormalBundle (n := n) k S :=
  RicciGeometry.soul_theorem hnc hK

/-- Catalogue entry 12.10 (Structure of compact totally convex sets): the relative interior is an
embedded submanifold. -/
theorem _root_.Challenge.L12.isEmbeddedSubmanifold_relInt (_hne : C.Nonempty)
    (htc : IsTotallyConvex (n := n) C)
    (_hcpt : IsCompact C) :
    IsEmbeddedSubmanifold (n := n) (setDim (n := n) C) (relInt (n := n) C) :=
  RicciGeometry.isEmbeddedSubmanifold_relInt _hne htc _hcpt

/-- Catalogue entry 12.10 (Structure of compact totally convex sets): the relative interior agrees
locally with the set. -/
theorem _root_.Challenge.L12.exists_relInt_inter_eq (_hne : C.Nonempty)
    (htc : IsTotallyConvex (n := n) C)
    (_hcpt : IsCompact C) (x : M) (hx : x ∈ relInt (n := n) C) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ relInt (n := n) C ∩ U = C ∩ U :=
  RicciGeometry.exists_relInt_inter_eq _hne htc _hcpt x hx

/-- Catalogue entry 12.10 (Structure of compact totally convex sets): the relative interior is
totally geodesic. -/
theorem _root_.Challenge.L12.isTotallyGeodesicSet_relInt (hne : C.Nonempty)
    (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) :
    IsTotallyGeodesicSet (n := n) (setDim (n := n) C) (relInt (n := n) C) :=
  RicciGeometry.isTotallyGeodesicSet_relInt hne htc hcpt

/-- Catalogue entry 12.10 (Structure of compact totally convex sets): geodesics enter the relative
interior. -/
theorem _root_.Challenge.L12.geodesic_mem_relInt (hne : C.Nonempty)
    (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) {x : M} {v : TangentSpace 𝓘(ℝ, 𝔼 n) x}
    (hx : x ∈ relInt (n := n) C) (h1 : geodesic x v 1 ∈ C) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    geodesic x v t ∈ relInt (n := n) C :=
  RicciGeometry.geodesic_mem_relInt hne htc hcpt hx h1 ht

/-- Catalogue entry 12.10 (Structure of compact totally convex sets): the set is the closure of its
relative interior. -/
theorem _root_.Challenge.L12.closure_relInt (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) : closure (relInt (n := n) C) = C :=
  RicciGeometry.closure_relInt hne htc hcpt

/-- Catalogue entry 12.10 (Structure of compact totally convex sets): the relative tangent spaces
form a closed set in the tangent bundle. -/
theorem _root_.Challenge.L12.isClosed_relTangent_graph (hne : C.Nonempty)
    (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) :
    IsClosed {z : TangentBundle 𝓘(ℝ, 𝔼 n) M |
      z.1 ∈ C ∧ (z.2 : 𝔼 n) ∈ relTangent (n := n) C z.1} :=
  RicciGeometry.isClosed_relTangent_graph hne htc hcpt

/-- Catalogue entry 12.10 (Structure of compact totally convex sets): the relative tangent space at
a relative interior point is the tangent space of the submanifold. -/
theorem _root_.Challenge.L12.relTangent_eq_submanifoldTangent (hne : C.Nonempty)
    (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) {p : M} (hp : p ∈ relInt (n := n) C) :
    (relTangent (n := n) C p : Set (𝔼 n)) =
      submanifoldTangent (n := n) (setDim (n := n) C) (relInt (n := n) C) p :=
  RicciGeometry.relTangent_eq_submanifoldTangent hne htc hcpt hp

/-- Catalogue entry 12.10 (Structure of compact totally convex sets): the cone of directions at a
relative boundary point is an open cone. -/
theorem _root_.Challenge.L12.relCone_isOpenCone (hne : C.Nonempty)
    (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) {p : M} (hp : p ∈ relBd (n := n) C) :
    relCone (n := n) C p ⊆ relTangent (n := n) C p ∧ (relCone (n := n) C p).Nonempty ∧
      IsOpen (((↑) : relTangent (n := n) C p → 𝔼 n) ⁻¹' relCone (n := n) C p) ∧
      ∀ c : ℝ, 0 < c → ∀ v ∈ relCone (n := n) C p, c • v ∈ relCone (n := n) C p :=
  RicciGeometry.relCone_isOpenCone hne htc hcpt hp

/-- Catalogue entry 12.10 (Structure of compact totally convex sets): existence of an inward unit
vector at a relative boundary point. -/
theorem _root_.Challenge.L12.exists_inward_unit (hne : C.Nonempty)
    (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) {p : M} (hp : p ∈ relBd (n := n) C) :
    ∃ e ∈ relTangent (n := n) C p, @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ e = 1 ∧
      ∀ v ∈ relCone (n := n) C p, 0 < @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ e v :=
  RicciGeometry.exists_inward_unit hne htc hcpt hp

/-- Catalogue entry 12.10 (Structure of compact totally convex sets): the cone of directions at a
closest relative boundary point. -/
theorem _root_.Challenge.L12.relCone_eq_of_closest (hne : C.Nonempty)
    (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) {x : M} {u : TangentSpace 𝓘(ℝ, 𝔼 n) x} {ℓ : ℝ}
    (hx : x ∈ relInt (n := n) C) (hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ u = 1)
    (hmin : edist x (geodesic x u ℓ) = ENNReal.ofReal ℓ)
    (hp : geodesic x u ℓ ∈ relBd (n := n) C)
    (hreal : Metric.infEDist x (relBd (n := n) C) = edist x (geodesic x u ℓ)) :
    relCone (n := n) C (geodesic x u ℓ) =
      {v | v ∈ relTangent (n := n) C (geodesic x u ℓ) ∧
        0 < @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (geodesic x u ℓ)) _ v
          (-(geodesicFlow (⟨x, u⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ℓ).2)} :=
  RicciGeometry.relCone_eq_of_closest hne htc hcpt hx hu hmin hp hreal

/-- Catalogue entry 12.10 (Structure of compact totally convex sets): the distance to the relative
boundary is concave. -/
theorem _root_.Challenge.L12.isConcaveOnSet_distRelBd (hK : NonnegSectionalCurvature n M)
    (hne : C.Nonempty)
    (htc : IsTotallyConvex (n := n) C) (hcpt : IsCompact C)
    (hbd : (relBd (n := n) C).Nonempty) :
    IsConcaveOnSet (n := n) C (distRelBd (n := n) C) :=
  RicciGeometry.isConcaveOnSet_distRelBd hK hne htc hcpt hbd

/-- Catalogue entry 12.10 (Structure of compact totally convex sets): the relative interior is
totally convex. -/
theorem _root_.Challenge.L12.isTotallyConvex_relInt (hne : C.Nonempty)
    (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) : IsTotallyConvex (n := n) (relInt (n := n) C) :=
  RicciGeometry.isTotallyConvex_relInt hne htc hcpt

/-- Catalogue entry 12.10 (Structure of compact totally convex sets): the relative interior is
connected. -/
theorem _root_.Challenge.L12.isConnected_relInt (hne : C.Nonempty)
    (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) : IsConnected (relInt (n := n) C) :=
  RicciGeometry.isConnected_relInt hne htc hcpt

/-- Catalogue entry 12.10 (Structure of compact totally convex sets): the dimension of the relative
tangent spaces. -/
theorem _root_.Challenge.L12.finrank_relTangent (hne : C.Nonempty)
    (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) {p : M} (hp : p ∈ C) :
    Module.finrank ℝ (relTangent (n := n) C p) = setDim (n := n) C :=
  RicciGeometry.finrank_relTangent hne htc hcpt hp

/-- Catalogue entry 12.11 (Dimension reduction). -/
theorem _root_.Challenge.L12.dimension_reduction (hK : NonnegSectionalCurvature n M)
    (hne : C.Nonempty)
    (htc : IsTotallyConvex (n := n) C) (hcpt : IsCompact C)
    (hbd : (relBd (n := n) C).Nonempty) {h : ℝ}
    (hh : IsGreatest (distRelBd (n := n) C '' C) h) :
    0 < h ∧
    (∀ t ∈ Icc (0 : ℝ) h, (relBdSuperlevel (n := n) C t).Nonempty ∧
      IsCompact (relBdSuperlevel (n := n) C t) ∧
      IsTotallyConvex (n := n) (relBdSuperlevel (n := n) C t)) ∧
    (∀ t ∈ Ico (0 : ℝ) h, setDim (n := n) (relBdSuperlevel (n := n) C t) = setDim (n := n) C ∧
      relInt (n := n) (relBdSuperlevel (n := n) C t) =
        {x | x ∈ C ∧ t < distRelBd (n := n) C x}) ∧
    setDim (n := n) (relBdSuperlevel (n := n) C h) < setDim (n := n) C :=
  RicciGeometry.dimension_reduction hK hne htc hcpt hbd hh

/-- Catalogue entry 12.12 (Positive sectional curvature (Gromoll–Meyer)): a soul is a point. -/
theorem _root_.Challenge.L12.exists_soul_singleton (hnc : ¬ CompactSpace M)
    (hK : PosSectionalCurvature n M) :
    ∃ p : M, IsCompact ({p} : Set M) ∧ IsConnected ({p} : Set M) ∧ ∃ k : ℕ, k < n ∧
      IsEmbeddedSubmanifold (n := n) k ({p} : Set M) ∧
      IsTotallyGeodesicSet (n := n) k ({p} : Set M) ∧
      IsTotallyConvex (n := n) ({p} : Set M) :=
  RicciGeometry.exists_soul_singleton hnc hK

/-- Catalogue entry 12.13 (Positive sectional curvature implies diffeomorphic to `ℝⁿ`). -/
theorem _root_.Challenge.L12.diffeomorph_euclidean_of_posSect (hnc : ¬ CompactSpace M)
    (hK : PosSectionalCurvature n M) :
    Nonempty ((𝔼 n) ≃ₘ⟮𝓘(ℝ, 𝔼 n), 𝓘(ℝ, 𝔼 n)⟯ M) :=
  RicciGeometry.diffeomorph_euclidean_of_posSect hnc hK

end Soul

end RicciGeometry
