module

public import RicciGeometry.Soul.SoulExists
public import IntermediateCurvature.Geometry.NormalNbhd

/-!
# Normal bundle, inward vectors, tube data

* `normalBundleSet k S` -- `νS ⊂ TM`, the vectors based on `S` that are `g`-orthogonal to `T_xS`;
* `IsDiffeomorphicToNormalBundle k S` -- `M ≅ νS` as an ambient smooth inverse pair;
* `IsInwardAt S p w`, `NoCriticalPointsOfDist S` -- inward vectors and absence of critical points
  of `d(·, S)` outside `S`;
* `TubeData k S ε V` -- the conclusions of the tubular neighbourhood theorem for a fixed `ε`.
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

/-- `νS ⊂ TM`: vectors based on `S`, `g`-orthogonal to `T_xS`. -/
def normalBundleSet (k : ℕ) (S : Set M) : Set (TangentBundle 𝓘(ℝ, 𝔼 n) M) :=
  {v | v.proj ∈ S ∧ ∀ w ∈ submanifoldTangent (n := n) k S v.proj,
    @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ w v.2 = 0}

/-- `M ≅ νS`: a smooth map `Φ` on `νS` (smooth within `νS ⊂ TM`) and a smooth
`Ψ : M → TM` with values in `νS`, inverse to each other. -/
def IsDiffeomorphicToNormalBundle (k : ℕ) (S : Set M) : Prop :=
  ∃ (Φ : TangentBundle 𝓘(ℝ, 𝔼 n) M → M) (Ψ : M → TangentBundle 𝓘(ℝ, 𝔼 n) M),
    ContMDiffOn 𝓘(ℝ, 𝔼 n).tangent 𝓘(ℝ, 𝔼 n) ∞ Φ (normalBundleSet (n := n) k S) ∧
    ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n).tangent ∞ Ψ ∧
    (∀ x, Ψ x ∈ normalBundleSet (n := n) k S) ∧
    (∀ x, Φ (Ψ x) = x) ∧
    ∀ v ∈ normalBundleSet (n := n) k S, Ψ (Φ v) = v

/-- Inward vector (p. 79): `⟨w, c'(0)⟩ > 0` for every unit-speed geodesic `c` from `p`
of length `d(p, S)` ending in `S`. -/
def IsInwardAt (S : Set M) (p : M) (w : TangentSpace 𝓘(ℝ, 𝔼 n) p) : Prop :=
  ∀ u : TangentSpace 𝓘(ℝ, 𝔼 n) p, @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u = 1 →
    geodesic p u (Metric.infEDist p S).toReal ∈ S →
      0 < @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ w u

/-- `d(·, S)` has no critical point outside `S`. -/
def NoCriticalPointsOfDist (S : Set M) : Prop :=
  ∀ p ∉ S, ∃ w : TangentSpace 𝓘(ℝ, 𝔼 n) p, IsInwardAt (n := n) S p w

/-- The conclusions of the tubular neighbourhood theorem for a fixed radius `ε`:
`V` is smooth on `U_ε = {d_S < ε}`, takes values in `νS`, inverts the normal exponential map
there, satisfies `d_S = ‖V‖`, and `V (exp v) = v` for `v ∈ νS` with `‖v‖ < ε`. -/
structure TubeData (k : ℕ) (S : Set M) (ε : ℝ) (V : M → TangentBundle 𝓘(ℝ, 𝔼 n) M) : Prop where
  pos : 0 < ε
  smoothOn : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n).tangent ∞ V
    {q | Metric.infEDist q S < ENNReal.ofReal ε}
  mem : ∀ q, Metric.infEDist q S < ENNReal.ofReal ε → V q ∈ normalBundleSet (n := n) k S
  exp_eq : ∀ q, Metric.infEDist q S < ENNReal.ofReal ε →
    expMap (E := 𝔼 n) (V q).proj (V q).2 = q
  dist_eq : ∀ q, Metric.infEDist q S < ENNReal.ofReal ε →
    Metric.infEDist q S =
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) (V q).proj) _ (V q).2)
  left_inv : ∀ v ∈ normalBundleSet (n := n) k S,
    @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 < ε →
      V (expMap (E := 𝔼 n) v.proj v.2) = v

variable {k : ℕ} {S : Set M} {ε : ℝ} {V : M → TangentBundle 𝓘(ℝ, 𝔼 n) M}

theorem mem_normalBundleSet {v : TangentBundle 𝓘(ℝ, 𝔼 n) M} :
    v ∈ normalBundleSet (n := n) k S ↔ v.proj ∈ S ∧ ∀ w ∈ submanifoldTangent (n := n) k S v.proj,
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ w v.2 = 0 := Iff.rfl

theorem proj_mem_of_mem_normalBundleSet {v : TangentBundle 𝓘(ℝ, 𝔼 n) M}
    (hv : v ∈ normalBundleSet (n := n) k S) : v.proj ∈ S := hv.1

theorem normalBundleSet_empty : normalBundleSet (n := n) k (∅ : Set M) = ∅ := by
  ext v; simp [normalBundleSet]

theorem noCriticalPointsOfDist_of_forall_mem (h : ∀ p : M, p ∈ S) :
    NoCriticalPointsOfDist (n := n) S := fun p hp ↦ absurd (h p) hp

theorem TubeData.mem_of_infEDist_lt (h : TubeData (n := n) k S ε V) {q : M}
    (hq : Metric.infEDist q S < ENNReal.ofReal ε) : (V q).proj ∈ S := (h.mem q hq).1

/-- Under `TubeData`, `‖V q‖ = d(q, S)` for `q` in the tube. -/
theorem TubeData.norm_eq_infEDist_toReal (h : TubeData (n := n) k S ε V) {q : M}
    (hq : Metric.infEDist q S < ENNReal.ofReal ε) :
    @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (V q).proj) _ (V q).2 = (Metric.infEDist q S).toReal := by
  rw [h.dist_eq q hq, ENNReal.toReal_ofReal (norm_nonneg _)]

end RicciGeometry
