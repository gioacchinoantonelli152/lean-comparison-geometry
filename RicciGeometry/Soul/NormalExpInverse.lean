module

public import RicciGeometry.Soul.NormalExpIFT

/-!
# The local inverse of `exp` on `νS` as a tangent-bundle valued map

* `exists_normalExp_localInverse` -- near a point `x₀ = φ w₀` of `S`, there are an open set `Q ∋ x₀`,
  a smooth map `V : M → TM` and a neighbourhood `O` of `0_{x₀}` in `TM` such that `V q ∈ νS`,
  `exp (V q) = q` for `q ∈ Q`, `V x₀ = 0_{x₀}`, and every `v ∈ νS ∩ O` lies in the domain of `exp`
  with `exp v ∈ Q` and `V (exp v) = v`. In particular `exp` is injective on `νS ∩ O`, and `V` is
  the local inverse of `exp|νS` at every `v ∈ νS ∩ O`.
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

variable {k : ℕ} {x₀ : M} {φ : (𝔼 k) → M}

/-- **N-3 (tangent-bundle form).** Let `φ` be a local parametrization of `S` with `φ w₀ = x₀`.
There are an open `Q ∋ x₀`, a smooth `V : M → TM` on `Q` and `O ∈ 𝓝 0_{x₀}` with: `V x₀ = 0_{x₀}`;
for `q ∈ Q`, `V q ∈ νS` and `exp (V q) = q`; and every `v ∈ νS ∩ O` lies in the domain of `exp`,
with `exp v ∈ Q` and `V (exp v) = v`. -/
theorem exists_normalExp_localInverse {S : Set M} {U : Set M} {W : Set (𝔼 k)} {w₀ : 𝔼 k}
    (hl : IsLocalParam (n := n) k S U W φ) (hw₀ : w₀ ∈ W) (hx₀ : φ w₀ = x₀) :
    ∃ (Q : Set M) (V : M → TangentBundle 𝓘(ℝ, 𝔼 n) M)
      (O : Set (TangentBundle 𝓘(ℝ, 𝔼 n) M)),
      IsOpen Q ∧ x₀ ∈ Q ∧ O ∈ 𝓝 (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∧
      ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n).tangent ∞ V Q ∧
      V x₀ = (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∧
      (∀ q ∈ Q, V q ∈ normalBundleSet (n := n) k S ∧
        expMap (E := 𝔼 n) (V q).proj (V q).2 = q) ∧
      (∀ v ∈ normalBundleSet (n := n) k S, v ∈ O →
        v ∈ expDomain (𝔼 n) M ∧ expMap (E := 𝔼 n) v.proj v.2 ∈ Q ∧
          V (expMap (E := 𝔼 n) v.proj v.2) = v) := by
  obtain ⟨N, Q, G, hNo, hN0, hQo, hgood, -, -, himg, hGsm, hGl, hGr⟩ :=
    exists_normalExp_localDiffeo hl hw₀ hx₀
  obtain ⟨-, hW, hφm, -, -, -⟩ := id hl
  have hF0 : normalExp (n := n) x₀ φ w₀ (0 : 𝔼 n) = x₀ := by rw [normalExp_zero, hx₀]
  have hx₀Q : x₀ ∈ Q := by
    rw [← himg]
    exact ⟨(w₀, 0), hN0, hF0⟩
  have hG0 : G x₀ = (w₀, 0) := by
    have := hGl _ hN0
    rwa [show normalExp (n := n) x₀ φ (w₀, (0 : normalSpaceCoord (n := n) x₀ φ w₀)).1
      (((w₀, (0 : normalSpaceCoord (n := n) x₀ φ w₀)).2 : normalSpaceCoord (n := n) x₀ φ w₀) : 𝔼 n)
        = x₀ from hF0] at this
  obtain ⟨O, hO, hOv⟩ := exists_normalBundleParam_eq hl hw₀ hx₀ (hNo.mem_nhds hN0)
  refine ⟨Q, fun q ↦ normalBundleParam (n := n) x₀ φ (G q).1 ((G q).2 : 𝔼 n), O, hQo, hx₀Q, hO,
    ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨hw, hx, -⟩ := hgood _ (hGr q hq).1
    have hφ := hφm.contMDiffAt (hW.mem_nhds hw)
    have h1 := contMDiffAt_normalBundleParamL (w₀ := w₀) (a := (G q).2) hφ hx
      (coordJac_injective_of_localParam hl hw hx)
    exact (h1.comp (I' := 𝓘(ℝ, (𝔼 k) × (normalSpaceCoord (n := n) x₀ φ w₀))) q
      ((hGsm.contMDiffAt (hQo.mem_nhds hq)))).contMDiffWithinAt
  · show normalBundleParam (n := n) x₀ φ (G x₀).1 ((G x₀).2 : 𝔼 n) = _
    rw [hG0]
    have key : ∀ y : M, φ w₀ = y →
        normalBundleParam (n := n) x₀ φ w₀ (0 : 𝔼 n) = (⟨y, 0⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) := by
      rintro y rfl
      exact normalBundleParam_zero w₀
    exact key x₀ hx₀
  · intro q hq
    obtain ⟨hw, hx, -⟩ := hgood _ (hGr q hq).1
    exact ⟨normalBundleParam_mem hl hw hx _, (hGr q hq).2⟩
  · intro v hv hvO
    obtain ⟨w, a, hw, hwa, rfl⟩ := hOv v hv hvO
    obtain ⟨-, -, hd⟩ := hgood _ hwa
    have hQ : normalExp (n := n) x₀ φ w (a : 𝔼 n) ∈ Q := by
      rw [← himg]; exact ⟨(w, a), hwa, rfl⟩
    refine ⟨hd, hQ, ?_⟩
    have := hGl _ hwa
    show normalBundleParam (n := n) x₀ φ
      (G (normalExp (n := n) x₀ φ w (a : 𝔼 n))).1
      ((G (normalExp (n := n) x₀ φ w (a : 𝔼 n))).2 : 𝔼 n) = _
    rw [this]

end RicciGeometry
