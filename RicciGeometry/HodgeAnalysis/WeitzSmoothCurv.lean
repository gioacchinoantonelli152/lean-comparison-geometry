module

public import RicciGeometry.HodgeAnalysis.ChartSystemWeitz
public import RicciGeometry.Spectral.RicciBoundCompact

/-!
# Smoothness of the curvature components in the orthonormal chart frame

For the orthonormal frame `e_k = orthoFrame x₀ k` of the chart at `x₀`, the functions
`y ↦ ⟨R(e_j, e_i) e_l, e_m⟩(Ψ y)` are `C^∞` on the chart target (`contDiffOn_wsmCurv`).  This rests on
`contMDiffAt_wsmCurvField`: the curvature field of three fields that are `C^∞` at `p` is `C^∞` at `p`.
-/

@[expose] public section

noncomputable section

open Set Filter Metric MeasureTheory Manifold Bundle VectorField FiberBundle IntermediateCurvature
open scoped ENNReal Manifold ContDiff Topology RealInnerProductSpace

universe u

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

local notation "cov" => CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M

local instance instC1WsmCurv : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

/-- `∇_A B` is `C^∞` at `p` for `A`, `B` that are `C^∞` at `p`. -/
theorem contMDiffAt_wsmCov {A B : Π y : M, TangentSpace 𝓘(ℝ, 𝔼 n) y} {p : M}
    (hA : CMDiffAt ∞ (T% A) p) (hB : CMDiffAt ∞ (T% B) p) :
    CMDiffAt ∞ (T% (fun y ↦ cov B y (A y))) p :=
  contMDiffAt_leviCivitaConnection (I := 𝓘(ℝ, 𝔼 n)) (k := ⊤) (by simpa using hA)
    (by simpa using hB)

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- The Lie bracket of two fields that are `C^∞` at `p` is `C^∞` at `p`. -/
theorem contMDiffAt_wsmBracket {A B : Π y : M, TangentSpace 𝓘(ℝ, 𝔼 n) y} {p : M}
    (hA : CMDiffAt ∞ (T% A) p) (hB : CMDiffAt ∞ (T% B) p) :
    CMDiffAt ∞ (T% (mlieBracket 𝓘(ℝ, 𝔼 n) A B)) p := by
  have : IsManifold 𝓘(ℝ, 𝔼 n) (((⊤ : ℕ∞) : ℕ∞ω) + 1) M :=
    IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, 𝔼 n) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (by simp [minSmoothness_of_isRCLikeNormedField])
  exact ContMDiffAt.mlieBracket_vectorField (m := ⊤) (n := ⊤) hA hB
    (by simp [minSmoothness_of_isRCLikeNormedField])

/-- The curvature field of three fields that are `C^∞` at `p` is `C^∞` at `p`. -/
theorem contMDiffAt_wsmCurvField {X Y Z : Π y : M, TangentSpace 𝓘(ℝ, 𝔼 n) y} {p : M}
    (hX : CMDiffAt ∞ (T% X) p) (hY : CMDiffAt ∞ (T% Y) p) (hZ : CMDiffAt ∞ (T% Z) p) :
    CMDiffAt ∞ (T% (curvField M X Y Z)) p := by
  have hA := contMDiffAt_wsmCov hX (contMDiffAt_wsmCov hY hZ)
  have hB := contMDiffAt_wsmCov hY (contMDiffAt_wsmCov hX hZ)
  have hC := contMDiffAt_wsmCov (contMDiffAt_wsmBracket hX hY) hZ
  exact (hA.sub_section hB).sub_section hC

theorem contMDiffAt_wsmOrthoFrame (x₀ : M) {z : M} (hz : z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source)
    (k : Fin n) : CMDiffAt ∞ (T% (orthoFrame x₀ k)) z :=
  (contMDiffOn_orthoFrame x₀ k).contMDiffAt
    ((isOpen_extChartAt_source (I := 𝓘(ℝ, 𝔼 n)) x₀).mem_nhds hz)

/-- The curvature component `⟨e_m, R(e_j, e_i) e_l⟩` of the orthonormal chart frame is `C^∞` at every
point of the chart domain. -/
theorem contMDiffAt_wsmCurvInner (x₀ : M) {z : M} (hz : z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source)
    (i j l m : Fin n) :
    ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (fun w : M ↦ ⟪orthoFrame x₀ m w,
      curvVec w (orthoFrame x₀ j w) (orthoFrame x₀ i w) (orthoFrame x₀ l w)⟫) z := by
  have hsrc : ∀ᶠ w in 𝓝 z, w ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source :=
    (isOpen_extChartAt_source (I := 𝓘(ℝ, 𝔼 n)) x₀).mem_nhds hz
  have hF : ∀ w ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source, ∀ k : Fin n,
      CMDiffAt 2 (T% (orthoFrame x₀ k)) w := fun w hw k ↦
    (contMDiffAt_wsmOrthoFrame x₀ hw k).of_le (by simp)
  have heq : (fun w : M ↦ ⟪orthoFrame x₀ m w, curvVec w (orthoFrame x₀ j w) (orthoFrame x₀ i w)
      (orthoFrame x₀ l w)⟫) =ᶠ[𝓝 z] fun w ↦ ⟪orthoFrame x₀ m w,
        curvField M (orthoFrame x₀ j) (orthoFrame x₀ i) (orthoFrame x₀ l) w⟫ := by
    filter_upwards [hsrc] with w hw
    rw [curvField_eq_curvVec (hF w hw j) (hF w hw i) (hF w hw l)]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
  exact contMDiffAt_inner_two (k := ⊤) (contMDiffAt_wsmOrthoFrame x₀ hz m)
    (contMDiffAt_wsmCurvField (contMDiffAt_wsmOrthoFrame x₀ hz j)
      (contMDiffAt_wsmOrthoFrame x₀ hz i) (contMDiffAt_wsmOrthoFrame x₀ hz l))

/-- The curvature components in the orthonormal chart frame are `C^∞` on the chart target. -/
theorem contDiffOn_wsmCurv (x₀ : M) (i j l m : Fin n) :
    ContDiffOn ℝ ∞ (fun y : 𝔼 n ↦ ⟪orthoFrame x₀ m ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y),
      curvVec ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)
        (orthoFrame x₀ j ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
        (orthoFrame x₀ i ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
        (orthoFrame x₀ l ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))⟫)
      (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := by
  intro y hy
  have hz := (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target hy
  have hΨ : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y :=
    (contMDiffOn_extChartAt_symm x₀).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x₀).mem_nhds hy)
  have h := (contMDiffAt_wsmCurvInner x₀ hz i j l m).comp y hΨ
  exact (contMDiffAt_iff_contDiffAt.mp h).contDiffWithinAt

end RicciGeometry
