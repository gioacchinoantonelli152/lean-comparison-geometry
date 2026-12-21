module

public import IntermediateCurvature.Foundations.FrameSmooth
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Smoothness of Mathlib's Levi-Civita connection

For vector fields `X Y` that are `C^{k+1}` at `x`, the vector field `y ↦ ∇_{X y} Y` built from
`CovariantDerivative.leviCivitaConnection` is `C^k` at `x`. Proof: near `x` the Koszul formula
gives `⟪∇_X Y, E_l⟫` for the frame fields `E_l` of a trivialization; each Koszul term is `C^k`;
conclude with `contMDiffAt_section_of_inner_localFrame`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local notation "⟪" X ", " Y "⟫ᶠ" => fun x ↦ inner ℝ (X x) (Y x)

/-- The Koszul expression for `⟪∇_X Y, Z⟫` (the right-hand side of
`CovariantDerivative.leviCivitaConnection_apply_inner`). -/
def koszul (X Y Z : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  (mvfderiv I ⟪Y, Z⟫ᶠ x (X x) + mvfderiv I ⟪Z, X⟫ᶠ x (Y x) - mvfderiv I ⟪X, Y⟫ᶠ x (Z x)
    - ⟪Y, mlieBracket I X Z⟫ᶠ x - ⟪Z, mlieBracket I Y X⟫ᶠ x + ⟪X, mlieBracket I Z Y⟫ᶠ x) / 2

/-- The Koszul expression is `C^k` at `x` when the three fields are `C^{k+1}` at `x`. -/
theorem contMDiffAt_koszul {k : ℕ∞} {X Y Z : Π x : M, TangentSpace I x} {x : M}
    (hX : CMDiffAt (k + 1) (T% X) x) (hY : CMDiffAt (k + 1) (T% Y) x)
    (hZ : CMDiffAt (k + 1) (T% Z) x) :
    CMDiffAt k (koszul X Y Z) x := by
  have hk : ((k : ℕ∞) : ℕ∞ω) ≤ ((k + 1 : ℕ∞) : ℕ∞ω) := by exact_mod_cast le_self_add
  have hd : ∀ {A B C : Π x : M, TangentSpace I x}, CMDiffAt (k + 1) (T% A) x →
      CMDiffAt (k + 1) (T% B) x → CMDiffAt (k + 1) (T% C) x →
      CMDiffAt k (fun y ↦ mvfderiv I ⟪A, B⟫ᶠ y (C y)) x := by
    intro A B C hA hB hC
    have hi : CMDiffAt (k + 1) ⟪A, B⟫ᶠ x := ContMDiffAt.inner_bundle
      (h := IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)) hA hB
    exact hi.mvfderiv (hC.of_le hk) (by exact_mod_cast le_rfl)
  have hb : ∀ {A B C : Π x : M, TangentSpace I x}, CMDiffAt (k + 1) (T% A) x →
      CMDiffAt (k + 1) (T% B) x → CMDiffAt (k + 1) (T% C) x →
      CMDiffAt k (fun y ↦ ⟪A, mlieBracket I B C⟫ᶠ y) x := by
    intro A B C hA hB hC
    have : IsManifold I (((k + 1 : ℕ∞) : ℕ∞ω) + 1) M :=
      IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
    have : IsManifold I (minSmoothness ℝ 2) M :=
      IsManifold.of_le (n := ∞) (by simp [minSmoothness_of_isRCLikeNormedField])
    have hbr : CMDiffAt k (T% (mlieBracket I B C)) x :=
      ContMDiffAt.mlieBracket_vectorField (m := k) (n := k + 1) hB hC
        (by simp [minSmoothness_of_isRCLikeNormedField])
    have hi : CMDiffAt k ⟪A, mlieBracket I B C⟫ᶠ x := ContMDiffAt.inner_bundle
      (h := IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)) (hA.of_le hk) hbr
    exact hi
  have h := ((((hd hY hZ hX).add (hd hZ hX hY)).sub (hd hX hY hZ)).sub (hb hY hX hZ)).sub
    (hb hZ hY hX) |>.add (hb hX hZ hY)
  exact h.div_const (2 : ℝ)

/-- **Smoothness of the Levi-Civita connection.** If `X` and `Y` are `C^{k+1}` at `x`, then
`y ↦ ∇_{X y} Y` is `C^k` at `x`. -/
theorem contMDiffAt_leviCivitaConnection {k : ℕ∞} {X Y : Π x : M, TangentSpace I x} {x : M}
    (hX : CMDiffAt (k + 1) (T% X) x) (hY : CMDiffAt (k + 1) (T% Y) x) :
    CMDiffAt k (T% (fun y ↦ CovariantDerivative.leviCivitaConnection I M Y y (X y))) x := by
  classical
  let b := Module.finBasis ℝ E
  refine contMDiffAt_section_of_inner_localFrame (I := I) (V := fun x : M ↦ TangentSpace I x)
    b fun l ↦ ?_
  set e := trivializationAt E (TangentSpace I : M → Type _) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  set Z := e.localFrame b l with hZdef
  have hZ : ∀ m : ℕ∞, CMDiffAt m (T% Z) x := fun m ↦
    (contMDiffAt_localFrame_of_mem (I := I) ∞ e b l hx).of_le (by exact_mod_cast le_top)
  have h1 : ((1 : ℕ∞) : ℕ∞ω) ≤ ((k + 1 : ℕ∞) : ℕ∞ω) := by exact_mod_cast le_add_self
  have hXe := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp (hX.of_le h1)
  have hYe := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp (hY.of_le h1)
  have hZe := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp (hZ 1)
  have hev : (fun y ↦ ⟪CovariantDerivative.leviCivitaConnection I M Y y (X y), Z y⟫) =ᶠ[𝓝 x]
      koszul X Y Z := by
    filter_upwards [hXe, hYe, hZe] with y hXy hYy hZy
    exact CovariantDerivative.leviCivitaConnection_apply_inner I
      (hXy.mdifferentiableAt one_ne_zero) (hYy.mdifferentiableAt one_ne_zero)
      (hZy.mdifferentiableAt one_ne_zero)
  exact (contMDiffAt_koszul hX hY (hZ _)).congr_of_eventuallyEq hev

end IntermediateCurvature
