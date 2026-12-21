module

public import RicciGeometry.Manifold.OpenRiemannian
public import IntermediateCurvature.Foundations.CurvatureLC
public import IntermediateCurvature.Statement.RiemannCurvatureApply
public import IntermediateCurvature.Statement.RicciGE

/-!
# Curvature of an open subset of a Riemannian manifold

Let `U : Opens M` be an open subset of a smooth Riemannian manifold `M`, with the restricted
Riemannian metric of `RicciGeometry.Manifold.OpenRiemannian`. This file shows that the curvature
of `U` is the curvature of `M`, and transfers Ricci lower bounds:

* `OpenSubset.mlieBracket_restrictSection`: the Lie bracket on `U` of restricted vector fields is
  the restriction of the Lie bracket on `M` (naturality of the bracket under the inclusion, whose
  derivative is the identity);
* `OpenSubset.leviCivitaConnection_restrictSection`: the Levi-Civita connection of `U` applied to
  the restriction of a field differentiable at `x.1` is the Levi-Civita connection of `M` (both
  sides are given by the Koszul formula, whose terms agree);
* `OpenSubset.riemannCurvature_eq`: `R_U(u, v)w` at `x` equals `R_M(u, v)w` at `x.1`;
* `OpenSubset.ricciGE_restrict`: `Ric_M ≥ κ` implies `Ric_U ≥ κ`.
-/

@[expose] public section

open Set Filter Bundle TopologicalSpace Manifold FiberBundle VectorField
open scoped Manifold Topology ContDiff RealInnerProductSpace

namespace RicciGeometry

namespace OpenSubset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The pullback of a vector field of `M` along the inclusion `U → M` is its restriction. -/
theorem mpullback_subtypeVal {U : Opens M} (V : (y : M) → TangentSpace I y) :
    mpullback I I (Subtype.val : U → M) V = restrictSection U V := by
  funext y
  simp only [mpullback, restrictSection_apply, mfderiv_subtypeVal]
  exact congrArg (fun L : E →L[ℝ] E ↦ L (V y)) (ContinuousLinearMap.inverse_id (R := ℝ) (M := E))

/-- The Lie bracket on `U` of restrictions of vector fields of `M` differentiable at `x.1` is
the Lie bracket on `M` at `x.1`. -/
theorem mlieBracket_restrictSection {U : Opens M} {V W : (y : M) → TangentSpace I y} (x : U)
    (hV : MDiffAt (T% V) (x : M)) (hW : MDiffAt (T% W) (x : M)) :
    mlieBracket I (restrictSection U V) (restrictSection U W) x = mlieBracket I V W x := by
  have : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (by simp [minSmoothness_of_isRCLikeNormedField])
  have : IsManifold I (minSmoothness ℝ 2) U :=
    IsManifold.of_le (n := ∞) (by simp [minSmoothness_of_isRCLikeNormedField])
  have h := mpullback_mlieBracket (I := I) (I' := I) (f := (Subtype.val : U → M)) (x₀ := x)
    (n := ∞) hV hW (contMDiff_subtype_val x) (by simp [minSmoothness_of_isRCLikeNormedField])
  rw [mpullback_subtypeVal, mpullback_subtypeVal, mpullback_subtypeVal] at h
  exact h.symm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Chain rule for `mvfderiv` along the inclusion `U → M`. -/
theorem mvfderiv_comp_subtypeVal {U : Opens M} {f : M → ℝ} (x : U)
    (hf : MDiffAt f (x : M)) :
    mvfderiv I (fun y : U ↦ f y) x = mvfderiv I f x := by
  unfold mvfderiv
  rw [mfderiv_comp_subtypeVal x hf]
  rfl

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The Levi-Civita connection of `U`, applied to the restriction of a vector field `σ` of `M`
differentiable at `y.1`, is the Levi-Civita connection of `M` applied to `σ` at `y.1`. -/
theorem leviCivitaConnection_restrictSection {U : Opens M} {σ : (y : M) → TangentSpace I y}
    (y : U) (hσ : MDiffAt (T% σ) (y : M)) (a : TangentSpace I y) :
    CovariantDerivative.leviCivitaConnection I U (restrictSection U σ) y a =
      CovariantDerivative.leviCivitaConnection I M σ y a := by
  obtain ⟨X, hXa, hX⟩ : ∃ X : (q : M) → TangentSpace I q,
      X y = a ∧ MDiffAt (T% X) (y : M) :=
    ⟨extend E (a : TangentSpace I (y : M)), extend_apply_self E _, mdifferentiableAt_extend I E _⟩
  apply ext_inner_right ℝ
  intro b
  obtain ⟨Z, hZb, hZ⟩ : ∃ Z : (q : M) → TangentSpace I q,
      Z y = b ∧ MDiffAt (T% Z) (y : M) :=
    ⟨extend E (b : TangentSpace I (y : M)), extend_apply_self E _, mdifferentiableAt_extend I E _⟩
  have hXU := (mdifferentiableAt_restrict_section_iff X y).2 hX
  have hσU := (mdifferentiableAt_restrict_section_iff σ y).2 hσ
  have hZU := (mdifferentiableAt_restrict_section_iff Z y).2 hZ
  rw [← hXa, ← hZb]
  have eU := CovariantDerivative.leviCivitaConnection_apply_inner I hXU hσU hZU
  have eM := CovariantDerivative.leviCivitaConnection_apply_inner I hX hσ hZ
  beta_reduce at eU eM
  refine Eq.trans eU (Eq.trans ?_ eM.symm)
  have d1 := mvfderiv_comp_subtypeVal (I := I) (U := U) (f := fun q ↦ inner ℝ (σ q) (Z q)) y
    (MDifferentiableAt.inner_bundle hσ hZ)
  have d2 := mvfderiv_comp_subtypeVal (I := I) (U := U) (f := fun q ↦ inner ℝ (Z q) (X q)) y
    (MDifferentiableAt.inner_bundle hZ hX)
  have d3 := mvfderiv_comp_subtypeVal (I := I) (U := U) (f := fun q ↦ inner ℝ (X q) (σ q)) y
    (MDifferentiableAt.inner_bundle hX hσ)
  have b1 := mlieBracket_restrictSection y hX hZ
  have b2 := mlieBracket_restrictSection y hσ hX
  have b3 := mlieBracket_restrictSection y hZ hσ
  rw [b1, b2, b3]
  erw [d1, d2, d3]
  rfl

section Curvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- **Curvature of an open subset.** The curvature tensor of `U` at `x` is the curvature tensor
of `M` at `x.1` (under `TangentSpace x = 𝔼 n = TangentSpace x.1`). -/
theorem riemannCurvature_eq (U : Opens M) (x : U) (u v w : TangentSpace 𝓘(ℝ, 𝔼 n) x) :
    IntermediateCurvature.riemannCurvature x u v w =
      IntermediateCurvature.riemannCurvature (x : M) u v w := by
  have h1M : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have h1U : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
      (fun x : U ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
    instIsContMDiffRiemannianBundle U
  set covU := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) U
  set covM := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M
  set X := extend (𝔼 n) (B := M) (E := TangentSpace 𝓘(ℝ, 𝔼 n)) (x := (x : M)) u with hXdef
  set Y := extend (𝔼 n) (B := M) (E := TangentSpace 𝓘(ℝ, 𝔼 n)) (x := (x : M)) v with hYdef
  set Z := extend (𝔼 n) (B := M) (E := TangentSpace 𝓘(ℝ, 𝔼 n)) (x := (x : M)) w with hZdef
  obtain ⟨hX2, hXe⟩ := IntermediateCurvature.extend_props (I := 𝓘(ℝ, 𝔼 n)) (x : M) u 2
  obtain ⟨hY2, hYe⟩ := IntermediateCurvature.extend_props (I := 𝓘(ℝ, 𝔼 n)) (x : M) v 2
  obtain ⟨hZ2, hZe⟩ := IntermediateCurvature.extend_props (I := 𝓘(ℝ, 𝔼 n)) (x : M) w 2
  have hXU : CMDiffAt 2 (T% (restrictSection U X)) x :=
    (contMDiffAt_restrict_section_iff X x).2 (by exact_mod_cast hX2)
  have hYU : CMDiffAt 2 (T% (restrictSection U Y)) x :=
    (contMDiffAt_restrict_section_iff Y x).2 (by exact_mod_cast hY2)
  have hZU : CMDiffAt 2 (T% (restrictSection U Z)) x :=
    (contMDiffAt_restrict_section_iff Z x).2 (by exact_mod_cast hZ2)
  have hR := IntermediateCurvature.riemannCurvature_apply (M := U) x hXU hYU hZU
  have hu : restrictSection U X x = u := extend_apply_self (𝔼 n) _
  have hv : restrictSection U Y x = v := extend_apply_self (𝔼 n) _
  have hw : restrictSection U Z x = w := extend_apply_self (𝔼 n) _
  rw [hu, hv, hw] at hR
  rw [hR]
  -- the inner derivatives `y ↦ ∇_{A y} Z` (for `A = X, Y`) restrict
  have hX1 : MDiffAt (T% X) (x : M) := hXe.self_of_nhds
  have hY1 : MDiffAt (T% Y) (x : M) := hYe.self_of_nhds
  have hZ1 : MDiffAt (T% Z) (x : M) := hZe.self_of_nhds
  have hZeU : ∀ᶠ y : U in 𝓝 x, MDiffAt (T% Z) (y : M) :=
    (continuous_subtype_val.tendsto x).eventually hZe
  have inner_term : ∀ A : (q : M) → TangentSpace 𝓘(ℝ, 𝔼 n) q, CMDiffAt 2 (T% A) (x : M) →
      covU (fun y ↦ covU (restrictSection U Z) y (restrictSection U A y)) x =
        covM (fun y ↦ covM Z y (A y)) x := by
    intro A hA2
    set S : (q : M) → TangentSpace 𝓘(ℝ, 𝔼 n) q := fun q ↦ covM Z q (A q)
    have hS : MDiffAt (T% S) (x : M) := by
      have h := IntermediateCurvature.contMDiffAt_leviCivitaConnection
        (I := 𝓘(ℝ, 𝔼 n)) (k := 1) (hA2.of_le (by norm_num)) (hZ2.of_le (by norm_num))
      exact h.mdifferentiableAt one_ne_zero
    have hSU : MDiffAt (T% (restrictSection U S)) x :=
      (mdifferentiableAt_restrict_section_iff S x).2 hS
    have hev : (fun y ↦ covU (restrictSection U Z) y (restrictSection U A y)) =ᶠ[𝓝 x]
        restrictSection U S := by
      filter_upwards [hZeU] with y hy
      exact leviCivitaConnection_restrictSection y hy _
    have hSU' : MDiffAt (T% (fun y ↦ covU (restrictSection U Z) y (restrictSection U A y))) x := by
      refine hSU.congr_of_eventuallyEq ?_
      filter_upwards [hev] with y hy
      exact congrArg (fun t ↦ (⟨y, t⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) U)) hy
    ext a
    rw [covU.isCovariantDerivativeOn.congr_of_eventuallyEq hSU' hSU Filter.univ_mem hev]
    exact leviCivitaConnection_restrictSection x hS a
  rw [inner_term Y (by exact_mod_cast hY2), inner_term X (by exact_mod_cast hX2),
    mlieBracket_restrictSection x hX1 hY1]
  have hlast := leviCivitaConnection_restrictSection (U := U) x hZ1 (mlieBracket 𝓘(ℝ, 𝔼 n) X Y x)
  erw [hlast]
  rfl

/-- **Ricci lower bounds restrict to open subsets.** If `Ric ≥ κ` on `M`, then `Ric ≥ κ` on every
open subset `U` (with the restricted metric). -/
theorem ricciGE_restrict (U : Opens M) {κ : ℝ} (h : IntermediateCurvature.RicciGE n M κ) :
    IntermediateCurvature.RicciGE n U κ := by
  intro x e v
  have hM := h (x : M) e v
  have hR : ∀ i, inner ℝ (IntermediateCurvature.riemannCurvature x v (e i) (e i)) v =
      inner ℝ (IntermediateCurvature.riemannCurvature (x : M) v (e i) (e i) :
        TangentSpace 𝓘(ℝ, 𝔼 n) (x : M)) v := by
    intro i
    rw [riemannCurvature_eq]
    rfl
  simp only [hR]
  exact hM

end Curvature

end OpenSubset

end RicciGeometry
