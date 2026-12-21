module

public import ReifenbergCheegerColding.Frozen.LocalCocycleModification
public import ReifenbergCheegerColding.Frozen.IndexedCocycle
public import ReifenbergCheegerColding.Calculus.IsometryCalculus
public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

public section
open scoped ContDiff
namespace ReifenbergCheegerColding

/-- The inner property of the sealed smooth local modification theorem at fixed
constants `C δ`; an internal abbreviation, not a source-facing definition. -/
def LocalModificationProperty (n P : ℕ) (hP : 2 ≤ P) (C δ : ℝ) : Prop :=
    ∀ (t r ε : ℝ) (ht : 0 < t) (hr : 2 ≤ r) (hε : 0 ≤ ε) (hsmall : ε < δ)
      (I : {I : (a b : Fin 3) → a ≠ b →
          (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
        ∀ (a b : Fin 3) (hab : a ≠ b), I b a hab.symm = (I a b hab).symm})
      (A : {A : (a b : Fin 3) → a ≠ b →
          (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) //
        ∀ (a b : Fin 3) (hab : a ≠ b), A b a hab.symm = (A a b hab).symm})
      (hsmooth : ∀ (a b : Fin 3) (hab : a ≠ b),
        ContDiff ℝ ∞ (I.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
      (happrox : ∀ (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
        (x : EuclideanSpace ℝ (Fin n)), x ∈ Metric.ball 0 (r * t) →
        ‖A.val c b hbc.symm (A.val b a hab.symm x) - A.val c a hac.symm x‖ ≤ ε * t)
      (hclose : ∀ (a b : Fin 3) (hab : a ≠ b) (x : EuclideanSpace ℝ (Fin n)),
        ‖I.val a b hab x - A.val a b hab x‖ ≤ ε * t ∧
        ‖fderiv ℝ (I.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
          fderiv ℝ (A.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖ ≤ ε ∧
        ‖fderiv ℝ (fderiv ℝ
          (I.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖ ≤ ε / t),
    ∃ L : {L : (a b : Fin 3) → a ≠ b →
        (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : Fin 3) (hab : a ≠ b), L b a hab.symm = (L a b hab).symm},
      (∀ (a b : Fin 3) (hab : a ≠ b),
        ContDiff ℝ ∞ (L.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) ∧
      L.val 1 0 (by decide) = I.val 1 0 (by decide) ∧
      L.val 2 0 (by decide) = I.val 2 0 (by decide) ∧
      (∀ y : EuclideanSpace ℝ (Fin n),
        y ∉ (I.val 1 0 (by decide) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ''
          Metric.ball 0 (r * t) →
        L.val 2 1 (by decide) y = I.val 2 1 (by decide) y) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), x ∈ Metric.ball 0 (r * t) →
        I.val 2 1 (by decide) (I.val 1 0 (by decide) x) = I.val 2 0 (by decide) x →
        L.val 2 1 (by decide) (I.val 1 0 (by decide) x) =
          I.val 2 1 (by decide) (I.val 1 0 (by decide) x)) ∧
      ReifenbergCheegerColding.indexed_cocycle n L
        ⟨(1 - 1 / (P : ℝ)) * r * t, by
          have hP' : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
          have hPpos : (0 : ℝ) < (P : ℝ) := by linarith only [hP']
          have hrpos : 0 < r := by linarith only [hr]
          have hfactor : 0 < 1 - 1 / (P : ℝ) := by
            apply sub_pos.mpr
            apply (div_lt_iff₀ hPpos).mpr
            linarith only [hP']
          exact mul_pos (mul_pos hfactor hrpos) ht⟩ ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        ‖L.val 2 1 (by decide) x - I.val 2 1 (by decide) x‖ ≤ C * ε * t ∧
        ‖fderiv ℝ (L.val 2 1 (by decide) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
          fderiv ℝ (I.val 2 1 (by decide) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖ ≤ C * ε ∧
        ‖fderiv ℝ (fderiv ℝ
            (L.val 2 1 (by decide) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x -
          fderiv ℝ (fderiv ℝ
            (I.val 2 1 (by decide) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖ ≤ C * ε / t ∧
        ‖L.val 1 2 (by decide) x - I.val 1 2 (by decide) x‖ ≤ C * ε * t ∧
        ‖fderiv ℝ (L.val 1 2 (by decide) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
          fderiv ℝ (I.val 1 2 (by decide) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖ ≤ C * ε ∧
        ‖fderiv ℝ (fderiv ℝ
            (L.val 1 2 (by decide) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x -
          fderiv ℝ (fderiv ℝ
            (I.val 1 2 (by decide) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖ ≤ C * ε / t)

theorem exists_localModificationProperty (n P : ℕ) (hP : 2 ≤ P) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ LocalModificationProperty n P hP C δ :=
  exists_smooth_local_cocycle_modification n P hP

/-- Restriction of a reciprocal edge-indexed family to a labelled triangle (H1). -/
@[expose] def triFamily {n : ℕ} {J : Type*} (G : SimpleGraph J)
    (F : {F : (a b : J) → G.Adj a b →
        (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : J) (hab : G.Adj a b), F b a hab.symm = (F a b hab).symm})
    (v : Fin 3 → J) (hv : ∀ a b : Fin 3, a ≠ b → G.Adj (v a) (v b)) :
    {I : (a b : Fin 3) → a ≠ b →
        (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : Fin 3) (hab : a ≠ b), I b a hab.symm = (I a b hab).symm} :=
  ⟨fun a b hab => F.val (v a) (v b) (hv a b hab), fun a b hab => F.property (v a) (v b) (hv a b hab)⟩

private abbrev RecipEquivFamily (n : ℕ) :=
  {I : (a b : Fin 3) → a ≠ b →
      (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
    ∀ (a b : Fin 3) (hab : a ≠ b), I b a hab.symm = (I a b hab).symm}

private abbrev RecipIsometryFamily (n : ℕ) :=
  {A : (a b : Fin 3) → a ≠ b →
      (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) //
    ∀ (a b : Fin 3) (hab : a ≠ b), A b a hab.symm = (A a b hab).symm}

private abbrev LocalModificationOutput {n P : ℕ} (hP : 2 ≤ P) (C : ℝ)
    (t r ε : ℝ) (ht : 0 < t) (hr : 2 ≤ r) (I : RecipEquivFamily n) : Prop :=
  ∃ L : RecipEquivFamily n,
    (∀ (i j : Fin 3) (hij : i ≠ j),
      ContDiff ℝ ∞ (L.val i j hij : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) ∧
    L.val 1 0 (by decide) = I.val 1 0 (by decide) ∧
    L.val 2 0 (by decide) = I.val 2 0 (by decide) ∧
    (∀ y : EuclideanSpace ℝ (Fin n),
      y ∉ (I.val 1 0 (by decide) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ''
        Metric.ball 0 (r * t) →
      L.val 2 1 (by decide) y = I.val 2 1 (by decide) y) ∧
    (∀ x : EuclideanSpace ℝ (Fin n), x ∈ Metric.ball 0 (r * t) →
      I.val 2 1 (by decide) (I.val 1 0 (by decide) x) = I.val 2 0 (by decide) x →
      L.val 2 1 (by decide) (I.val 1 0 (by decide) x) =
        I.val 2 1 (by decide) (I.val 1 0 (by decide) x)) ∧
    indexed_cocycle n L ⟨(1 - 1 / (P : ℝ)) * r * t, by
      have hP' : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
      have hPpos : (0 : ℝ) < (P : ℝ) := by linarith only [hP']
      have hrpos : 0 < r := by linarith only [hr]
      have hfactor : 0 < 1 - 1 / (P : ℝ) := by
        apply sub_pos.mpr
        apply (div_lt_iff₀ hPpos).mpr
        linarith only [hP']
      exact mul_pos (mul_pos hfactor hrpos) ht⟩ ∧
    (∀ x : EuclideanSpace ℝ (Fin n),
      ‖L.val 2 1 (by decide) x - I.val 2 1 (by decide) x‖ ≤ C * ε * t ∧
      ‖fderiv ℝ (L.val 2 1 (by decide) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
        fderiv ℝ (I.val 2 1 (by decide) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖ ≤ C * ε ∧
      ‖fderiv ℝ (fderiv ℝ (L.val 2 1 (by decide) :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x -
        fderiv ℝ (fderiv ℝ (I.val 2 1 (by decide) :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖ ≤ C * ε / t ∧
      ‖L.val 1 2 (by decide) x - I.val 1 2 (by decide) x‖ ≤ C * ε * t ∧
      ‖fderiv ℝ (L.val 1 2 (by decide) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
        fderiv ℝ (I.val 1 2 (by decide) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖ ≤ C * ε ∧
      ‖fderiv ℝ (fderiv ℝ (L.val 1 2 (by decide) :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x -
        fderiv ℝ (fderiv ℝ (I.val 1 2 (by decide) :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖ ≤ C * ε / t)

private def triIsometryFamily {n : ℕ} {J : Type*} (G : SimpleGraph J)
    (A : {A : (a b : J) → G.Adj a b →
        (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : J) (hab : G.Adj a b), A b a hab.symm = (A a b hab).symm})
    (v : Fin 3 → J) (hv : ∀ a b : Fin 3, a ≠ b → G.Adj (v a) (v b)) :
    RecipIsometryFamily n :=
  ⟨fun a b hab => A.val (v a) (v b) (hv a b hab),
    fun a b hab => A.property (v a) (v b) (hv a b hab)⟩

private noncomputable def graphTriangleFrame {J : Type*} (G : SimpleGraph J)
    (a b : J) (hab : G.Adj a b)
    {Q : J → Prop} (hw : ∃ w : J, G.Adj w a ∧ G.Adj w b ∧ Q w) :
    {v : Fin 3 → J // ∀ i j : Fin 3, i ≠ j → G.Adj (v i) (v j)} := by
  classical
  let w := Classical.choose hw
  have hwa := (Classical.choose_spec hw).1
  have hwb := (Classical.choose_spec hw).2.1
  let v : Fin 3 → J := ![w, b, a]
  refine ⟨v, ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact (hij rfl).elim
    | simpa [v] using hwb
    | simpa [v] using hwa
    | simpa [v] using G.adj_symm hwb
    | simpa [v] using G.adj_symm hab
    | simpa [v] using G.adj_symm hwa
    | simpa [v] using hab

private noncomputable def localAtInput {n : ℕ} {J : Type*} (G : SimpleGraph J)
    (F : {F : (a b : J) → G.Adj a b →
        (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : J) (hab : G.Adj a b), F b a hab.symm = (F a b hab).symm})
    (a b : J) (hab : G.Adj a b) {Q : J → Prop}
    (hw : ∃ w : J, G.Adj w a ∧ G.Adj w b ∧ Q w) :
    RecipEquivFamily n := by
  let T := graphTriangleFrame G a b hab hw
  exact triFamily G F T.val T.property

private noncomputable def localAtIsometryInput {n : ℕ} {J : Type*} (G : SimpleGraph J)
    (A : {A : (a b : J) → G.Adj a b →
        (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : J) (hab : G.Adj a b), A b a hab.symm = (A a b hab).symm})
    (a b : J) (hab : G.Adj a b) {Q : J → Prop}
    (hw : ∃ w : J, G.Adj w a ∧ G.Adj w b ∧ Q w) :
    RecipIsometryFamily n := by
  let T := graphTriangleFrame G a b hab hw
  exact triIsometryFamily G A T.val T.property

private theorem localAtSmooth {n : ℕ} {J : Type*} (G : SimpleGraph J)
    (F : {F : (a b : J) → G.Adj a b →
        (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : J) (hab : G.Adj a b), F b a hab.symm = (F a b hab).symm})
    (a b : J) (hab : G.Adj a b) {Q : J → Prop}
    (hw : ∃ w : J, G.Adj w a ∧ G.Adj w b ∧ Q w)
    (hFsmooth : ∀ (a b : J) (hab : G.Adj a b),
      ContDiff ℝ ∞ (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) :
    ∀ (i j : Fin 3) (hij : i ≠ j),
      ContDiff ℝ ∞ ((localAtInput G F a b hab hw).val i j hij :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  intro i j hij
  let T := graphTriangleFrame G a b hab hw
  exact hFsmooth (T.val i) (T.val j) (T.property i j hij)

private theorem localAtApprox {n : ℕ} {J : Type*} (G : SimpleGraph J)
    (A : {A : (a b : J) → G.Adj a b →
        (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : J) (hab : G.Adj a b), A b a hab.symm = (A a b hab).symm})
    (r t ε : ℝ)
    (hAapprox : ∀ (j₁ j₂ j₃ : J) (h₂₁ : G.Adj j₂ j₁) (h₃₂ : G.Adj j₃ j₂)
      (h₃₁ : G.Adj j₃ j₁) (x : EuclideanSpace ℝ (Fin n)),
      x ∈ Metric.ball 0 (r * t) →
      ‖A.val j₃ j₂ h₃₂ (A.val j₂ j₁ h₂₁ x) - A.val j₃ j₁ h₃₁ x‖ ≤ ε * t)
    (a b : J) (hab : G.Adj a b) {Q : J → Prop}
    (hw : ∃ w : J, G.Adj w a ∧ G.Adj w b ∧ Q w) :
    ∀ (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
      (x : EuclideanSpace ℝ (Fin n)), x ∈ Metric.ball 0 (r * t) →
      ‖(localAtIsometryInput G A a b hab hw).val k j hjk.symm
          ((localAtIsometryInput G A a b hab hw).val j i hij.symm x) -
        (localAtIsometryInput G A a b hab hw).val k i hik.symm x‖ ≤ ε * t := by
  let T := graphTriangleFrame G a b hab hw
  intro i j k hij hjk hik x hx
  exact hAapprox (T.val i) (T.val j) (T.val k)
    (T.property j i hij.symm) (T.property k j hjk.symm) (T.property k i hik.symm) x hx

private theorem localAtClose {n : ℕ} {J : Type*} (G : SimpleGraph J)
    (A : {A : (a b : J) → G.Adj a b →
        (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : J) (hab : G.Adj a b), A b a hab.symm = (A a b hab).symm})
    (F : {F : (a b : J) → G.Adj a b →
        (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : J) (hab : G.Adj a b), F b a hab.symm = (F a b hab).symm})
    (ε t : ℝ)
    (hFclose : ∀ (a b : J) (hab : G.Adj a b) (x : EuclideanSpace ℝ (Fin n)),
      ‖F.val a b hab x - A.val a b hab x‖ ≤ ε * t ∧
      ‖fderiv ℝ (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
        fderiv ℝ (A.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ
        (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖ ≤ ε / t)
    (a b : J) (hab : G.Adj a b) {Q : J → Prop}
    (hw : ∃ w : J, G.Adj w a ∧ G.Adj w b ∧ Q w) :
    ∀ (i j : Fin 3) (hij : i ≠ j) (x : EuclideanSpace ℝ (Fin n)),
      ‖(localAtInput G F a b hab hw).val i j hij x -
          (localAtIsometryInput G A a b hab hw).val i j hij x‖ ≤ ε * t ∧
      ‖fderiv ℝ ((localAtInput G F a b hab hw).val i j hij :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
        fderiv ℝ ((localAtIsometryInput G A a b hab hw).val i j hij :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ ((localAtInput G F a b hab hw).val i j hij :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖ ≤ ε / t := by
  let T := graphTriangleFrame G a b hab hw
  intro i j hij x
  exact hFclose (T.val i) (T.val j) (T.property i j hij) x

private theorem localAtResult {n P : ℕ} (hP : 2 ≤ P) (C δ : ℝ)
    (hlocal : LocalModificationProperty n P hP C δ)
    {J : Type*} (G : SimpleGraph J)
    (A : {A : (a b : J) → G.Adj a b →
        (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : J) (hab : G.Adj a b), A b a hab.symm = (A a b hab).symm})
    (F : {F : (a b : J) → G.Adj a b →
        (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : J) (hab : G.Adj a b), F b a hab.symm = (F a b hab).symm})
    (t r ε : ℝ) (ht : 0 < t) (hr : 2 ≤ r) (hε : 0 ≤ ε) (hsmall : ε < δ)
    (hFsmooth : ∀ (a b : J) (hab : G.Adj a b),
      ContDiff ℝ ∞ (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
    (hFclose : ∀ (a b : J) (hab : G.Adj a b) (x : EuclideanSpace ℝ (Fin n)),
      ‖F.val a b hab x - A.val a b hab x‖ ≤ ε * t ∧
      ‖fderiv ℝ (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
        fderiv ℝ (A.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ
        (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖ ≤ ε / t)
    (hAapprox : ∀ (j₁ j₂ j₃ : J) (h₂₁ : G.Adj j₂ j₁) (h₃₂ : G.Adj j₃ j₂)
      (h₃₁ : G.Adj j₃ j₁) (x : EuclideanSpace ℝ (Fin n)),
      x ∈ Metric.ball 0 (r * t) →
      ‖A.val j₃ j₂ h₃₂ (A.val j₂ j₁ h₂₁ x) - A.val j₃ j₁ h₃₁ x‖ ≤ ε * t)
    (a b : J) (hab : G.Adj a b) {Q : J → Prop}
    (hw : ∃ w : J, G.Adj w a ∧ G.Adj w b ∧ Q w) :
    LocalModificationOutput hP C t r ε ht hr (localAtInput G F a b hab hw) := by
  unfold LocalModificationProperty at hlocal
  exact hlocal t r ε ht hr hε hsmall (localAtInput G F a b hab hw)
    (localAtIsometryInput G A a b hab hw)
    (localAtSmooth G F a b hab hw hFsmooth)
    (localAtApprox G A r t ε hAapprox a b hab hw)
    (localAtClose G A F ε t hFclose a b hab hw)

private noncomputable def localAt {n P : ℕ} (hP : 2 ≤ P) (C δ : ℝ)
    (hlocal : LocalModificationProperty n P hP C δ)
    {J : Type*} (G : SimpleGraph J)
    (A : {A : (a b : J) → G.Adj a b →
        (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : J) (hab : G.Adj a b), A b a hab.symm = (A a b hab).symm})
    (F : {F : (a b : J) → G.Adj a b →
        (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : J) (hab : G.Adj a b), F b a hab.symm = (F a b hab).symm})
    (t r ε : ℝ) (ht : 0 < t) (hr : 2 ≤ r) (hε : 0 ≤ ε) (hsmall : ε < δ)
    (hFsmooth : ∀ (a b : J) (hab : G.Adj a b),
      ContDiff ℝ ∞ (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
    (hFclose : ∀ (a b : J) (hab : G.Adj a b) (x : EuclideanSpace ℝ (Fin n)),
      ‖F.val a b hab x - A.val a b hab x‖ ≤ ε * t ∧
      ‖fderiv ℝ (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
        fderiv ℝ (A.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ
        (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖ ≤ ε / t)
    (hAapprox : ∀ (j₁ j₂ j₃ : J) (h₂₁ : G.Adj j₂ j₁) (h₃₂ : G.Adj j₃ j₂)
      (h₃₁ : G.Adj j₃ j₁) (x : EuclideanSpace ℝ (Fin n)),
      x ∈ Metric.ball 0 (r * t) →
      ‖A.val j₃ j₂ h₃₂ (A.val j₂ j₁ h₂₁ x) - A.val j₃ j₁ h₃₁ x‖ ≤ ε * t)
    (a b : J) (hab : G.Adj a b) {Q : J → Prop}
    (hw : ∃ w : J, G.Adj w a ∧ G.Adj w b ∧ Q w) :
    RecipEquivFamily n :=
  Classical.choose (localAtResult hP C δ hlocal G A F t r ε ht hr hε hsmall
    hFsmooth hFclose hAapprox a b hab hw)

private def orderedTriangle {J : Type*} (G : SimpleGraph J) {N : ℕ} (c : J → Fin N)
    (a₁ a₂ a₃ : Fin N) (a b : J) : Prop :=
  c a = a₃ ∧ c b = a₂ ∧ ∃ w : J, G.Adj w a ∧ G.Adj w b ∧ c w = a₁

/-- One step of the corrected Theorem 7.5 algorithm (graph nodes #step-construction,
#step-lemma77-application, #out-bound, #out-support, #out-preservation, #out-cocycle,
#smooth-reciprocal-step): modify simultaneously every upper edge of colour pair
`{a₂, a₃}` lying in a triangle of colours `(a₁, a₂, a₃)`. -/
theorem global_modification_step
    (n P : ℕ) (hP : 2 ≤ P) (C₁ δ₁ : ℝ) (hC₁ : 0 < C₁)
    (hlocal : LocalModificationProperty n P hP C₁ δ₁)
    {J : Type*} (G : SimpleGraph J) (N : ℕ) (c : J → Fin N)
    (hproper : ∀ a b : J, G.Adj a b → c a ≠ c b)
    (hnbr : ∀ a : J, Set.InjOn c (G.neighborSet a))
    (A : {A : (a b : J) → G.Adj a b →
        (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : J) (hab : G.Adj a b), A b a hab.symm = (A a b hab).symm})
    (F : {F : (a b : J) → G.Adj a b →
        (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : J) (hab : G.Adj a b), F b a hab.symm = (F a b hab).symm})
    (t r ε : ℝ) (ht : 0 < t) (hr : 2 ≤ r) (hε : 0 ≤ ε) (hsmall : ε < δ₁)
    (hFsmooth : ∀ (a b : J) (hab : G.Adj a b),
      ContDiff ℝ ∞ (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
    (hFclose : ∀ (a b : J) (hab : G.Adj a b) (x : EuclideanSpace ℝ (Fin n)),
      ‖F.val a b hab x - A.val a b hab x‖ ≤ ε * t ∧
      ‖fderiv ℝ (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
        fderiv ℝ (A.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ
        (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖ ≤ ε / t)
    (hAapprox : ∀ (j₁ j₂ j₃ : J) (h₂₁ : G.Adj j₂ j₁) (h₃₂ : G.Adj j₃ j₂) (h₃₁ : G.Adj j₃ j₁)
      (x : EuclideanSpace ℝ (Fin n)), x ∈ Metric.ball 0 (r * t) →
      ‖A.val j₃ j₂ h₃₂ (A.val j₂ j₁ h₂₁ x) - A.val j₃ j₁ h₃₁ x‖ ≤ ε * t)
    (a₁ a₂ a₃ : Fin N) (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃) :
    ∃ F' : {F : (a b : J) → G.Adj a b →
        (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : J) (hab : G.Adj a b), F b a hab.symm = (F a b hab).symm},
      (∀ (a b : J) (hab : G.Adj a b),
        ContDiff ℝ ∞ (F'.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) ∧
      (∀ (a b : J) (hab : G.Adj a b),
        ¬ ((c a = a₂ ∧ c b = a₃) ∨ (c a = a₃ ∧ c b = a₂)) → F'.val a b hab = F.val a b hab) ∧
      (∀ (a b : J) (hab : G.Adj a b),
        (¬ ∃ w : J, G.Adj w a ∧ G.Adj w b ∧ c w = a₁) → F'.val a b hab = F.val a b hab) ∧
      (∀ (a b : J) (hab : G.Adj a b) (x : EuclideanSpace ℝ (Fin n)),
        ‖F'.val a b hab x - F.val a b hab x‖ ≤ C₁ * ε * t ∧
        ‖fderiv ℝ (F'.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
          fderiv ℝ (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖
            ≤ C₁ * ε ∧
        ‖fderiv ℝ (fderiv ℝ
            (F'.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x -
          fderiv ℝ (fderiv ℝ
            (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖
            ≤ C₁ * ε / t) ∧
      (∀ (v : Fin 3 → J) (hv : ∀ a b : Fin 3, a ≠ b → G.Adj (v a) (v b)),
        c (v 0) = a₁ → c (v 1) = a₂ → c (v 2) = a₃ →
        (∀ y : EuclideanSpace ℝ (Fin n),
          y ∉ (F.val (v 1) (v 0) (hv 1 0 (by decide)) :
            EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) '' Metric.ball 0 (r * t) →
          F'.val (v 2) (v 1) (hv 2 1 (by decide)) y = F.val (v 2) (v 1) (hv 2 1 (by decide)) y) ∧
        (∀ x : EuclideanSpace ℝ (Fin n), x ∈ Metric.ball 0 (r * t) →
          F.val (v 2) (v 1) (hv 2 1 (by decide)) (F.val (v 1) (v 0) (hv 1 0 (by decide)) x) =
            F.val (v 2) (v 0) (hv 2 0 (by decide)) x →
          F'.val (v 2) (v 1) (hv 2 1 (by decide)) (F.val (v 1) (v 0) (hv 1 0 (by decide)) x) =
            F.val (v 2) (v 1) (hv 2 1 (by decide)) (F.val (v 1) (v 0) (hv 1 0 (by decide)) x)) ∧
        ∀ hρ : 0 < (1 - 1 / (P : ℝ)) * r * t,
          indexed_cocycle n (triFamily G F' v hv) ⟨(1 - 1 / (P : ℝ)) * r * t, hρ⟩) := by
  classical
  let tri := orderedTriangle G c a₁ a₂ a₃
  let edge := fun (a b : J) (hab : G.Adj a b) =>
    if h : tri a b then
      (localAt hP C₁ δ₁ hlocal G A F t r ε ht hr hε hsmall
        hFsmooth hFclose hAapprox a b hab h.2.2).val 2 1 (by decide)
    else if h : tri b a then
      (localAt hP C₁ δ₁ hlocal G A F t r ε ht hr hε hsmall
        hFsmooth hFclose hAapprox b a hab.symm h.2.2).val 1 2 (by decide)
    else F.val a b hab
  have hneq23 : a₂ ≠ a₃ := ne_of_lt h₂₃
  have hrec : ∀ (a b : J) (hab : G.Adj a b),
      edge b a hab.symm = (edge a b hab).symm := by
    intro a b hab
    by_cases hab₁ : tri a b
    · have hba : ¬ tri b a := by
        intro hba
        exact hneq23 (hab₁.2.1.symm.trans hba.1)
      simpa [edge, hab₁, hba] using
        (localAt hP C₁ δ₁ hlocal G A F t r ε ht hr hε hsmall
          hFsmooth hFclose hAapprox a b hab hab₁.2.2).property 2 1 (by decide)
    · by_cases hba : tri b a
      · have hab' : ¬ tri a b := by
          intro hh
          exact hneq23 (hh.2.1.symm.trans hba.1)
        simpa [edge, hab', hba] using
          (localAt hP C₁ δ₁ hlocal G A F t r ε ht hr hε hsmall
            hFsmooth hFclose hAapprox b a hab.symm hba.2.2).property 1 2 (by decide)
      · simpa [edge, hab₁, hba] using F.property a b hab
  let F' : {F : (a b : J) → G.Adj a b →
      (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
    ∀ (a b : J) (hab : G.Adj a b), F b a hab.symm = (F a b hab).symm} :=
    ⟨edge, hrec⟩
  have hedge_unmodified : ∀ (a b : J) (hab : G.Adj a b),
      ¬ tri a b → ¬ tri b a → edge a b hab = F.val a b hab := by
    intro a b hab ha hb
    simp [edge, ha, hb]
  have hCε : 0 ≤ C₁ * ε := mul_nonneg (le_of_lt hC₁) hε
  have hCεt : 0 ≤ C₁ * ε * t := mul_nonneg hCε (le_of_lt ht)
  have hCεdivt : 0 ≤ C₁ * ε / t := div_nonneg hCε (le_of_lt ht)
  refine ⟨F', ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    by_cases hab₁ : tri a b
    · have hba : ¬ tri b a := by
        intro hba
        exact hneq23 (hab₁.2.1.symm.trans hba.1)
      have hs := Classical.choose_spec (localAtResult hP C₁ δ₁ hlocal G A F t r ε ht hr hε hsmall
        hFsmooth hFclose hAapprox a b hab hab₁.2.2)
      rcases hs with ⟨hsmooth, _, _, _, _, _, _⟩
      simpa only [ne_eq, localAt, Fin.isValue, Set.mem_image_equiv, Metric.mem_ball, dist_zero_right,
        not_lt, one_div, hab₁, ↓reduceDIte, F', edge] using hsmooth 2 1 (by decide)
    · by_cases hba : tri b a
      · have hab' : ¬ tri a b := by
          intro hh
          exact hneq23 (hh.2.1.symm.trans hba.1)
        have hs := Classical.choose_spec (localAtResult hP C₁ δ₁ hlocal G A F t r ε ht hr hε hsmall
          hFsmooth hFclose hAapprox b a hab.symm hba.2.2)
        rcases hs with ⟨hsmooth, _, _, _, _, _, _⟩
        simpa only [ne_eq, localAt, Fin.isValue, Set.mem_image_equiv, Metric.mem_ball, dist_zero_right,
          not_lt, one_div, hab', ↓reduceDIte, hba, F', edge] using hsmooth 1 2 (by decide)
      · have hsmooth := hFsmooth a b hab
        simpa [F', hedge_unmodified a b hab hab₁ hba] using hsmooth
  · intro a b hab hcolour
    have hab₁ : ¬ tri a b := by
      intro h
      exact hcolour (Or.inr ⟨h.1, h.2.1⟩)
    have hba : ¬ tri b a := by
      intro h
      exact hcolour (Or.inl ⟨h.2.1, h.1⟩)
    simp only [hedge_unmodified a b hab hab₁ hba, F']
  · intro a b hab hno
    have hab₁ : ¬ tri a b := by
      intro h
      exact hno h.2.2
    have hba : ¬ tri b a := by
      intro h
      rcases h.2.2 with ⟨w, hwb, hwa, hwc⟩
      exact hno ⟨w, hwa, hwb, hwc⟩
    simp only [hedge_unmodified a b hab hab₁ hba, F']
  · intro a b hab x
    by_cases hab₁ : tri a b
    · have hba : ¬ tri b a := by
        intro hba
        exact hneq23 (hab₁.2.1.symm.trans hba.1)
      let R := localAtResult hP C₁ δ₁ hlocal G A F t r ε ht hr hε hsmall
        hFsmooth hFclose hAapprox a b hab hab₁.2.2
      let D := Classical.choose R
      let I := localAtInput G F a b hab hab₁.2.2
      have hI21 : I.val 2 1 (by decide) = F.val a b hab := by
        rfl
      have hs := Classical.choose_spec R
      rcases hs with ⟨_, _, _, _, _, _, hbounds⟩
      rcases hbounds x with ⟨hval, hderiv, hsecond, _, _, _⟩
      change ‖D.val 2 1 (by decide) x - I.val 2 1 (by decide) x‖ ≤ C₁ * ε * t at hval
      change ‖fderiv ℝ (D.val 2 1 (by decide) : EuclideanSpace ℝ (Fin n) →
          EuclideanSpace ℝ (Fin n)) x -
        fderiv ℝ (I.val 2 1 (by decide) : EuclideanSpace ℝ (Fin n) →
          EuclideanSpace ℝ (Fin n)) x‖ ≤ C₁ * ε at hderiv
      change ‖fderiv ℝ (fderiv ℝ (D.val 2 1 (by decide) :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x -
        fderiv ℝ (fderiv ℝ (I.val 2 1 (by decide) :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖ ≤ C₁ * ε / t at hsecond
      have hEdge : edge a b hab = D.val 2 1 (by decide) := by
        simp only [ne_eq, localAt, Fin.isValue, Set.mem_image_equiv, Metric.mem_ball, dist_zero_right,
          not_lt, one_div, hab₁, ↓reduceDIte, edge, D]
      have hvalF : ‖D.val 2 1 (by decide) x - F.val a b hab x‖ ≤ C₁ * ε * t := by
        simpa only [hI21] using hval
      have hderivF :
          ‖fderiv ℝ (D.val 2 1 (by decide) : EuclideanSpace ℝ (Fin n) →
              EuclideanSpace ℝ (Fin n)) x -
            fderiv ℝ (F.val a b hab : EuclideanSpace ℝ (Fin n) →
              EuclideanSpace ℝ (Fin n)) x‖ ≤ C₁ * ε := by
        simpa only [hI21] using hderiv
      have hsecondF :
          ‖fderiv ℝ (fderiv ℝ (D.val 2 1 (by decide) :
              EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x -
            fderiv ℝ (fderiv ℝ (F.val a b hab :
              EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖ ≤ C₁ * ε / t := by
        simpa only [hI21] using hsecond
      constructor
      · change ‖edge a b hab x - F.val a b hab x‖ ≤ C₁ * ε * t
        rw [hEdge]
        exact hvalF
      · constructor
        · change ‖fderiv ℝ (edge a b hab : EuclideanSpace ℝ (Fin n) →
              EuclideanSpace ℝ (Fin n)) x -
            fderiv ℝ (F.val a b hab : EuclideanSpace ℝ (Fin n) →
              EuclideanSpace ℝ (Fin n)) x‖ ≤ C₁ * ε
          rw [hEdge]
          exact hderivF
        · change ‖fderiv ℝ (fderiv ℝ (edge a b hab :
              EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x -
            fderiv ℝ (fderiv ℝ (F.val a b hab :
              EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖ ≤ C₁ * ε / t
          rw [hEdge]
          exact hsecondF
    · by_cases hba : tri b a
      · have hab' : ¬ tri a b := by
          intro hh
          exact hneq23 (hh.2.1.symm.trans hba.1)
        let R := localAtResult hP C₁ δ₁ hlocal G A F t r ε ht hr hε hsmall
          hFsmooth hFclose hAapprox b a hab.symm hba.2.2
        let D := Classical.choose R
        let I := localAtInput G F b a hab.symm hba.2.2
        have hI21 : I.val 2 1 (by decide) = F.val b a hab.symm := by
          rfl
        have hI12 : I.val 1 2 (by decide) = F.val a b hab := by
          rw [I.property 2 1 (by decide), hI21, F.property a b hab]
          simp
        have hs := Classical.choose_spec R
        rcases hs with ⟨_, _, _, _, _, _, hbounds⟩
        rcases hbounds x with ⟨_, _, _, hrevval, hrevderiv, hrevsecond⟩
        change ‖D.val 1 2 (by decide) x - I.val 1 2 (by decide) x‖ ≤ C₁ * ε * t at hrevval
        change ‖fderiv ℝ (D.val 1 2 (by decide) : EuclideanSpace ℝ (Fin n) →
            EuclideanSpace ℝ (Fin n)) x -
          fderiv ℝ (I.val 1 2 (by decide) : EuclideanSpace ℝ (Fin n) →
            EuclideanSpace ℝ (Fin n)) x‖ ≤ C₁ * ε at hrevderiv
        change ‖fderiv ℝ (fderiv ℝ (D.val 1 2 (by decide) :
            EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x -
          fderiv ℝ (fderiv ℝ (I.val 1 2 (by decide) :
            EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖ ≤ C₁ * ε / t at hrevsecond
        have hEdge : edge a b hab = D.val 1 2 (by decide) := by
          simp only [ne_eq, localAt, Fin.isValue, Set.mem_image_equiv, Metric.mem_ball,
            dist_zero_right, not_lt, one_div, hab', ↓reduceDIte, hba, edge, D]
        have hrevvalF : ‖D.val 1 2 (by decide) x - F.val a b hab x‖ ≤ C₁ * ε * t := by
          simpa only [hI12] using hrevval
        have hrevderivF :
            ‖fderiv ℝ (D.val 1 2 (by decide) : EuclideanSpace ℝ (Fin n) →
                EuclideanSpace ℝ (Fin n)) x -
              fderiv ℝ (F.val a b hab : EuclideanSpace ℝ (Fin n) →
                EuclideanSpace ℝ (Fin n)) x‖ ≤ C₁ * ε := by
          simpa only [hI12] using hrevderiv
        have hrevsecondF :
            ‖fderiv ℝ (fderiv ℝ (D.val 1 2 (by decide) :
                EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x -
              fderiv ℝ (fderiv ℝ (F.val a b hab :
                EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖ ≤ C₁ * ε / t := by
          simpa only [hI12] using hrevsecond
        constructor
        · change ‖edge a b hab x - F.val a b hab x‖ ≤ C₁ * ε * t
          rw [hEdge]
          exact hrevvalF
        · constructor
          · change ‖fderiv ℝ (edge a b hab : EuclideanSpace ℝ (Fin n) →
                EuclideanSpace ℝ (Fin n)) x -
              fderiv ℝ (F.val a b hab : EuclideanSpace ℝ (Fin n) →
                EuclideanSpace ℝ (Fin n)) x‖ ≤ C₁ * ε
            rw [hEdge]
            exact hrevderivF
          · change ‖fderiv ℝ (fderiv ℝ (edge a b hab :
                EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x -
              fderiv ℝ (fderiv ℝ (F.val a b hab :
                EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖ ≤ C₁ * ε / t
            rw [hEdge]
            exact hrevsecondF
      · have hF' : F'.val a b hab = F.val a b hab :=
          hedge_unmodified a b hab hab₁ hba
        rw [hF']
        constructor
        · simpa only [sub_self, norm_zero] using hCεt
        · constructor
          · simpa only [sub_self, norm_zero] using hCε
          · let H := fderiv ℝ (fderiv ℝ (F.val a b hab :
                EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x
            have hsub : H - H = (0 : _) := sub_eq_zero.mpr (rfl : H = H)
            have hnorm0 :
                ‖(0 : EuclideanSpace ℝ (Fin n) →L[ℝ]
                    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ = 0 :=
              norm_zero (E := EuclideanSpace ℝ (Fin n) →L[ℝ]
                EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
            calc
              ‖H - H‖ = ‖(0 : _)‖ := congrArg norm hsub
              _ = 0 := hnorm0
              _ ≤ C₁ * ε / t := hCεdivt
  · intro v hv hc0 hc1 hc2
    let hw : ∃ w : J, G.Adj w (v 2) ∧ G.Adj w (v 1) ∧ c w = a₁ :=
      ⟨v 0, hv 0 2 (by decide), hv 0 1 (by decide), hc0⟩
    let R := localAtResult hP C₁ δ₁ hlocal G A F t r ε ht hr hε hsmall
      hFsmooth hFclose hAapprox (v 2) (v 1) (hv 2 1 (by decide)) hw
    let D := Classical.choose R
    let I := localAtInput G F (v 2) (v 1) (hv 2 1 (by decide)) hw
    have hI21 : I.val 2 1 (by decide) = F.val (v 2) (v 1) (hv 2 1 (by decide)) := by
      rfl
    have hchosen : Classical.choose hw = v 0 := by
      have hchooseSpec := Classical.choose_spec hw
      have hmem : Classical.choose hw ∈ G.neighborSet (v 1) :=
        (G.mem_neighborSet (v 1) (Classical.choose hw)).2 (G.adj_symm hchooseSpec.2.1)
      have hzero : v 0 ∈ G.neighborSet (v 1) :=
        (G.mem_neighborSet (v 1) (v 0)).2 (hv 1 0 (by decide))
      have hcolour : c (Classical.choose hw) = c (v 0) := hchooseSpec.2.2.trans hc0.symm
      exact hnbr (v 1) hmem hzero hcolour
    let T := graphTriangleFrame G (v 2) (v 1) (hv 2 1 (by decide)) hw
    have hframe : T.val = v := by
      change ![Classical.choose hw, v 1, v 2] = v
      funext i
      fin_cases i
      · simp [hchosen]
      · simp
      · simp
    have hI : I = triFamily G F v hv := by
      change triFamily G F T.val T.property = triFamily G F v hv
      have hT : T = ⟨v, hv⟩ := Subtype.ext hframe
      rw [hT]
    have hneq13 : a₁ ≠ a₃ := by
      intro h
      apply hproper (v 0) (v 2) (hv 0 2 (by decide))
      rw [hc0, hc2, h]
    have hneq12 : a₁ ≠ a₂ := ne_of_lt h₁₂
    have hordered21 : tri (v 2) (v 1) := ⟨hc2, hc1, hw⟩
    have hnot12 : ¬ tri (v 1) (v 2) := by
      intro h
      exact hneq23 (hc1.symm.trans h.1)
    have hLspec := Classical.choose_spec R
    rcases hLspec with ⟨_, hL10, hL20, hLsupport, hLpres, hLcocycle, _⟩
    have hL10I : D.val 1 0 (by decide) = I.val 1 0 (by decide) := hL10
    have hL20I : D.val 2 0 (by decide) = I.val 2 0 (by decide) := hL20
    have hD : localAt hP C₁ δ₁ hlocal G A F t r ε ht hr hε hsmall
        hFsmooth hFclose hAapprox (v 2) (v 1) (hv 2 1 (by decide)) hw = D := rfl
    have hI10 : I.val 1 0 (by decide) = F.val (v 1) (v 0) (hv 1 0 (by decide)) := by
      rw [hI]
      rfl
    have hI20 : I.val 2 0 (by decide) = F.val (v 2) (v 0) (hv 2 0 (by decide)) := by
      rw [hI]
      rfl
    have hL10F : D.val 1 0 (by decide) = F.val (v 1) (v 0) (hv 1 0 (by decide)) :=
      hL10I.trans hI10
    have hL20F : D.val 2 0 (by decide) = F.val (v 2) (v 0) (hv 2 0 (by decide)) :=
      hL20I.trans hI20
    have hE21 : edge (v 2) (v 1) (hv 2 1 (by decide)) = D.val 2 1 (by decide) := by
      unfold edge
      rw [dite_eq_left hordered21]
      exact congrArg (fun L => L.val 2 1 (by decide)) hD
    have hE12 : edge (v 1) (v 2) (hv 1 2 (by decide)) = D.val 1 2 (by decide) := by
      calc
        edge (v 1) (v 2) (hv 1 2 (by decide)) =
            (edge (v 2) (v 1) (hv 2 1 (by decide))).symm := by
          simpa using hrec (v 2) (v 1) (hv 2 1 (by decide))
        _ = (D.val 2 1 (by decide)).symm := congrArg Equiv.symm hE21
        _ = D.val 1 2 (by decide) := (D.property 2 1 (by decide)).symm
    have hE10 : edge (v 1) (v 0) (hv 1 0 (by decide)) =
        F.val (v 1) (v 0) (hv 1 0 (by decide)) := by
      apply hedge_unmodified
      · simp [tri, orderedTriangle, hc1, hneq23]
      · simp [tri, orderedTriangle, hc0, hneq13]
    have hE01 : edge (v 0) (v 1) (hv 0 1 (by decide)) =
        F.val (v 0) (v 1) (hv 0 1 (by decide)) := by
      apply hedge_unmodified
      · simp [tri, orderedTriangle, hc0, hneq13]
      · simp [tri, orderedTriangle, hc1, hc0, hneq12]
    have hE20 : edge (v 2) (v 0) (hv 2 0 (by decide)) =
        F.val (v 2) (v 0) (hv 2 0 (by decide)) := by
      apply hedge_unmodified
      · simp [tri, orderedTriangle, hc2, hc0, hneq12]
      · simp [tri, orderedTriangle, hc0, hneq13]
    have hE02 : edge (v 0) (v 2) (hv 0 2 (by decide)) =
        F.val (v 0) (v 2) (hv 0 2 (by decide)) := by
      apply hedge_unmodified
      · simp [tri, orderedTriangle, hc0, hneq13]
      · simp [tri, orderedTriangle, hc2, hc0, hneq12]
    have hL01F : D.val 0 1 (by decide) = F.val (v 0) (v 1) (hv 0 1 (by decide)) := by
      calc
        D.val 0 1 (by decide) = (D.val 1 0 (by decide)).symm := D.property 1 0 (by decide)
        _ = (F.val (v 1) (v 0) (hv 1 0 (by decide))).symm := congrArg Equiv.symm hL10F
        _ = F.val (v 0) (v 1) (hv 0 1 (by decide)) := by
          rw [F.property (v 0) (v 1) (hv 0 1 (by decide))]
          simp
    have hL02F : D.val 0 2 (by decide) = F.val (v 0) (v 2) (hv 0 2 (by decide)) := by
      calc
        D.val 0 2 (by decide) = (D.val 2 0 (by decide)).symm := D.property 2 0 (by decide)
        _ = (F.val (v 2) (v 0) (hv 2 0 (by decide))).symm := congrArg Equiv.symm hL20F
        _ = F.val (v 0) (v 2) (hv 0 2 (by decide)) := by
          rw [F.property (v 0) (v 2) (hv 0 2 (by decide))]
          simp
    have htriangleFamily : triFamily G F' v hv = D := by
      apply Subtype.ext
      funext i j hij
      fin_cases i <;> fin_cases j
      all_goals
        first
        | exact (hij rfl).elim
        | simpa [triFamily, F'] using hE01.trans hL01F.symm
        | simpa [triFamily, F'] using hE02.trans hL02F.symm
        | simpa [triFamily, F'] using hE10.trans hL10F.symm
        | simpa [triFamily, F'] using hE12
        | simpa [triFamily, F'] using hE20.trans hL20F.symm
        | simpa [triFamily, F'] using hE21
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      have hmem : y ∉ (I.val 1 0 (by decide) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ''
          Metric.ball 0 (r * t) := by
        simpa only [hI10] using hy
      have hresult := hLsupport y hmem
      have hresultD : D.val 2 1 (by decide) y = I.val 2 1 (by decide) y := hresult
      change edge (v 2) (v 1) (hv 2 1 (by decide)) y =
        F.val (v 2) (v 1) (hv 2 1 (by decide)) y
      calc
        edge (v 2) (v 1) (hv 2 1 (by decide)) y = D.val 2 1 (by decide) y :=
          congrArg (fun f => f y) hE21
        _ = I.val 2 1 (by decide) y := hresultD
        _ = F.val (v 2) (v 1) (hv 2 1 (by decide)) y :=
          congrArg (fun f => f y) hI21
    · intro x hx hpreserve
      have hlocalPres : I.val 2 1 (by decide) (I.val 1 0 (by decide) x) =
          I.val 2 0 (by decide) x := by
        rw [hI21, hI10, hI20]
        exact hpreserve
      have hresult := hLpres x hx hlocalPres
      have hresultD : D.val 2 1 (by decide) (I.val 1 0 (by decide) x) =
          I.val 2 1 (by decide) (I.val 1 0 (by decide) x) := hresult
      change edge (v 2) (v 1) (hv 2 1 (by decide))
          (F.val (v 1) (v 0) (hv 1 0 (by decide)) x) =
        F.val (v 2) (v 1) (hv 2 1 (by decide))
          (F.val (v 1) (v 0) (hv 1 0 (by decide)) x)
      calc
        edge (v 2) (v 1) (hv 2 1 (by decide))
            (F.val (v 1) (v 0) (hv 1 0 (by decide)) x) =
          D.val 2 1 (by decide) (F.val (v 1) (v 0) (hv 1 0 (by decide)) x) :=
          congrArg (fun f => f (F.val (v 1) (v 0) (hv 1 0 (by decide)) x)) hE21
        _ = D.val 2 1 (by decide) (I.val 1 0 (by decide) x) := by rw [hI10]
        _ = I.val 2 1 (by decide) (I.val 1 0 (by decide) x) := hresultD
        _ = F.val (v 2) (v 1) (hv 2 1 (by decide)) (I.val 1 0 (by decide) x) :=
          congrArg (fun f => f (I.val 1 0 (by decide) x)) hI21
        _ = F.val (v 2) (v 1) (hv 2 1 (by decide))
            (F.val (v 1) (v 0) (hv 1 0 (by decide)) x) := by rw [hI10]
    · intro hρ
      rw [htriangleFamily]
      change indexed_cocycle n (Classical.choose R) ⟨(1 - 1 / (P : ℝ)) * r * t, hρ⟩
      exact hLcocycle


end ReifenbergCheegerColding
