module

public import ReifenbergCheegerColding.Frozen.LocalLevelData
public import ReifenbergCheegerColding.Frozen.GlueChartGauge
public import ReifenbergCheegerColding.Frozen.GluedLevel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Topology.MetricSpace.Isometry
import ReifenbergCheegerColding.Calculus.IsometryCalculus
import Mathlib.Tactic.Linarith

/-! The carrier-free glued set `W` as a quotient of `Σ j, B_8h(0)` by the
path-law relation, with clauses (1)–(4) and (10) of `IsGluedLevel` (Gigli–Violo §5.2.6). -/

@[expose] public section

open Set Metric
open scoped ENNReal ContDiff

universe u

namespace ReifenbergCheegerColding

/-- Carrier and chart identification: from level data
there is a type `W` with charts satisfying clauses (1)–(4) and (10) of
`IsGluedLevel`. -/
theorem exists_glued_carrier (n : ℕ) {Z : Type u} [MetricSpace Z] (z₀ : Z)
    (κ ε s h : ℝ) (hh : 0 < h) (hκ : 0 ≤ κ) (hε : 0 ≤ ε) {N : ℕ}
    (T : Set Z) (G : SimpleGraph T) (c : T → Fin N)
    (β : (j : T) → Metric.ball (j : Z) (200 * h) →
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h))
    (α : (j : T) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h) →
      Metric.ball (j : Z) (200 * h))
    (A : {A : (a b : T) → G.Adj a b →
        (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : T) (hab : G.Adj a b), A b a hab.symm = (A a b hab).symm})
    (F : {F : (a b : T) → G.Adj a b →
        (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : T) (hab : G.Adj a b), F b a hab.symm = (F a b hab).symm})
    (hP : IsLocalLevelData n z₀ κ ε s h hh T G c β α A F) :
    ∃ (W : Type u)
      (p : (j : T) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h) → W),
      (∀ j : T, Function.Injective (p j)) ∧
      (∀ w : W, ∃ (j : T) (u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h)), p j u = w) ∧
      (∀ (j k : T) (u v : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h)),
        p j u = p k v ↔ (j = k ∧ u = v) ∨
          ∃ hkj : G.Adj k j,
            F.val k j hkj (u : EuclideanSpace ℝ (Fin n)) = (v : EuclideanSpace ℝ (Fin n))) ∧
      (∀ (j k : T), j ≠ k → c j = c k →
        ∀ (u v : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h)), p j u ≠ p k v) ∧
      (∀ (j k : T) (u₁ u₂ v₁ v₂ : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h)),
        p j u₁ = p k v₁ → p j u₂ = p k v₂ →
          ‖(v₁ : EuclideanSpace ℝ (Fin n)) - (v₂ : EuclideanSpace ℝ (Fin n))‖ ≤
            (1 + κ * ε) * ‖(u₁ : EuclideanSpace ℝ (Fin n)) - (u₂ : EuclideanSpace ℝ (Fin n))‖) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let B : Type := Metric.ball (0 : E) (8 * h)
  let X := Σ j : T, B
  rcases hP with ⟨_, _, _, _, hColor, _, _, hSmooth, hClose, hPath⟩
  let rel : X → X → Prop := fun x y =>
    (x.1 = y.1 ∧ x.2 = y.2) ∨
      ∃ hxy : G.Adj y.1 x.1, F.val y.1 x.1 hxy (x.2 : E) = (y.2 : E)
  let R : Setoid X := {
    r := rel
    iseqv := {
      refl := by
        intro x
        rcases x with ⟨j, u⟩
        exact Or.inl ⟨rfl, rfl⟩
      symm := by
        intro x y hxy
        rcases x with ⟨j, u⟩
        rcases y with ⟨k, v⟩
        change (j = k ∧ u = v) ∨
          ∃ hkj : G.Adj k j, F.val k j hkj (u : E) = (v : E) at hxy
        change (k = j ∧ v = u) ∨
          ∃ hjk : G.Adj j k, F.val j k hjk (v : E) = (u : E)
        rcases hxy with ⟨rfl, rfl⟩ | ⟨hkj, hF⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · refine Or.inr ⟨hkj.symm, ?_⟩
          calc
            F.val j k hkj.symm (v : E) = (F.val k j hkj).symm (v : E) := by
              rw [F.property k j hkj]
            _ = (F.val k j hkj).symm (F.val k j hkj (u : E)) := by rw [hF]
            _ = (u : E) := Equiv.symm_apply_apply _ _
      trans := by
        intro x y z hxy hyz
        rcases x with ⟨j₁, u₁⟩
        rcases y with ⟨j₂, u₂⟩
        rcases z with ⟨j₃, u₃⟩
        change (j₁ = j₂ ∧ u₁ = u₂) ∨
          ∃ h₂₁ : G.Adj j₂ j₁, F.val j₂ j₁ h₂₁ (u₁ : E) = (u₂ : E) at hxy
        change (j₂ = j₃ ∧ u₂ = u₃) ∨
          ∃ h₃₂ : G.Adj j₃ j₂, F.val j₃ j₂ h₃₂ (u₂ : E) = (u₃ : E) at hyz
        change (j₁ = j₃ ∧ u₁ = u₃) ∨
          ∃ h₃₁ : G.Adj j₃ j₁, F.val j₃ j₁ h₃₁ (u₁ : E) = (u₃ : E)
        rcases hxy with ⟨rfl, rfl⟩ | ⟨h₂₁, hF₂₁⟩
        · exact hyz
        rcases hyz with ⟨rfl, rfl⟩ | ⟨h₃₂, hF₃₂⟩
        · exact Or.inr ⟨h₂₁, hF₂₁⟩
        by_cases h₁₃ : j₁ = j₃
        · subst j₃
          have hproof : h₃₂ = h₂₁.symm := Subsingleton.elim _ _
          subst h₃₂
          apply Or.inl
          refine ⟨rfl, Subtype.ext ?_⟩
          calc
            (u₁ : E) = (F.val j₂ j₁ h₂₁).symm (u₂ : E) := by
              rw [← hF₂₁]
              exact (Equiv.symm_apply_apply _ _).symm
            _ = F.val j₁ j₂ h₂₁.symm (u₂ : E) := by
              rw [F.property j₂ j₁ h₂₁]
            _ = (u₃ : E) := hF₃₂
        · have hpath :=
            hPath j₁ j₂ j₃ h₂₁ h₃₂ h₁₃ (u₁ : E) u₁.property
              (by
                change F.val j₂ j₁ h₂₁ (u₁ : E) ∈ Metric.ball (0 : E) (8 * h)
                rw [hF₂₁]
                exact u₂.property)
              (by
                change F.val j₃ j₂ h₃₂ (F.val j₂ j₁ h₂₁ (u₁ : E)) ∈
                  Metric.ball (0 : E) (8 * h)
                rw [hF₂₁, hF₃₂]
                exact u₃.property)
          rcases hpath with ⟨h₃₁, hF₃₁⟩
          rw [hF₂₁, hF₃₂] at hF₃₁
          exact Or.inr ⟨h₃₁, hF₃₁⟩
    }
  }
  let W : Type u := Quotient R
  let p : (j : T) → B → W := fun j u => Quotient.mk R ⟨j, u⟩
  have hChart (j k : T) (u v : B) :
      p j u = p k v ↔
        (j = k ∧ u = v) ∨
          ∃ hkj : G.Adj k j, F.val k j hkj (u : E) = (v : E) := by
    constructor
    · intro h
      exact Quotient.exact h
    · intro h
      exact Quotient.sound h
  have hκε : 0 ≤ κ * ε := mul_nonneg hκ hε
  refine ⟨W, p, ?_, ?_, ?_, ?_, ?_⟩
  · intro j u v huv
    rcases (hChart j j u v).mp huv with ⟨_, huv⟩ | ⟨hjj, _⟩
    · exact huv
    · exact False.elim (G.irrefl hjj)
  · intro w
    refine Quotient.inductionOn w ?_
    rintro ⟨j, u⟩
    exact ⟨j, u, rfl⟩
  · exact hChart
  · intro j k hjk hcc u v hp
    rcases (hChart j k u v).mp hp with hsame | ⟨hkj, _⟩
    · exact False.elim (hjk hsame.1)
    · exact (hColor k j hkj) hcc.symm
  · intro j k u₁ u₂ v₁ v₂ hp₁ hp₂
    by_cases hjk : j = k
    · subst k
      rcases (hChart j j u₁ v₁).mp hp₁ with ⟨_, hu₁⟩ | ⟨hjj, _⟩
      · rcases (hChart j j u₂ v₂).mp hp₂ with ⟨_, hu₂⟩ | ⟨hjj, _⟩
        · subst v₁
          subst v₂
          have hn : 0 ≤ ‖(u₁ : E) - (u₂ : E)‖ := norm_nonneg _
          nlinarith [mul_nonneg hκε hn]
        · exact False.elim (G.irrefl hjj)
      · exact False.elim (G.irrefl hjj)
    · rcases (hChart j k u₁ v₁).mp hp₁ with hsame | ⟨hkj, hF₁⟩
      · exact False.elim (hjk hsame.1)
      · rcases (hChart j k u₂ v₂).mp hp₂ with hsame | ⟨hkj₂, hF₂⟩
        · exact False.elim (hjk hsame.1)
        · have hproof : hkj₂ = hkj := Subsingleton.elim _ _
          subst hkj₂
          have hFdiff : Differentiable ℝ (F.val k j hkj : E → E) :=
            (hSmooth k j hkj).differentiable (by simp)
          have hAnorm (x : E) :
              ‖fderiv ℝ (A.val k j hkj : E → E) x‖ ≤ 1 :=
            norm_fderiv_le_of_lipschitz ℝ (A.val k j hkj).isometry.lipschitzWith
          have hFbound (x : E) :
              ‖fderiv ℝ (F.val k j hkj : E → E) x‖ ≤ 1 + κ * ε := by
            calc
              _ ≤ ‖fderiv ℝ (F.val k j hkj : E → E) x -
                    fderiv ℝ (A.val k j hkj : E → E) x‖ +
                    ‖fderiv ℝ (A.val k j hkj : E → E) x‖ := norm_le_norm_sub_add _ _
              _ ≤ κ * ε + 1 := add_le_add (hClose k j hkj x).2.1 (hAnorm x)
              _ = 1 + κ * ε := by ring
          have hmv :
              ‖F.val k j hkj (u₂ : E) - F.val k j hkj (u₁ : E)‖ ≤
                (1 + κ * ε) * ‖(u₂ : E) - (u₁ : E)‖ :=
            Convex.norm_image_sub_le_of_norm_fderiv_le
              (fun x _ => hFdiff x)
              (fun x _ => hFbound x)
              convex_univ
              (Set.mem_univ _)
              (Set.mem_univ _)
          simpa only [hF₁, hF₂, norm_sub_rev] using hmv

end ReifenbergCheegerColding
