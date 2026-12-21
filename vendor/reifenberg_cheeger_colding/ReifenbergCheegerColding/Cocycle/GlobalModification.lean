module

public import ReifenbergCheegerColding.Frozen.LocalCocycleModification
public import ReifenbergCheegerColding.Frozen.IndexedCocycle
public import ReifenbergCheegerColding.Calculus.IsometryCalculus
public import ReifenbergCheegerColding.Cocycle.GlobalSchedule
public import ReifenbergCheegerColding.Cocycle.GlobalColourOrder
public import ReifenbergCheegerColding.Cocycle.GlobalStep
public import ReifenbergCheegerColding.Cocycle.GlobalInheritance
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Assembly of the corrected global Theorem 7.5 provider

The assembly imports the proved modules `ReifenbergCheegerColding.Cocycle.GlobalStep` and
`ReifenbergCheegerColding.Cocycle.GlobalInheritance`; it uses their theorems only through their statements.
-/

public section
open scoped ContDiff
namespace ReifenbergCheegerColding


-- ===== PRIVATE HELPERS FOR THE PROVIDER (assembly H12) =====

/-- Reciprocal edge-indexed families of bijections of `ℝⁿ` over a graph. -/
private abbrev RecFam (n : ℕ) {J : Type*} (G : SimpleGraph J) :=
  {F : (a b : J) → G.Adj a b →
      (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
    ∀ (a b : J) (hab : G.Adj a b), F b a hab.symm = (F a b hab).symm}

/-- Reciprocal edge-indexed families of isometric equivalences of `ℝⁿ` over a graph. -/
private abbrev IsoFam (n : ℕ) {J : Type*} (G : SimpleGraph J) :=
  {A : (a b : J) → G.Adj a b →
      (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) //
    ∀ (a b : J) (hab : G.Adj a b), A b a hab.symm = (A a b hab).symm}

/-- The smoothness and closeness part of the algorithm invariant at error level `e`. -/
private structure GlobalInv (n : ℕ) {J : Type*} (G : SimpleGraph J) (A : IsoFam n G)
    (F : RecFam n G) (e t : ℝ) : Prop where
  smooth : ∀ (a b : J) (hab : G.Adj a b),
    ContDiff ℝ ∞ (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  close : ∀ (a b : J) (hab : G.Adj a b) (x : EuclideanSpace ℝ (Fin n)),
    ‖F.val a b hab x - A.val a b hab x‖ ≤ e * t ∧
    ‖fderiv ℝ (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
      fderiv ℝ (A.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖ ≤ e ∧
    ‖fderiv ℝ (fderiv ℝ
      (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖ ≤ e / t

/-- The cocycle part of the algorithm invariant: every colour triple among the first `k`
triples is cocyclic at radius `ρ`. -/
private def StageCocycle (n : ℕ) {J : Type*} (G : SimpleGraph J) (N : ℕ) (c : J → Fin N)
    (F : RecFam n G) (k : ℕ) (ρ : ℝ) : Prop :=
  ∀ a₃ a₂ a₁ : Fin N, a₁ < a₂ → a₂ < a₃ →
    (∃ m : Fin (colourTriples N).card, (m : ℕ) < k ∧
      colourTripleAt N m = mkColourTriple a₃ a₂ a₁) →
    ∀ (v : Fin 3 → J) (hv : ∀ a b : Fin 3, a ≠ b → G.Adj (v a) (v b)),
      c (v 0) = a₁ → c (v 1) = a₂ → c (v 2) = a₃ →
      ∀ hρ : 0 < ρ, indexed_cocycle n (triFamily G F v hv) ⟨ρ, hρ⟩

/-- A vanishing element has norm at most any nonnegative bound. -/
private theorem norm_le_of_eq_zero {E : Type*} [NormedAddCommGroup E] (a : E) (ha : a = 0)
    (r : ℝ) (hr : 0 ≤ r) : ‖a‖ ≤ r := by
  rw [ha, norm_zero]
  exact hr

/-- Subtracting a vanishing element does not change a norm bound. -/
private theorem norm_sub_le_of_eq_zero {E : Type*} [NormedAddCommGroup E] (a b : E) (hb : b = 0)
    (r : ℝ) (h : ‖a‖ ≤ r) : ‖a - b‖ ≤ r := by
  rw [hb, sub_zero]
  exact h

/-- The initial family, viewed as a family of bijections. -/
private def baseFam {n : ℕ} {J : Type*} {G : SimpleGraph J} (A : IsoFam n G) : RecFam n G :=
  ⟨fun a b hab => (A.val a b hab).toEquiv,
    fun a b hab => congrArg IsometryEquiv.toEquiv (A.property a b hab)⟩

/-- Base case of the invariant: the initial family is smooth with `D² = 0`. -/
private theorem baseFam_inv {n : ℕ} {J : Type*} (G : SimpleGraph J) (A : IsoFam n G)
    (e t : ℝ) (he : 0 ≤ e) (ht : 0 < t) : GlobalInv n G A (baseFam A) e t := by
  refine ⟨fun a b hab => ?_, fun a b hab x => ?_⟩
  · exact (isometryEquiv_contDiff_fderiv (A.val a b hab) ∞).1
  · have h2 := (isometryEquiv_contDiff_fderiv (A.val a b hab) ∞).2.2 x
    change ‖A.val a b hab x - A.val a b hab x‖ ≤ e * t ∧
      ‖fderiv ℝ (A.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
        fderiv ℝ (A.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖ ≤ e ∧
      ‖fderiv ℝ (fderiv ℝ
        (A.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖ ≤ e / t
    refine ⟨?_, ?_, ?_⟩
    · rw [sub_self, norm_zero]
      exact mul_nonneg he ht.le
    · rw [sub_self, norm_zero]
      exact he
    · exact norm_le_of_eq_zero
        (fderiv ℝ (fderiv ℝ (A.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
          x) h2 _ (div_nonneg he ht.le)

/-- Triangle inequality in the form `‖a‖ ≤ ‖a - b‖ + ‖b‖`. -/
private theorem norm_le_of_sub_le {E : Type*} [NormedAddCommGroup E] (a b : E) (r s : ℝ)
    (h₁ : ‖a - b‖ ≤ r) (h₂ : ‖b‖ ≤ s) : ‖a‖ ≤ r + s := by
  calc ‖a‖ ≤ ‖b‖ + ‖a - b‖ := norm_le_norm_add_norm_sub' a b
    _ ≤ s + r := add_le_add h₂ h₁
    _ = r + s := add_comm _ _

/-- Propagation of the invariant through one modification step (graph node #closeness-step
and the smoothness half of #smooth-reciprocal-step). -/
private theorem globalInv_step {n : ℕ} {J : Type*} (G : SimpleGraph J) (A : IsoFam n G)
    (F F' : RecFam n G) (e e' C₁ t : ℝ) (ht : 0 < t) (hstep : C₁ * e + e ≤ e')
    (hsm : ∀ (a b : J) (hab : G.Adj a b),
      ContDiff ℝ ∞ (F'.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
    (hInv : GlobalInv n G A F e t)
    (hdiff : ∀ (a b : J) (hab : G.Adj a b) (x : EuclideanSpace ℝ (Fin n)),
      ‖F'.val a b hab x - F.val a b hab x‖ ≤ C₁ * e * t ∧
      ‖fderiv ℝ (F'.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
        fderiv ℝ (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖
          ≤ C₁ * e ∧
      ‖fderiv ℝ (fderiv ℝ
          (F'.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x -
        fderiv ℝ (fderiv ℝ
          (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖
          ≤ C₁ * e / t) :
    GlobalInv n G A F' e' t := by
  refine ⟨hsm, fun a b hab x => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hInv.close a b hab x
  obtain ⟨d1, d2, d3⟩ := hdiff a b hab x
  refine ⟨?_, ?_, ?_⟩
  · have h := norm_add_le_of_le d1 h1
    rw [sub_add_sub_cancel] at h
    have h' := mul_le_mul_of_nonneg_right hstep ht.le
    linarith
  · have h := norm_add_le_of_le d2 h2
    rw [sub_add_sub_cancel] at h
    linarith
  · have h := norm_le_of_sub_le
      (fderiv ℝ (fderiv ℝ (F'.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
        x)
      (fderiv ℝ (fderiv ℝ (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
        x) _ _ d3 h3
    have h' : C₁ * e / t + e / t ≤ e' / t := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hstep ht.le
    linarith

/-- The algorithm invariant at every stage `k ≤ K` (graph nodes #algorithm-invariant and
#S-induction): the stage family is smooth, `e k`-close to the initial family, and every
colour triple among the first `k` is cocyclic at radius `r k * t`. -/
private theorem exists_stage
    (n P : ℕ) (hP : 2 ≤ P) (C₁ δ₁ : ℝ) (hC₁ : 0 < C₁)
    (hlocal : LocalModificationProperty n P hP C₁ δ₁)
    {J : Type*} (G : SimpleGraph J) (N : ℕ) (c : J → Fin N)
    (hproper : ∀ a b : J, G.Adj a b → c a ≠ c b)
    (hnbr : ∀ a : J, Set.InjOn c (G.neighborSet a))
    (A : IsoFam n G) (t : ℝ) (ht : 0 < t)
    (hB : ∀ (j₁ j₂ j₃ : J) (h₂₁ : G.Adj j₂ j₁) (h₃₂ : G.Adj j₃ j₂), j₁ ≠ j₃ →
      ((A.val j₃ j₂ h₃₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ''
        ((A.val j₂ j₁ h₂₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ''
          Metric.ball 0 (8 * t)) ∩ Metric.ball 0 (9 * t)).Nonempty → G.Adj j₃ j₁)
    (β : ℝ)
    (hC : ∀ (j₁ j₂ j₃ : J) (h₂₁ : G.Adj j₂ j₁) (h₃₂ : G.Adj j₃ j₂) (h₃₁ : G.Adj j₃ j₁)
      (x : EuclideanSpace ℝ (Fin n)), x ∈ Metric.ball 0 (10 * t) →
      ‖A.val j₃ j₂ h₃₂ (A.val j₂ j₁ h₂₁ x) - A.val j₃ j₁ h₃₁ x‖ ≤ β * t)
    (e r : ℕ → ℝ) (q : ℝ) (hq : 0 < q)
    (he : ∀ k, k ≤ (colourTriples N).card →
      0 ≤ e k ∧ β ≤ e k ∧ e k < δ₁ ∧ e k < 1 / 4 ∧ 4 * e k < q)
    (hestep : ∀ k, k < (colourTriples N).card →
      e k ≤ e (k + 1) ∧ C₁ * e k + e k ≤ e (k + 1))
    (hr : ∀ k, k ≤ (colourTriples N).card → 8 < r k ∧ r k ≤ 33 / 4)
    (hrstep : ∀ k, k < (colourTriples N).card →
      r (k + 1) = r k - 2 * q ∧ r (k + 1) ≤ (1 - 1 / (P : ℝ)) * r k) :
    ∀ k, k ≤ (colourTriples N).card →
      ∃ F : RecFam n G, GlobalInv n G A F (e k) t ∧ StageCocycle n G N c F k (r k * t) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨baseFam A, baseFam_inv G A (e 0) t (he 0 (Nat.zero_le _)).1 ht, ?_⟩
    intro a₃ a₂ a₁ _ _ hm
    obtain ⟨m, hm0, _⟩ := hm
    exact absurd hm0 (Nat.not_lt_zero _)
  | succ k ih =>
    intro hk
    have hkK : k < (colourTriples N).card := hk
    obtain ⟨F, hInv, hS⟩ := ih hkK.le
    obtain ⟨he0, hβe, heδ, -, -⟩ := he k hkK.le
    obtain ⟨-, -, -, he4', heq'⟩ := he (k + 1) hk
    obtain ⟨hes1, hes2⟩ := hestep k hkK
    obtain ⟨hr8, hrle⟩ := hr k hkK.le
    obtain ⟨hr8', -⟩ := hr (k + 1) hk
    obtain ⟨hrs1, hrs2⟩ := hrstep k hkK
    have hr2 : 2 ≤ r k := by linarith
    -- the colour triple processed at this step
    obtain ⟨b₃, b₂, b₁, h₁₂, h₂₃, hT⟩ :=
      exists_mk_of_mem_colourTriples (colourTripleAt_mem N ⟨k, hkK⟩)
    have hAapprox : ∀ (j₁ j₂ j₃ : J) (h₂₁ : G.Adj j₂ j₁) (h₃₂ : G.Adj j₃ j₂)
        (h₃₁ : G.Adj j₃ j₁) (x : EuclideanSpace ℝ (Fin n)), x ∈ Metric.ball 0 (r k * t) →
        ‖A.val j₃ j₂ h₃₂ (A.val j₂ j₁ h₂₁ x) - A.val j₃ j₁ h₃₁ x‖ ≤ e k * t := by
      intro j₁ j₂ j₃ h₂₁ h₃₂ h₃₁ x hx
      have hx' : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (10 * t) :=
        Metric.ball_subset_ball (mul_le_mul_of_nonneg_right (by linarith) ht.le) hx
      exact (hC j₁ j₂ j₃ h₂₁ h₃₂ h₃₁ x hx').trans (mul_le_mul_of_nonneg_right hβe ht.le)
    obtain ⟨F', hF'smooth, hunch, hunchT, hdiff, htri⟩ :=
      global_modification_step n P hP C₁ δ₁ hC₁ hlocal G N c hproper hnbr A F t (r k) (e k)
        ht hr2 he0 heδ hInv.smooth hInv.close hAapprox b₁ b₂ b₃ h₁₂ h₂₃
    have hInv' : GlobalInv n G A F' (e (k + 1)) t :=
      globalInv_step G A F F' (e k) (e (k + 1)) C₁ t ht hes2 hF'smooth hInv hdiff
    -- cocyclicity of the triples strictly before the processed one
    have hS' : ∀ a₃ a₂ a₁ : Fin N, a₁ < a₂ → a₂ < a₃ →
        mkColourTriple a₃ a₂ a₁ < mkColourTriple b₃ b₂ b₁ →
        ∀ (v : Fin 3 → J) (hv : ∀ a b : Fin 3, a ≠ b → G.Adj (v a) (v b)),
          c (v 0) = a₁ → c (v 1) = a₂ → c (v 2) = a₃ →
          ∀ hρ : 0 < r k * t, indexed_cocycle n (triFamily G F v hv) ⟨r k * t, hρ⟩ := by
      intro a₃ a₂ a₁ h₁ h₂ hlt
      have hmem : mkColourTriple a₃ a₂ a₁ ∈ colourTriples N :=
        (mem_colourTriples a₃ a₂ a₁).mpr ⟨h₁, h₂⟩
      obtain ⟨m, hm⟩ := exists_colourTripleAt_eq hmem
      have hmk : m < (⟨k, hkK⟩ : Fin (colourTriples N).card) :=
        (colourTripleAt N).lt_iff_lt.mp (by rw [hm, hT]; exact hlt)
      exact hS a₃ a₂ a₁ h₁ h₂ ⟨m, Fin.lt_def.mp hmk, hm⟩
    have hS'' := global_cocycle_inheritance_step G N c hproper hnbr t ht A hB β hC F F'
      (e k) (e (k + 1)) (r k) (r (k + 1)) q P hβe hes1 hq heq' he4' hrs1 hr8' hrle hrs2
      (fun a b hab x => (hInv.close a b hab x).1)
      (fun a b hab x => (hInv'.close a b hab x).1)
      b₁ b₂ b₃ h₁₂ h₂₃ hunch hunchT htri hS'
    refine ⟨F', hInv', ?_⟩
    intro a₃ a₂ a₁ h₁ h₂ hm
    obtain ⟨m, hmk, hm⟩ := hm
    have hle : mkColourTriple a₃ a₂ a₁ ≤ mkColourTriple b₃ b₂ b₁ :=
      calc mkColourTriple a₃ a₂ a₁ = colourTripleAt N m := hm.symm
        _ ≤ colourTripleAt N ⟨k, hkK⟩ :=
          (colourTripleAt N).le_iff_le.mpr (Fin.le_def.mpr (Nat.le_of_lt_succ hmk))
        _ = mkColourTriple b₃ b₂ b₁ := hT
    exact hS'' a₃ a₂ a₁ h₁ h₂ hle

/-- Three pairwise adjacent vertices, listed in a given order, form a labelled triangle. -/
private theorem tri_adj {J : Type*} (G : SimpleGraph J) (x y z : J) (hxy : G.Adj x y)
    (hyz : G.Adj y z) (hxz : G.Adj x z) :
    ∀ a b : Fin 3, a ≠ b → G.Adj (![x, y, z] a) (![x, y, z] b) := by
  intro a b
  fin_cases a <;> fin_cases b <;> intro hab <;>
    first
    | exact (hab rfl).elim
    | exact hxy
    | exact hxy.symm
    | exact hyz
    | exact hyz.symm
    | exact hxz
    | exact hxz.symm

/-- A triangle with a proper colouring can be labelled so that the colours increase. -/
private theorem exists_sorted_triangle {J : Type*} (G : SimpleGraph J) {N : ℕ} (c : J → Fin N)
    (j₁ j₂ j₃ : J) (h₂₁ : G.Adj j₂ j₁) (h₃₂ : G.Adj j₃ j₂) (h₃₁ : G.Adj j₃ j₁)
    (hproper : ∀ a b : J, G.Adj a b → c a ≠ c b) :
    ∃ (v : Fin 3 → J) (_ : ∀ a b : Fin 3, a ≠ b → G.Adj (v a) (v b)) (ℓ₁ ℓ₂ ℓ₃ : Fin 3),
      ℓ₁ ≠ ℓ₂ ∧ ℓ₂ ≠ ℓ₃ ∧ ℓ₁ ≠ ℓ₃ ∧ v ℓ₁ = j₁ ∧ v ℓ₂ = j₂ ∧ v ℓ₃ = j₃ ∧
        c (v 0) < c (v 1) ∧ c (v 1) < c (v 2) := by
  have d21 : c j₁ ≠ c j₂ := (hproper j₂ j₁ h₂₁).symm
  have d32 : c j₂ ≠ c j₃ := (hproper j₃ j₂ h₃₂).symm
  have d31 : c j₁ ≠ c j₃ := (hproper j₃ j₁ h₃₁).symm
  rcases d21.lt_or_gt with h12 | h12
  · rcases d32.lt_or_gt with h23 | h23
    · exact ⟨![j₁, j₂, j₃], tri_adj G j₁ j₂ j₃ h₂₁.symm h₃₂.symm h₃₁.symm, 0, 1, 2,
        by decide, by decide, by decide, rfl, rfl, rfl, h12, h23⟩
    · rcases d31.lt_or_gt with h13 | h13
      · exact ⟨![j₁, j₃, j₂], tri_adj G j₁ j₃ j₂ h₃₁.symm h₃₂ h₂₁.symm, 0, 2, 1,
          by decide, by decide, by decide, rfl, rfl, rfl, h13, h23⟩
      · exact ⟨![j₃, j₁, j₂], tri_adj G j₃ j₁ j₂ h₃₁ h₂₁.symm h₃₂, 1, 2, 0,
          by decide, by decide, by decide, rfl, rfl, rfl, h13, h12⟩
  · rcases d31.lt_or_gt with h13 | h13
    · exact ⟨![j₂, j₁, j₃], tri_adj G j₂ j₁ j₃ h₂₁ h₃₁.symm h₃₂.symm, 1, 0, 2,
        by decide, by decide, by decide, rfl, rfl, rfl, h12, h13⟩
    · rcases d32.lt_or_gt with h23 | h23
      · exact ⟨![j₂, j₃, j₁], tri_adj G j₂ j₃ j₁ h₃₂.symm h₃₁ h₂₁, 2, 0, 1,
          by decide, by decide, by decide, rfl, rfl, rfl, h23, h13⟩
      · exact ⟨![j₃, j₂, j₁], tri_adj G j₃ j₂ j₁ h₃₂ h₂₁ h₃₁, 2, 1, 0,
          by decide, by decide, by decide, rfl, rfl, rfl, h23, h12⟩

/-- Closeness of the two-step composites of the initial and the final family (graph node
#closing-edge). -/
private theorem composite_close {n : ℕ} {J : Type*} {G : SimpleGraph J} (A : IsoFam n G)
    (F : RecFam n G) (e t : ℝ)
    (hclose : ∀ (a b : J) (hab : G.Adj a b) (x : EuclideanSpace ℝ (Fin n)),
      ‖F.val a b hab x - A.val a b hab x‖ ≤ e * t)
    (j₁ j₂ j₃ : J) (h₂₁ : G.Adj j₂ j₁) (h₃₂ : G.Adj j₃ j₂) (x : EuclideanSpace ℝ (Fin n)) :
    ‖A.val j₃ j₂ h₃₂ (A.val j₂ j₁ h₂₁ x) - F.val j₃ j₂ h₃₂ (F.val j₂ j₁ h₂₁ x)‖ ≤
      e * t + e * t := by
  have hiso : ‖A.val j₃ j₂ h₃₂ (A.val j₂ j₁ h₂₁ x) - A.val j₃ j₂ h₃₂ (F.val j₂ j₁ h₂₁ x)‖ =
      ‖A.val j₂ j₁ h₂₁ x - F.val j₂ j₁ h₂₁ x‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (A.val j₃ j₂ h₃₂).dist_eq _ _
  have hA1 : ‖A.val j₃ j₂ h₃₂ (A.val j₂ j₁ h₂₁ x) -
      A.val j₃ j₂ h₃₂ (F.val j₂ j₁ h₂₁ x)‖ ≤ e * t := by
    rw [hiso, norm_sub_rev]
    exact hclose j₂ j₁ h₂₁ x
  have hA2 : ‖A.val j₃ j₂ h₃₂ (F.val j₂ j₁ h₂₁ x) -
      F.val j₃ j₂ h₃₂ (F.val j₂ j₁ h₂₁ x)‖ ≤ e * t := by
    rw [norm_sub_rev]
    exact hclose j₃ j₂ h₃₂ (F.val j₂ j₁ h₂₁ x)
  have h := norm_add_le_of_le hA1 hA2
  rwa [sub_add_sub_cancel] at h

/-- Numerical step of #closing-edge: a point of norm `< 8t` moved by at most `2 e t`, `e < 1/4`,
has norm `< 9t`. -/
private theorem norm_lt_of_close {E : Type*} [NormedAddCommGroup E] (y z : E) (e t : ℝ)
    (ht : 0 < t) (he : e < 1 / 4) (hz : ‖z‖ < 8 * t) (hyz : ‖y - z‖ ≤ e * t + e * t) :
    ‖y‖ < 9 * t := by
  have h1 := norm_le_norm_add_norm_sub' y z
  have h2 : e * t < 1 / 4 * t := mul_lt_mul_of_pos_right he ht
  linarith

/-- Final assembly for `M ≥ 3` (graph nodes #final-bounds, #closing-edge, #final-path-law). -/
private theorem final_assembly
    (n M : ℕ) (hP : 2 ≤ 10 * M ^ 3) (C₁ δ₁ : ℝ) (hC₁ : 0 < C₁) (hδ₁ : 0 < δ₁)
    (hlocal : LocalModificationProperty n (10 * M ^ 3) hP C₁ δ₁)
    (t : ℝ) (ht : 0 < t) (N : ℕ) (hN : 3 ≤ N) (hNM : N ≤ M)
    {J : Type*} (G : SimpleGraph J) (c : J → Fin N)
    (hproper : ∀ a b : J, G.Adj a b → c a ≠ c b)
    (hnbr : ∀ a : J, Set.InjOn c (G.neighborSet a))
    (A : IsoFam n G)
    (hB : ∀ (j₁ j₂ j₃ : J) (h₂₁ : G.Adj j₂ j₁) (h₃₂ : G.Adj j₃ j₂), j₁ ≠ j₃ →
      ((A.val j₃ j₂ h₃₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ''
        ((A.val j₂ j₁ h₂₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ''
          Metric.ball 0 (8 * t)) ∩ Metric.ball 0 (9 * t)).Nonempty → G.Adj j₃ j₁)
    (β : ℝ) (hβ₀ : 0 ≤ β)
    (hβ : β < min (δ₁ / 2) (1 / (100 * (M : ℝ) ^ 3)) / (max C₁ 1 + 1) ^ (M ^ 3))
    (hC : ∀ (j₁ j₂ j₃ : J) (h₂₁ : G.Adj j₂ j₁) (h₃₂ : G.Adj j₃ j₂) (h₃₁ : G.Adj j₃ j₁)
      (x : EuclideanSpace ℝ (Fin n)), x ∈ Metric.ball 0 (10 * t) →
      ‖A.val j₃ j₂ h₃₂ (A.val j₂ j₁ h₂₁ x) - A.val j₃ j₁ h₃₁ x‖ ≤ β * t) :
    ∃ F : RecFam n G,
      (∀ (a b : J) (hab : G.Adj a b),
        ContDiff ℝ ∞ (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) ∧
      (∀ (a b : J) (hab : G.Adj a b) (x : EuclideanSpace ℝ (Fin n)),
        ‖F.val a b hab x - A.val a b hab x‖ ≤ (max C₁ 1 + 1) ^ (M ^ 3) * β * t ∧
        ‖fderiv ℝ (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
          fderiv ℝ (A.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖
            ≤ (max C₁ 1 + 1) ^ (M ^ 3) * β ∧
        ‖fderiv ℝ (fderiv ℝ
            (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x -
          fderiv ℝ (fderiv ℝ
            (A.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖
            ≤ (max C₁ 1 + 1) ^ (M ^ 3) * β / t) ∧
      (∀ (j₁ j₂ j₃ : J) (h₂₁ : G.Adj j₂ j₁) (h₃₂ : G.Adj j₃ j₂), j₁ ≠ j₃ →
        ∀ x : EuclideanSpace ℝ (Fin n), x ∈ Metric.ball 0 (8 * t) →
          F.val j₂ j₁ h₂₁ x ∈ Metric.ball 0 (8 * t) →
          F.val j₃ j₂ h₃₂ (F.val j₂ j₁ h₂₁ x) ∈ Metric.ball 0 (8 * t) →
          ∃ h₃₁ : G.Adj j₃ j₁,
            F.val j₃ j₁ h₃₁ x = F.val j₃ j₂ h₃₂ (F.val j₂ j₁ h₂₁ x)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hq : 0 < 1 / (2 * (N : ℝ) ^ 3) :=
    div_pos one_pos (mul_pos two_pos (pow_pos hNpos 3))
  have h2q : 2 * (1 / (2 * (N : ℝ) ^ 3)) = 1 / (N : ℝ) ^ 3 := by
    rw [← mul_div_assoc]
    exact mul_div_mul_left 1 ((N : ℝ) ^ 3) two_ne_zero
  have hexp : ∀ k : ℕ, (max C₁ 1 + 1) ^ (k + 1) * β =
      (max C₁ 1 + 1) ^ k * β + max C₁ 1 * ((max C₁ 1 + 1) ^ k * β) := fun k => by ring
  have hsched : ∀ k, k ≤ (colourTriples N).card →
      0 ≤ (max C₁ 1 + 1) ^ k * β ∧ β ≤ (max C₁ 1 + 1) ^ k * β ∧
      (max C₁ 1 + 1) ^ k * β ≤ (max C₁ 1 + 1) ^ (M ^ 3) * β ∧
      (max C₁ 1 + 1) ^ k * β < δ₁ ∧ (max C₁ 1 + 1) ^ k * β < 1 / 4 ∧
      4 * ((max C₁ 1 + 1) ^ k * β) < 1 / (2 * (N : ℝ) ^ 3) :=
    fun k hk => global_error_schedule M N hN hNM C₁ δ₁ β hC₁ hδ₁ hβ₀ hβ k
      (hk.trans (colourTriples_card_le N))
  have hrad : ∀ k, k ≤ (colourTriples N).card →
      (97 / 12 : ℝ) ≤ 33 / 4 - (k : ℝ) / (N : ℝ) ^ 3 ∧
      33 / 4 - (k : ℝ) / (N : ℝ) ^ 3 ≤ 33 / 4 ∧ 8 < 33 / 4 - (k : ℝ) / (N : ℝ) ^ 3 :=
    fun k hk => global_radius_schedule N hN k (hk.trans (colourTriples_card_le N))
  have he : ∀ k, k ≤ (colourTriples N).card →
      0 ≤ (max C₁ 1 + 1) ^ k * β ∧ β ≤ (max C₁ 1 + 1) ^ k * β ∧
      (max C₁ 1 + 1) ^ k * β < δ₁ ∧ (max C₁ 1 + 1) ^ k * β < 1 / 4 ∧
      4 * ((max C₁ 1 + 1) ^ k * β) < 1 / (2 * (N : ℝ) ^ 3) := by
    intro k hk
    obtain ⟨h0, h1, -, h3, h4, h5⟩ := hsched k hk
    exact ⟨h0, h1, h3, h4, h5⟩
  have hestep : ∀ k, k < (colourTriples N).card →
      (max C₁ 1 + 1) ^ k * β ≤ (max C₁ 1 + 1) ^ (k + 1) * β ∧
      C₁ * ((max C₁ 1 + 1) ^ k * β) + (max C₁ 1 + 1) ^ k * β ≤
        (max C₁ 1 + 1) ^ (k + 1) * β := by
    intro k hk
    have h0 := (hsched k hk.le).1
    have hL0 : 0 ≤ max C₁ 1 := le_trans zero_le_one (le_max_right _ _)
    have hmul : C₁ * ((max C₁ 1 + 1) ^ k * β) ≤ max C₁ 1 * ((max C₁ 1 + 1) ^ k * β) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) h0
    have hmul0 : 0 ≤ max C₁ 1 * ((max C₁ 1 + 1) ^ k * β) := mul_nonneg hL0 h0
    rw [hexp k]
    constructor <;> linarith
  have hr : ∀ k, k ≤ (colourTriples N).card →
      8 < 33 / 4 - (k : ℝ) / (N : ℝ) ^ 3 ∧ 33 / 4 - (k : ℝ) / (N : ℝ) ^ 3 ≤ 33 / 4 := by
    intro k hk
    obtain ⟨-, h2, h3⟩ := hrad k hk
    exact ⟨h3, h2⟩
  have hrstep : ∀ k : ℕ, k < (colourTriples N).card →
      33 / 4 - ((k + 1 : ℕ) : ℝ) / (N : ℝ) ^ 3 =
        33 / 4 - (k : ℝ) / (N : ℝ) ^ 3 - 2 * (1 / (2 * (N : ℝ) ^ 3)) ∧
      33 / 4 - ((k + 1 : ℕ) : ℝ) / (N : ℝ) ^ 3 ≤
        (1 - 1 / ((10 * M ^ 3 : ℕ) : ℝ)) * (33 / 4 - (k : ℝ) / (N : ℝ) ^ 3) := by
    intro k _
    refine ⟨?_, global_radius_step M N hN hNM k⟩
    rw [h2q]
    push_cast
    ring
  obtain ⟨F, hInv, hS⟩ := exists_stage n (10 * M ^ 3) hP C₁ δ₁ hC₁ hlocal G N c hproper hnbr
    A t ht hB β hC (fun k => (max C₁ 1 + 1) ^ k * β)
    (fun k : ℕ => 33 / 4 - (k : ℝ) / (N : ℝ) ^ 3) (1 / (2 * (N : ℝ) ^ 3)) hq he hestep hr
    hrstep (colourTriples N).card le_rfl
  have hInvK : GlobalInv n G A F ((max C₁ 1 + 1) ^ (colourTriples N).card * β) t := hInv
  have hSK : StageCocycle n G N c F (colourTriples N).card
      ((33 / 4 - ((colourTriples N).card : ℝ) / (N : ℝ) ^ 3) * t) := hS
  obtain ⟨-, -, hEK, -, hE4, -⟩ := hsched (colourTriples N).card le_rfl
  obtain ⟨-, -, hr8⟩ := hrad (colourTriples N).card le_rfl
  refine ⟨F, hInvK.smooth, ?_, ?_⟩
  · intro a b hab x
    obtain ⟨h1, h2, h3⟩ := hInvK.close a b hab x
    refine ⟨h1.trans (mul_le_mul_of_nonneg_right hEK ht.le), h2.trans hEK, ?_⟩
    have h0 := (isometryEquiv_contDiff_fderiv (A.val a b hab) ∞).2.2 x
    exact norm_sub_le_of_eq_zero
      (fderiv ℝ (fderiv ℝ (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
        x)
      (fderiv ℝ (fderiv ℝ (A.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
        x) h0 _ (h3.trans (div_le_div_of_nonneg_right hEK ht.le))
  · intro j₁ j₂ j₃ h₂₁ h₃₂ hne x hx hFx hFFx
    have hcomp := composite_close A F _ t (fun a b hab x => (hInvK.close a b hab x).1)
      j₁ j₂ j₃ h₂₁ h₃₂ x
    have hy9 : A.val j₃ j₂ h₃₂ (A.val j₂ j₁ h₂₁ x) ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (9 * t) :=
      mem_ball_zero_iff.mpr
        (norm_lt_of_close _ _ _ t ht hE4 (mem_ball_zero_iff.mp hFFx) hcomp)
    have h₃₁ : G.Adj j₃ j₁ :=
      hB j₁ j₂ j₃ h₂₁ h₃₂ hne
        ⟨A.val j₃ j₂ h₃₂ (A.val j₂ j₁ h₂₁ x),
          ⟨A.val j₂ j₁ h₂₁ x, ⟨x, hx, rfl⟩, rfl⟩, hy9⟩
    refine ⟨h₃₁, ?_⟩
    obtain ⟨v, hv, ℓ₁, ℓ₂, ℓ₃, h12, h23, h13, hv1, hv2, hv3, hlt₁, hlt₂⟩ :=
      exists_sorted_triangle G c j₁ j₂ j₃ h₂₁ h₃₂ h₃₁ hproper
    have hmem : mkColourTriple (c (v 2)) (c (v 1)) (c (v 0)) ∈ colourTriples N :=
      (mem_colourTriples _ _ _).mpr ⟨hlt₁, hlt₂⟩
    obtain ⟨m, hm⟩ := exists_colourTripleAt_eq hmem
    have hρ : 0 < (33 / 4 - ((colourTriples N).card : ℝ) / (N : ℝ) ^ 3) * t :=
      mul_pos (by linarith) ht
    have hcoc := hSK (c (v 2)) (c (v 1)) (c (v 0)) hlt₁ hlt₂ ⟨m, m.isLt, hm⟩ v hv rfl rfl rfl hρ
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * t) ⊆
        Metric.ball 0 ((33 / 4 - ((colourTriples N).card : ℝ) / (N : ℝ) ^ 3) * t) :=
      Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hr8.le ht.le)
    subst hv1 hv2 hv3
    exact hcoc ℓ₁ ℓ₂ ℓ₃ h12 h23 h13 x (hsub hx) (hsub hFx) (hsub hFFx)


/-- Provider for the corrected global Theorem 7.5. -/
theorem smooth_global_cocycle_modification_proof :
    ∀ (n M : ℕ), ∃ C βbar : ℝ, 0 < C ∧ 0 < βbar ∧
    ∀ (t : ℝ) (_ht : 0 < t) (N : ℕ) (_hN : 3 ≤ N) (_hNM : N ≤ M)
      {J : Type*} [Countable J] (G : SimpleGraph J) (c : J → Fin N)
      (_hproper : ∀ a b : J, G.Adj a b → c a ≠ c b)
      (_hnbr : ∀ a : J, Set.InjOn c (G.neighborSet a))
      (A : {A : (a b : J) → G.Adj a b →
          (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) //
        ∀ (a b : J) (hab : G.Adj a b), A b a hab.symm = (A a b hab).symm})
      (_hB : ∀ (j₁ j₂ j₃ : J) (h₂₁ : G.Adj j₂ j₁) (h₃₂ : G.Adj j₃ j₂), j₁ ≠ j₃ →
        ((A.val j₃ j₂ h₃₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ''
          ((A.val j₂ j₁ h₂₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ''
            Metric.ball 0 (8 * t)) ∩ Metric.ball 0 (9 * t)).Nonempty → G.Adj j₃ j₁)
      (β : ℝ) (_hβ₀ : 0 ≤ β) (_hβ : β < βbar)
      (_hC : ∀ (j₁ j₂ j₃ : J) (h₂₁ : G.Adj j₂ j₁) (h₃₂ : G.Adj j₃ j₂) (h₃₁ : G.Adj j₃ j₁)
        (x : EuclideanSpace ℝ (Fin n)), x ∈ Metric.ball 0 (10 * t) →
        ‖A.val j₃ j₂ h₃₂ (A.val j₂ j₁ h₂₁ x) - A.val j₃ j₁ h₃₁ x‖ ≤ β * t),
    ∃ F : {F : (a b : J) → G.Adj a b →
          (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
        ∀ (a b : J) (hab : G.Adj a b), F b a hab.symm = (F a b hab).symm},
      (∀ (a b : J) (hab : G.Adj a b),
        ContDiff ℝ ∞ (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) ∧
      (∀ (a b : J) (hab : G.Adj a b) (x : EuclideanSpace ℝ (Fin n)),
        ‖F.val a b hab x - A.val a b hab x‖ ≤ C * β * t ∧
        ‖fderiv ℝ (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
          fderiv ℝ (A.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖
            ≤ C * β ∧
        ‖fderiv ℝ (fderiv ℝ
            (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x -
          fderiv ℝ (fderiv ℝ
            (A.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖
            ≤ C * β / t) ∧
      (∀ (j₁ j₂ j₃ : J) (h₂₁ : G.Adj j₂ j₁) (h₃₂ : G.Adj j₃ j₂), j₁ ≠ j₃ →
        ∀ x : EuclideanSpace ℝ (Fin n), x ∈ Metric.ball 0 (8 * t) →
          F.val j₂ j₁ h₂₁ x ∈ Metric.ball 0 (8 * t) →
          F.val j₃ j₂ h₃₂ (F.val j₂ j₁ h₂₁ x) ∈ Metric.ball 0 (8 * t) →
          ∃ h₃₁ : G.Adj j₃ j₁,
            F.val j₃ j₁ h₃₁ x = F.val j₃ j₂ h₃₂ (F.val j₂ j₁ h₂₁ x)) := by
  intro n M
  by_cases hM : M < 3
  · refine ⟨1, 1, one_pos, one_pos, ?_⟩
    intro t ht N hN hNM
    exfalso
    omega
  · have hM3 : 3 ≤ M := not_lt.mp hM
    have hP : 2 ≤ 10 * M ^ 3 := (global_schedule_constants_pos M hM3 1 1 one_pos one_pos).1
    obtain ⟨C₁, δ₁, hC₁, hδ₁, hlocal⟩ := exists_localModificationProperty n (10 * M ^ 3) hP
    obtain ⟨-, -, hCpow, -, hβpos⟩ := global_schedule_constants_pos M hM3 C₁ δ₁ hC₁ hδ₁
    refine ⟨(max C₁ 1 + 1) ^ (M ^ 3),
      min (δ₁ / 2) (1 / (100 * (M : ℝ) ^ 3)) / (max C₁ 1 + 1) ^ (M ^ 3),
      lt_of_lt_of_le one_pos hCpow, hβpos, ?_⟩
    intro t ht N hN hNM J _ G c hproper hnbr A hB β hβ₀ hβ hC
    exact final_assembly n M hP C₁ δ₁ hC₁ hδ₁ hlocal t ht N hN hNM G c hproper hnbr A hB β hβ₀
      hβ hC

end ReifenbergCheegerColding
