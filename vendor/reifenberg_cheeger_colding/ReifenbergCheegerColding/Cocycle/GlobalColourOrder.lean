module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Powerset

/-!
# Colour-triple order helpers
-/

public section
namespace ReifenbergCheegerColding

/-- Colour triples `(a₃, a₂, a₁)` ordered lexicographically, `a₃` primary (corrected
Theorem 7.5 schedule, R-COCYCLE-SCHEDULE-1). The nested `Lex` makes this a linear order. -/
abbrev ColourTriple (N : ℕ) := Lex (Fin N × Lex (Fin N × Fin N))

/-- The colour triple with top colour `a₃`, middle `a₂`, bottom `a₁`. -/
@[expose] def mkColourTriple {N : ℕ} (a₃ a₂ a₁ : Fin N) : ColourTriple N := toLex (a₃, toLex (a₂, a₁))

/-- The strictly decreasing colour triples `a₁ < a₂ < a₃`. -/
def colourTriples (N : ℕ) : Finset (ColourTriple N) :=
  ((Finset.univ : Finset (Fin N × Fin N × Fin N)).filter
      (fun p => p.2.2 < p.2.1 ∧ p.2.1 < p.1)).image
    (fun p => mkColourTriple p.1 p.2.1 p.2.2)

/-- Increasing enumeration `T_0 < T_1 < ...` of the colour triples. -/
def colourTripleAt (N : ℕ) : Fin (colourTriples N).card ↪o ColourTriple N :=
  (colourTriples N).orderEmbOfFin rfl

/-- Lexicographic comparison of colour triples, unfolded. -/
private theorem mkColourTriple_lt_iff {N : ℕ} (a₃ a₂ a₁ b₃ b₂ b₁ : Fin N) :
    mkColourTriple a₃ a₂ a₁ < mkColourTriple b₃ b₂ b₁ ↔
      a₃ < b₃ ∨ a₃ = b₃ ∧ (a₂ < b₂ ∨ a₂ = b₂ ∧ a₁ < b₁) := by
  simp only [mkColourTriple, Prod.Lex.toLex_lt_toLex]

private theorem mkColourTriple_eq_iff {N : ℕ} {a₃ a₂ a₁ b₃ b₂ b₁ : Fin N} :
    mkColourTriple a₃ a₂ a₁ = mkColourTriple b₃ b₂ b₁ ↔ a₃ = b₃ ∧ a₂ = b₂ ∧ a₁ = b₁ := by
  simp only [mkColourTriple, toLex_inj, Prod.mk.injEq]

/-- Every colour of `{a₃, a₂, a₁}` with `a₁ < a₂ < a₃` is at most `a₃`. -/
private theorem le_top_of_mem_colours {N : ℕ} {a₃ a₂ a₁ x : Fin N} (h₁₂ : a₁ < a₂)
    (h₂₃ : a₂ < a₃) (hx : x = a₃ ∨ x = a₂ ∨ x = a₁) : x ≤ a₃ := by
  rcases hx with h | h | h
  · exact le_of_eq h
  · exact h.trans_le h₂₃.le
  · exact h.trans_le (lt_trans h₁₂ h₂₃).le

/-- A colour of `{a₃, a₂, a₁}` with `a₁ < a₂` that lies below `a₃` is at most `a₂`. -/
private theorem le_mid_of_mem_colours {N : ℕ} {a₃ a₂ a₁ x : Fin N} (h₁₂ : a₁ < a₂)
    (hx : x = a₃ ∨ x = a₂ ∨ x = a₁) (hlt : x < a₃) : x ≤ a₂ := by
  rcases hx with h | h | h
  · exact absurd (lt_of_eq_of_lt h.symm hlt) (lt_irrefl _)
  · exact le_of_eq h
  · exact h.trans_le h₁₂.le

/-- Strictly decreasing triples are determined by their underlying three-element sets. -/
private theorem eq_of_colour_set_eq {N : ℕ} {a₃ a₂ a₁ b₃ b₂ b₁ : Fin N}
    (ha₁ : a₁ < a₂) (ha₂ : a₂ < a₃) (hb₁ : b₁ < b₂) (hb₂ : b₂ < b₃)
    (hs : ({a₃, a₂, a₁} : Finset (Fin N)) = {b₃, b₂, b₁}) :
    a₃ = b₃ ∧ a₂ = b₂ ∧ a₁ = b₁ := by
  have hmem : ∀ x : Fin N, (x = a₃ ∨ x = a₂ ∨ x = a₁) ↔ (x = b₃ ∨ x = b₂ ∨ x = b₁) := by
    intro x
    simpa only [Finset.mem_insert, Finset.mem_singleton] using Finset.ext_iff.mp hs x
  have e₃ : a₃ = b₃ :=
    le_antisymm (le_top_of_mem_colours hb₁ hb₂ ((hmem a₃).mp (Or.inl rfl)))
      (le_top_of_mem_colours ha₁ ha₂ ((hmem b₃).mpr (Or.inl rfl)))
  have e₂ : a₂ = b₂ :=
    le_antisymm
      (le_mid_of_mem_colours hb₁ ((hmem a₂).mp (Or.inr (Or.inl rfl)))
        (lt_of_lt_of_eq ha₂ e₃))
      (le_mid_of_mem_colours ha₁ ((hmem b₂).mpr (Or.inr (Or.inl rfl)))
        (lt_of_lt_of_eq hb₂ e₃.symm))
  refine ⟨e₃, e₂, ?_⟩
  rcases (hmem a₁).mp (Or.inr (Or.inr rfl)) with h | h | h
  · exact absurd (lt_of_lt_of_eq (lt_trans (lt_of_lt_of_eq ha₁ e₂) hb₂) h.symm)
      (lt_irrefl _)
  · exact absurd (lt_of_lt_of_eq (lt_of_lt_of_eq ha₁ e₂) h.symm) (lt_irrefl _)
  · exact h

theorem colourTriples_card_le (N : ℕ) : (colourTriples N).card ≤ N.choose 3 := by
  unfold colourTriples
  have hpow : (Finset.powersetCard 3 (Finset.univ : Finset (Fin N))).card = N.choose 3 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  refine le_trans Finset.card_image_le (le_trans ?_ hpow.le)
  refine Finset.card_le_card_of_injOn
    (fun p : Fin N × Fin N × Fin N => ({p.1, p.2.1, p.2.2} : Finset (Fin N))) ?_ ?_
  · intro p hp
    obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    refine Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩)
    exact Finset.card_eq_three.mpr
      ⟨p.1, p.2.1, p.2.2, h₂.ne', (lt_trans h₁ h₂).ne', h₁.ne', rfl⟩
  · rintro ⟨a₃, a₂, a₁⟩ hp ⟨b₃, b₂, b₁⟩ hq hs
    have hp' : a₁ < a₂ ∧ a₂ < a₃ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    have hq' : b₁ < b₂ ∧ b₂ < b₃ := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_colour_set_eq hp'.1 hp'.2 hq'.1 hq'.2 hs
    rfl

theorem mem_colourTriples {N : ℕ} (a₃ a₂ a₁ : Fin N) :
    mkColourTriple a₃ a₂ a₁ ∈ colourTriples N ↔ a₁ < a₂ ∧ a₂ < a₃ := by
  unfold colourTriples
  constructor
  · intro h
    obtain ⟨⟨b₃, b₂, b₁⟩, hp, hq⟩ := Finset.mem_image.mp h
    have hp' : b₁ < b₂ ∧ b₂ < b₃ := (Finset.mem_filter.mp hp).2
    have hq' : mkColourTriple b₃ b₂ b₁ = mkColourTriple a₃ a₂ a₁ := hq
    obtain ⟨rfl, rfl, rfl⟩ := mkColourTriple_eq_iff.mp hq'
    exact hp'
  · intro h
    exact Finset.mem_image.mpr ⟨(a₃, a₂, a₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

theorem exists_mk_of_mem_colourTriples {N : ℕ} {τ : ColourTriple N} (hτ : τ ∈ colourTriples N) :
    ∃ a₃ a₂ a₁ : Fin N, a₁ < a₂ ∧ a₂ < a₃ ∧ τ = mkColourTriple a₃ a₂ a₁ := by
  unfold colourTriples at hτ
  obtain ⟨⟨a₃, a₂, a₁⟩, hp, hq⟩ := Finset.mem_image.mp hτ
  have hp' : a₁ < a₂ ∧ a₂ < a₃ := (Finset.mem_filter.mp hp).2
  exact ⟨a₃, a₂, a₁, hp'.1, hp'.2, hq.symm⟩

theorem colourTripleAt_mem (N : ℕ) (k : Fin (colourTriples N).card) :
    colourTripleAt N k ∈ colourTriples N :=
  Finset.orderEmbOfFin_mem (colourTriples N) rfl k

theorem exists_colourTripleAt_eq {N : ℕ} {τ : ColourTriple N} (hτ : τ ∈ colourTriples N) :
    ∃ k : Fin (colourTriples N).card, colourTripleAt N k = τ := by
  have hr : Set.range (colourTripleAt N) = ↑(colourTriples N) :=
    Finset.range_orderEmbOfFin (colourTriples N) rfl
  have hτ' : τ ∈ Set.range (colourTripleAt N) := by
    rw [hr]
    exact Finset.mem_coe.mpr hτ
  obtain ⟨k, hk⟩ := hτ'
  exact ⟨k, hk⟩

theorem mkColourTriple_lt_of_top_lt {N : ℕ} {a₃ a₂ a₁ b₃ b₂ b₁ : Fin N} (h : a₃ < b₃) :
    mkColourTriple a₃ a₂ a₁ < mkColourTriple b₃ b₂ b₁ :=
  (mkColourTriple_lt_iff a₃ a₂ a₁ b₃ b₂ b₁).mpr (Or.inl h)

theorem mkColourTriple_lt_of_middle_lt {N : ℕ} {b₃ a₂ a₁ b₂ b₁ : Fin N} (h : a₂ < b₂) :
    mkColourTriple b₃ a₂ a₁ < mkColourTriple b₃ b₂ b₁ :=
  (mkColourTriple_lt_iff b₃ a₂ a₁ b₃ b₂ b₁).mpr (Or.inr ⟨rfl, Or.inl h⟩)

/-- An earlier triple containing both upper colours `b₃ > b₂` of the current triple
`(b₃, b₂, b₁)` is `(b₃, b₂, a₁)` with `a₁ < b₁` (graph node #order-affected). -/
theorem eq_of_lt_of_contains_upper {N : ℕ} {a₃ a₂ a₁ b₃ b₂ b₁ : Fin N}
    (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃) (hb : b₂ < b₃)
    (hlt : mkColourTriple a₃ a₂ a₁ < mkColourTriple b₃ b₂ b₁)
    (h₃ : b₃ = a₃ ∨ b₃ = a₂ ∨ b₃ = a₁) (h₂ : b₂ = a₃ ∨ b₂ = a₂ ∨ b₂ = a₁) :
    a₃ = b₃ ∧ a₂ = b₂ ∧ a₁ < b₁ := by
  have hb₃ : b₃ ≤ a₃ := le_top_of_mem_colours h₁₂ h₂₃ h₃
  rcases (mkColourTriple_lt_iff a₃ a₂ a₁ b₃ b₂ b₁).mp hlt with h | ⟨e₃, h | ⟨e₂, e₁⟩⟩
  · exact absurd (lt_of_lt_of_le h hb₃) (lt_irrefl _)
  · have hb₂ : b₂ ≤ a₂ := le_mid_of_mem_colours h₁₂ h₂ (lt_of_lt_of_eq hb e₃.symm)
    exact absurd (lt_of_lt_of_le h hb₂) (lt_irrefl _)
  · exact ⟨e₃, e₂, e₁⟩

end ReifenbergCheegerColding
