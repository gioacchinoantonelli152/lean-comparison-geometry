module

public import RicciGeometry.Forms.ExtDeriv

/-!
# de Rham cohomology and Betti numbers

Lecture notes, Section 5 (definition of `H^p_dR(M)` and `b_p(M)`, around
Thm 5.3 and Ex 5.12).

* `smoothForms E M p`: the submodule of smooth `p`-forms `Ω^p(M)` of `Form E M p`.
* `formDₗ E M p : smoothForms p →ₗ[ℝ] smoothForms (p+1)`: the exterior derivative `d` as a linear map.
* `closedSmoothForms E M p := ker d`, `exactSmoothForms E M p ⊆ closedSmoothForms E M (p+1)` the
  image of `d` (inside the closed `(p+1)`-forms).
* `deRhamZero E M := closedSmoothForms E M 0` (`H⁰_dR`, there are no exact `0`-forms) and
  `deRhamSucc E M p := closed (p+1)-forms ⧸ exact` (`H^{p+1}_dR`).
* `bettiNumber E M p := Module.rank ℝ H^p_dR(M)`, a cardinal (no `finrank` junk value).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter
open scoped Manifold ContDiff Topology

namespace RicciGeometry

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- `Ω^p(M)`: the `ℝ`-vector space of smooth `p`-forms (those with `C^∞` representative in every
preferred chart, `IsSmoothForm`), as a submodule of all rough `p`-forms.
Lecture notes, Section 4 (`Ω^p(M)`) and Section 5. -/
def smoothForms (p : ℕ) : Submodule ℝ (Form E M p) where
  carrier := {om | IsSmoothForm om}
  add_mem' := fun h h' ↦ IsSmoothForm.add h h'
  zero_mem' := isSmoothForm_zero
  smul_mem' := fun c _ h ↦ IsSmoothForm.smul c h

variable {E M}

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem mem_smoothForms {p : ℕ} {om : Form E M p} :
    om ∈ smoothForms E M p ↔ IsSmoothForm om := Iff.rfl

variable (E M)

/-- The exterior derivative `d : Ω^p(M) → Ω^{p+1}(M)` as an `ℝ`-linear map between the spaces of
smooth forms (`formD` is smooth, linear on smooth forms). Lecture notes, p. 18. -/
def formDₗ (p : ℕ) : smoothForms E M p →ₗ[ℝ] smoothForms E M (p + 1) where
  toFun om := ⟨formD om.1, isSmoothForm_formD om.2⟩
  map_add' om eta := Subtype.ext (formD_add om.2 eta.2)
  map_smul' c om := Subtype.ext (formD_smul c om.1)

variable {E M}

@[simp] theorem formDₗ_coe {p : ℕ} (om : smoothForms E M p) :
    ((formDₗ E M p om : smoothForms E M (p + 1)) : Form E M (p + 1)) = formD om.1 := rfl

variable (E M)

/-- The closed smooth `p`-forms `ker d ⊆ Ω^p(M)`. -/
def closedSmoothForms (p : ℕ) : Submodule ℝ (smoothForms E M p) := LinearMap.ker (formDₗ E M p)

variable {E M}

theorem mem_closedSmoothForms {p : ℕ} {om : smoothForms E M p} :
    om ∈ closedSmoothForms E M p ↔ formD om.1 = 0 := by
  show formDₗ E M p om = 0 ↔ _
  rw [Subtype.ext_iff]; rfl

variable (E M)

/-- The closed smooth `p`-forms `{ω ∈ Ω^p(M) | dω = 0}`, as a submodule of all rough `p`-forms. -/
def closedForms (p : ℕ) : Submodule ℝ (Form E M p) :=
  (closedSmoothForms E M p).map (smoothForms E M p).subtype

/-- The exact smooth `(p+1)`-forms `dΩ^p(M)`, as a submodule of all rough `(p+1)`-forms. -/
def exactForms (p : ℕ) : Submodule ℝ (Form E M (p + 1)) :=
  (LinearMap.range (formDₗ E M p)).map (smoothForms E M (p + 1)).subtype

variable {E M}

theorem mem_closedForms {p : ℕ} {om : Form E M p} :
    om ∈ closedForms E M p ↔ IsSmoothForm om ∧ formD om = 0 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.2, mem_closedSmoothForms.1 hx⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨om, h1⟩, mem_closedSmoothForms.2 h2, rfl⟩

theorem mem_exactForms {p : ℕ} {om : Form E M (p + 1)} :
    om ∈ exactForms E M p ↔ ∃ eta : Form E M p, IsSmoothForm eta ∧ formD eta = om := by
  constructor
  · rintro ⟨x, ⟨eta, rfl⟩, rfl⟩
    exact ⟨eta.1, eta.2, rfl⟩
  · rintro ⟨eta, h1, rfl⟩
    exact ⟨formDₗ E M p ⟨eta, h1⟩, ⟨⟨eta, h1⟩, rfl⟩, rfl⟩

/-- Exact forms are closed (`d² = 0`). -/
theorem exactForms_le_closedForms (p : ℕ) : exactForms E M p ≤ closedForms E M (p + 1) := by
  intro om hom
  obtain ⟨eta, h1, rfl⟩ := mem_exactForms.1 hom
  exact mem_closedForms.2 ⟨isSmoothForm_formD h1, formD_formD h1⟩

variable (E M)

/-- `H⁰_dR(M)`: the closed smooth `0`-forms (there are no exact `0`-forms). -/
abbrev deRhamZero : Type _ := closedSmoothForms E M 0

/-- `H^{p+1}_dR(M)`: closed smooth `(p+1)`-forms modulo exact smooth `(p+1)`-forms, realised as
the image of the closed forms in `Ω^{p+1} ⧸ dΩ^p` (lecture
notes Section 5). By `exactForms_le_closedForms` this is `closed ⧸ exact`. -/
def deRhamSucc (p : ℕ) : Submodule ℝ (Form E M (p + 1) ⧸ exactForms E M p) :=
  (closedForms E M (p + 1)).map (exactForms E M p).mkQ

theorem mem_deRhamSucc {p : ℕ} {c : Form E M (p + 1) ⧸ exactForms E M p} :
    c ∈ deRhamSucc E M p ↔
      ∃ om : Form E M (p + 1), IsSmoothForm om ∧ formD om = 0 ∧ (exactForms E M p).mkQ om = c := by
  constructor
  · rintro ⟨om, hom, rfl⟩
    obtain ⟨h1, h2⟩ := mem_closedForms.1 hom
    exact ⟨om, h1, h2, rfl⟩
  · rintro ⟨om, h1, h2, rfl⟩
    exact ⟨om, mem_closedForms.2 ⟨h1, h2⟩, rfl⟩

/-- The Betti number `b_p(M) = dim_ℝ H^p_dR(M)` (lecture notes, Section 5, Thm 5.3, Ex 5.12),
as a cardinal: `Module.rank ℝ H^p_dR(M)`. -/
def bettiNumber : ℕ → Cardinal
  | 0 => Module.rank ℝ (deRhamZero E M)
  | p + 1 => Module.rank ℝ ↥(deRhamSucc E M p)

end RicciGeometry
