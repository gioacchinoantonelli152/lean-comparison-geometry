module

public import RicciGeometry.Cone.VolumeConeLines
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# A proper space that is a metric cone at every point is Euclidean

Supporting infrastructure for the converse part of Theorem 16.18 (p. 100): the rigidity step "a limit space which is a metric cone
with respect to each of its points is `ℝᵏ`".

Fix a base point `o`. The Gram kernel `K(a, b) = (d(o,a)² + d(o,b)² − d(a,b)²)/2` is affine along
every line (`coneGram_line`, from `exists_dist_sq_line`), so the functions `K(x, ·)`, `x ∈ Y`, form a
linear subspace of `Y → ℝ` (`coneSubmodule`: sums and multiples are realized by points on lines,
`exists_coneGram_add`, `exists_coneGram_smul`), on which `⟨K(x, ·), K(y, ·)⟩ := K(x, y)` is an inner
product whose distance is the distance of `Y` (`dist_sq_eq_coneGram`). Properness gives finite
dimension (Riesz).

* **`exists_isometryEquiv_euclideanSpace_of_isConeData`** — if `Y` is proper and `IsConeData z`
  holds for every `z : Y`, then for every `o` there are `k` and an isometry `Y ≃ᵢ ℝᵏ` sending `o`
  to `0`.
-/

@[expose] public section

noncomputable section

open Set Metric Real

universe u

namespace RicciGeometry

variable {Y : Type u} [MetricSpace Y]

/-- The Gram kernel at `o`: `K(a, b) = (d(o, a)² + d(o, b)² − d(a, b)²)/2`. -/
def coneGram (o a b : Y) : ℝ := (dist o a ^ 2 + dist o b ^ 2 - dist a b ^ 2) / 2

theorem coneGram_comm (o a b : Y) : coneGram o a b = coneGram o b a := by
  unfold coneGram; rw [dist_comm a b]; ring

theorem coneGram_base (o b : Y) : coneGram o o b = 0 := by
  unfold coneGram; rw [dist_self]; ring

theorem coneGram_self (o a : Y) : coneGram o a a = dist o a ^ 2 := by
  unfold coneGram; rw [dist_self]; ring

theorem dist_sq_eq_coneGram (o a b : Y) :
    dist a b ^ 2 = coneGram o a a + coneGram o b b - 2 * coneGram o a b := by
  unfold coneGram; rw [dist_self, dist_self]; ring

/-- The Gram kernel is affine along lines of a space that is a cone at every point. -/
theorem coneGram_line (H : ∀ z : Y, IsConeData z) {ℓ : ℝ → Y}
    (hℓ : ∀ s t, dist (ℓ s) (ℓ t) = |s - t|) (o c : Y) :
    ∃ A B : ℝ, ∀ t, coneGram o (ℓ t) c = A + B * t := by
  obtain ⟨β, γ, h⟩ := exists_dist_sq_line hℓ (H _) (H _) c
  obtain ⟨β', γ', h'⟩ := exists_dist_sq_line hℓ (H _) (H _) o
  refine ⟨(dist o c ^ 2 + γ' - γ) / 2, (β' - β) / 2, fun t ↦ ?_⟩
  unfold coneGram
  rw [h' t, dist_comm (ℓ t) c, h t]
  ring

/-- Multiples of `K(x, ·)` are realized by points. -/
theorem exists_coneGram_smul (H : ∀ z : Y, IsConeData z) (o x : Y) (s : ℝ) :
    ∃ y, ∀ c, coneGram o y c = s * coneGram o x c := by
  by_cases hx : o = x
  · subst hx
    exact ⟨o, fun c ↦ by rw [coneGram_base, mul_zero]⟩
  obtain ⟨ℓ, hℓ, h0, hD⟩ := exists_line_of_isConeData (H o) (H x) hx
  refine ⟨ℓ (s * dist o x), fun c ↦ ?_⟩
  obtain ⟨A, B, hAB⟩ := coneGram_line H hℓ o c
  have e0 := hAB 0
  rw [h0, coneGram_base, mul_zero, add_zero] at e0
  have e1 := hAB (dist o x)
  rw [hD] at e1
  rw [hAB, e1, ← e0]
  ring

/-- Sums of `K(a, ·)` and `K(b, ·)` are realized by points. -/
theorem exists_coneGram_add (H : ∀ z : Y, IsConeData z) (o a b : Y) :
    ∃ y, ∀ c, coneGram o y c = coneGram o a c + coneGram o b c := by
  by_cases hab : a = b
  · subst hab
    obtain ⟨y, hy⟩ := exists_coneGram_smul H o a 2
    exact ⟨y, fun c ↦ by rw [hy]; ring⟩
  obtain ⟨ℓ, hℓ, h0, hD⟩ := exists_line_of_isConeData (H a) (H b) hab
  obtain ⟨y, hy⟩ := exists_coneGram_smul H o (ℓ (dist a b / 2)) 2
  refine ⟨y, fun c ↦ ?_⟩
  obtain ⟨A, B, hAB⟩ := coneGram_line H hℓ o c
  have e0 := hAB 0
  rw [h0, mul_zero, add_zero] at e0
  have e1 := hAB (dist a b)
  rw [hD] at e1
  rw [hy, hAB, e0, e1]
  ring

/-- The function `K(x, ·)`. -/
def coneGramFun (o x : Y) : Y → ℝ := fun c ↦ coneGram o x c

theorem coneGramFun_injective (o : Y) : Function.Injective (coneGramFun o) := by
  intro x y h
  have h1 : coneGram o x x = coneGram o y x := congrFun h x
  have h2 : coneGram o x y = coneGram o y y := congrFun h y
  rw [coneGram_comm o y x] at h1
  have h3 : dist x y ^ 2 = 0 := by rw [dist_sq_eq_coneGram o x y]; linarith
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)

/-- The linear span of the functions `K(x, ·)`, which is their set. -/
def coneSubmodule (H : ∀ z : Y, IsConeData z) (o : Y) : Submodule ℝ (Y → ℝ) where
  carrier := Set.range (coneGramFun o)
  zero_mem' := ⟨o, funext fun c ↦ coneGram_base o c⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    obtain ⟨y, hy⟩ := exists_coneGram_add H o a b
    exact ⟨y, funext fun c ↦ hy c⟩
  smul_mem' := by
    rintro s _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := exists_coneGram_smul H o x s
    exact ⟨y, funext fun c ↦ hy c⟩

/-- The vector space of the functions `K(x, ·)` (a type synonym, carrying no topology). -/
def ConeVec (H : ∀ z : Y, IsConeData z) (o : Y) : Type u := ↥(coneSubmodule H o)

namespace ConeVec

variable {H : ∀ z : Y, IsConeData z} {o : Y}

instance : AddCommGroup (ConeVec H o) := inferInstanceAs (AddCommGroup ↥(coneSubmodule H o))

instance : Module ℝ (ConeVec H o) := inferInstanceAs (Module ℝ ↥(coneSubmodule H o))

/-- The underlying function. -/
def val (f : ConeVec H o) : Y → ℝ := (f : ↥(coneSubmodule H o)).1

theorem val_mem (f : ConeVec H o) : f.val ∈ Set.range (coneGramFun o) :=
  (f : ↥(coneSubmodule H o)).2

/-- The point representing `f`. -/
def pt (f : ConeVec H o) : Y := Classical.choose (val_mem f)

theorem coneGramFun_pt (f : ConeVec H o) : coneGramFun o f.pt = f.val :=
  Classical.choose_spec (val_mem f)

/-- The vector of a point. -/
def mk (x : Y) : ConeVec H o := (⟨coneGramFun o x, ⟨x, rfl⟩⟩ : ↥(coneSubmodule H o))

theorem val_mk (x : Y) : (mk x : ConeVec H o).val = coneGramFun o x := rfl

theorem val_add (f g : ConeVec H o) : (f + g).val = f.val + g.val := rfl

theorem val_smul (r : ℝ) (f : ConeVec H o) : (r • f).val = r • f.val := rfl

theorem val_zero : (0 : ConeVec H o).val = 0 := rfl

theorem ext {f g : ConeVec H o} (h : f.val = g.val) : f = g :=
  Subtype.ext (p := fun v ↦ v ∈ coneSubmodule H o) h

theorem pt_mk (x : Y) : (mk x : ConeVec H o).pt = x :=
  coneGramFun_injective o (by rw [coneGramFun_pt, val_mk])

theorem mk_pt (f : ConeVec H o) : mk f.pt = f :=
  ext (by rw [val_mk, coneGramFun_pt])

theorem val_apply_pt (f g : ConeVec H o) : f.val g.pt = coneGram o f.pt g.pt :=
  (congrFun (coneGramFun_pt f) g.pt).symm

/-- The inner product `⟨K(x, ·), K(y, ·)⟩ = K(x, y)`. -/
@[instance_reducible]
def core : InnerProductSpace.Core ℝ (ConeVec H o) where
  inner f g := f.val g.pt
  conj_inner_symm f g := by
    show (starRingEnd ℝ) (g.val f.pt) = f.val g.pt
    rw [conj_trivial, val_apply_pt, val_apply_pt, coneGram_comm]
  re_inner_nonneg f := by
    show 0 ≤ RCLike.re (f.val f.pt)
    rw [RCLike.re_to_real, val_apply_pt, coneGram_self]
    positivity
  add_left f g h := by
    show (f + g).val h.pt = f.val h.pt + g.val h.pt
    rw [val_add]; rfl
  smul_left f g r := by
    show (r • f).val g.pt = (starRingEnd ℝ) r * f.val g.pt
    rw [val_smul, conj_trivial]; rfl
  definite f hf := by
    have h0 : coneGram o f.pt f.pt = 0 := (val_apply_pt f f) ▸ hf
    rw [coneGram_self] at h0
    have hpt : f.pt = o := (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)).symm
    apply ext
    rw [← coneGramFun_pt f, hpt, val_zero]
    funext c
    exact coneGram_base o c

end ConeVec

/-- **A proper space which is a metric cone with respect to every point is Euclidean**: if
`IsConeData z` holds for every `z : Y` and `Y` is proper, then for every `o : Y` there are `k` and
an isometry `Y ≃ᵢ ℝᵏ` sending `o` to `0`. -/
theorem exists_isometryEquiv_euclideanSpace_of_isConeData [ProperSpace Y]
    (H : ∀ z : Y, IsConeData z) (o : Y) :
    ∃ (k : ℕ) (e : Y ≃ᵢ EuclideanSpace ℝ (Fin k)), e o = 0 := by
  let _ : InnerProductSpace.Core ℝ (ConeVec H o) := ConeVec.core
  let _ : NormedAddCommGroup (ConeVec H o) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ _ _ _ _ ConeVec.core
  let _ : InnerProductSpace ℝ (ConeVec H o) := InnerProductSpace.ofCore _
  have hinner : ∀ f g : ConeVec H o, @inner ℝ _ _ f g = coneGram o f.pt g.pt :=
    fun f g ↦ ConeVec.val_apply_pt f g
  have hdist : ∀ x y : Y, dist (ConeVec.mk x : ConeVec H o) (ConeVec.mk y) = dist x y := by
    intro x y
    have hsq : dist (ConeVec.mk x : ConeVec H o) (ConeVec.mk y) ^ 2 = dist x y ^ 2 := by
      rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
        inner_sub_right, hinner, hinner, hinner, hinner, ConeVec.pt_mk, ConeVec.pt_mk,
        coneGram_comm o y x, dist_sq_eq_coneGram o x y]
      ring
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 hsq
  let E : Y ≃ᵢ ConeVec H o :=
    { toFun := ConeVec.mk
      invFun := ConeVec.pt
      left_inv := ConeVec.pt_mk
      right_inv := ConeVec.mk_pt
      isometry_toFun := Isometry.of_dist_eq hdist }
  have : LocallyCompactSpace (ConeVec H o) :=
    E.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : FiniteDimensional ℝ (ConeVec H o) := FiniteDimensional.of_locallyCompactSpace ℝ
  let L := (stdOrthonormalBasis ℝ (ConeVec H o)).repr
  refine ⟨_, E.trans L.toIsometryEquiv, ?_⟩
  have hE : E o = 0 := ConeVec.ext (by
    show coneGramFun o o = 0
    funext c
    exact coneGram_base o c)
  show L (E o) = 0
  rw [hE, map_zero]
