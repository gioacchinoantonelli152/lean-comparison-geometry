module

public import RicciGeometry.Covering.FundamentalGroupFinite
public import RicciGeometry.Covering.DeckIsometry

/-!
# Deck isometries and monodromy; the orbit map

Let `pr : M' → M` be a covering map, `x : M`, `e ∈ pr⁻¹{x}`.  The orbit map is
`g ↦ g • e` (monodromy action of `π₁(M, x)` on the fibre), written `orbitPoint`.

1. `IsCoveringMap.monodromy_comp_apply`: a continuous map `T` with `pr ∘ T = pr` commutes with
   monodromy (the proof of Mathlib's `IsQuotientCoveringMap.monodromy_toPermFiber`).
2. For a simply connected Riemannian cover: the displacement `ℓ(g) = edist e (g • e)` is
   subadditive and symmetric (`edist_orbitPoint_mul_le`, `edist_orbitPoint_inv`).
3. Uniform separation: `exists_separation_orbitPoint`, and injectivity of the orbit map.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- The orbit point `g • e` of a fibre point `e ∈ p⁻¹{x}` under the monodromy action of
`π₁(X, x)`. -/
def orbitPoint (cov : IsCoveringMap p) {x : X} (e : p ⁻¹' {x}) (g : FundamentalGroup X x) : E :=
  (cov.monodromy g.asHom e : E)

theorem orbitPoint_mem (cov : IsCoveringMap p) {x : X} (e : p ⁻¹' {x}) (g : FundamentalGroup X x) :
    p (cov.orbitPoint e g) = x :=
  (cov.monodromy g.asHom e).2

theorem orbitPoint_one (cov : IsCoveringMap p) {x : X} (e : p ⁻¹' {x}) :
    cov.orbitPoint e 1 = e := by
  have := congr_fun (cov.monodromy_refl (x := x)) e
  exact congrArg Subtype.val this

theorem orbitPoint_mul (cov : IsCoveringMap p) {x : X} (e : p ⁻¹' {x}) (g h : FundamentalGroup X x) :
    cov.orbitPoint e (g * h) =
      cov.orbitPoint ⟨cov.orbitPoint e h, cov.orbitPoint_mem e h⟩ g :=
  congrArg Subtype.val (cov.monodromy_trans_apply h.asHom g.asHom e)

/-- **Step 1.**  A continuous map `T` with `p ∘ T = p` commutes with monodromy. -/
theorem orbitPoint_comp (cov : IsCoveringMap p) {x : X} (e : p ⁻¹' {x}) {T : E → E}
    (hT : Continuous T) (hp : ∀ y, p (T y) = p y) (g : FundamentalGroup X x) :
    cov.orbitPoint ⟨T e, (hp e).trans e.2⟩ g = T (cov.orbitPoint e g) := by
  let Γ := cov.liftPathQuotient g.asHom e
  let T' : C(E, E) := ⟨T, hT⟩
  let p' : C(E, X) := ⟨p, cov.continuous⟩
  have hgp : p'.comp T' = p' := by ext y; exact hp y
  have key : cov.monodromy g.asHom ⟨T e, (hp e).trans e.2⟩ =
      ⟨T (cov.monodromy g.asHom e), (hp _).trans (cov.monodromy g.asHom e).2⟩ := by
    refine cov.monodromy_eq_of_map_eq (Γ.map T') ?_
    show (Γ.map T').map p' = _
    rw [← Path.Homotopic.Quotient.map_comp]
    convert cov.map_liftPathQuotient g.asHom e using 2
    · simp [T', p', hp]
    · simp [T', p', hp]
    · grind
  exact congrArg Subtype.val key

end IsCoveringMap

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u v

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
  {M' : Type v} [EMetricSpace M'] [ChartedSpace (𝔼 n) M'] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M']
  [RiemannianBundle (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M']

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M']
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
/-- **Step 2 (translation).**  For a deck isometry `T` and `h ∈ π₁(M, x)`: `T` carries `e`, `g • e`
to `T e`, `g • T e`.  Specialised: if `T e = h • e` then
`edist (h • e) ((g * h) • e) = edist e (g • e)`. -/
theorem IsRiemannianCover.edist_orbitPoint_mul [SimplyConnectedSpace M'] {pr : M' → M}
    (hpr : IsRiemannianCover (n := n) pr) {x : M} (e : pr ⁻¹' {x}) (g h : FundamentalGroup M x) :
    edist (hpr.isCoveringMap.orbitPoint e h) (hpr.isCoveringMap.orbitPoint e (g * h)) =
      edist (e : M') (hpr.isCoveringMap.orbitPoint e g) := by
  have hmem := hpr.isCoveringMap.orbitPoint_mem e h
  obtain ⟨T, hTp, hTe⟩ := hpr.exists_deck_isometryEquiv
    (e₁ := (e : M')) (e₂ := hpr.isCoveringMap.orbitPoint e h) (by rw [hmem]; exact e.2)
  have hc := hpr.isCoveringMap.orbitPoint_comp e (T := T) T.continuous hTp g
  have hTe' : (⟨T e, (hTp e).trans e.2⟩ : pr ⁻¹' {x}) =
      ⟨hpr.isCoveringMap.orbitPoint e h, hmem⟩ := Subtype.ext hTe
  rw [hTe'] at hc
  rw [hpr.isCoveringMap.orbitPoint_mul, hc]
  calc _ = edist (T e) (T (hpr.isCoveringMap.orbitPoint e g)) := by rw [hTe]
    _ = _ := T.edist_eq _ _

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M']
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
/-- **Step 2.**  The displacement `ℓ(g) = edist e (g • e)` is subadditive:
`ℓ(g * h) ≤ ℓ(h) + ℓ(g)`. -/
theorem IsRiemannianCover.edist_orbitPoint_mul_le [SimplyConnectedSpace M'] {pr : M' → M}
    (hpr : IsRiemannianCover (n := n) pr) {x : M} (e : pr ⁻¹' {x}) (g h : FundamentalGroup M x) :
    edist (e : M') (hpr.isCoveringMap.orbitPoint e (g * h)) ≤
      edist (e : M') (hpr.isCoveringMap.orbitPoint e h) +
        edist (e : M') (hpr.isCoveringMap.orbitPoint e g) := by
  rw [← hpr.edist_orbitPoint_mul e g h]
  exact edist_triangle _ _ _

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M']
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
/-- **Step 2.**  The displacement is symmetric: `ℓ(g⁻¹) = ℓ(g)`. -/
theorem IsRiemannianCover.edist_orbitPoint_inv [SimplyConnectedSpace M'] {pr : M' → M}
    (hpr : IsRiemannianCover (n := n) pr) {x : M} (e : pr ⁻¹' {x}) (g : FundamentalGroup M x) :
    edist (e : M') (hpr.isCoveringMap.orbitPoint e g⁻¹) =
      edist (e : M') (hpr.isCoveringMap.orbitPoint e g) := by
  have h := hpr.edist_orbitPoint_mul e g g⁻¹
  rw [mul_inv_cancel, hpr.isCoveringMap.orbitPoint_one, edist_comm] at h
  exact h

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M']
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
/-- **Step 3.**  Uniform separation of a fibre: there is `δ > 0` such that distinct points of
`pr⁻¹{x}` are at distance at least `δ`. -/
theorem IsRiemannianCover.exists_fibre_separation [SimplyConnectedSpace M'] {pr : M' → M}
    (hpr : IsRiemannianCover (n := n) pr) (x : M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b : M', pr a = x → pr b = x → a ≠ b →
      ENNReal.ofReal δ ≤ edist a b := by
  by_cases hne : Nonempty (pr ⁻¹' {x})
  swap
  · exact ⟨1, one_pos, fun a b ha _ _ ↦ (hne ⟨⟨a, ha⟩⟩).elim⟩
  obtain ⟨e⟩ := hne
  have := (hpr.isCoveringMap x).discreteTopology_fiber
  have hopen : IsOpen ({e} : Set (pr ⁻¹' {x})) := isOpen_discrete _
  obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.mp hopen
  have heU : (e : M') ∈ U := by
    have : e ∈ (Subtype.val ⁻¹' U : Set (pr ⁻¹' {x})) := by rw [hUe]; rfl
    exact this
  obtain ⟨ε, hε, hball⟩ := EMetric.isOpen_iff.mp hU _ heU
  have hε1 : (0 : ℝ≥0∞) < min ε 1 := lt_min hε one_pos
  have hfin : min ε 1 ≠ ⊤ := (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
  refine ⟨(min ε 1).toReal, ENNReal.toReal_pos hε1.ne' hfin, fun a b ha hb hab ↦ ?_⟩
  rw [ENNReal.ofReal_toReal hfin]
  obtain ⟨T, hTp, hTa⟩ := hpr.exists_deck_isometryEquiv (e₁ := a) (e₂ := (e : M'))
    (by rw [ha]; exact e.2.symm)
  by_contra hlt
  rw [not_le] at hlt
  have hmem : T b ∈ Metric.eball (e : M') ε := by
    rw [Metric.mem_eball, edist_comm, ← hTa, T.edist_eq]
    exact lt_of_lt_of_le hlt (min_le_left _ _)
  have hTbU : (⟨T b, (hTp b).trans hb⟩ : pr ⁻¹' {x}) ∈ (Subtype.val ⁻¹' U : Set (pr ⁻¹' {x})) :=
    hball hmem
  rw [hUe] at hTbU
  have : T b = T a := by
    have h1 : T b = (e : M') := congrArg Subtype.val (Set.mem_singleton_iff.mp hTbU)
    rw [h1, hTa]
  exact hab (T.injective this).symm

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M']
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
/-- **Step 3.**  Uniform separation of the orbit `{g • e}`: distinct orbit points are at distance
at least `δ`. -/
theorem IsRiemannianCover.exists_orbitPoint_separation [SimplyConnectedSpace M'] {pr : M' → M}
    (hpr : IsRiemannianCover (n := n) pr) {x : M} (e : pr ⁻¹' {x}) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g h : FundamentalGroup M x,
      hpr.isCoveringMap.orbitPoint e g ≠ hpr.isCoveringMap.orbitPoint e h →
        ENNReal.ofReal δ ≤
          edist (hpr.isCoveringMap.orbitPoint e g) (hpr.isCoveringMap.orbitPoint e h) := by
  obtain ⟨δ, hδ, h⟩ := hpr.exists_fibre_separation x
  exact ⟨δ, hδ, fun g h' hne ↦ h _ _ (hpr.isCoveringMap.orbitPoint_mem e g)
    (hpr.isCoveringMap.orbitPoint_mem e h') hne⟩

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M']
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M'] in
/-- **Step 3.**  The orbit map `g ↦ g • e` is injective (`M'` simply connected). -/
theorem IsRiemannianCover.orbitPoint_injective [SimplyConnectedSpace M'] {pr : M' → M}
    (hpr : IsRiemannianCover (n := n) pr) {x : M} (e : pr ⁻¹' {x}) :
    Function.Injective (hpr.isCoveringMap.orbitPoint e) := fun _ _ hgh ↦
  hpr.isCoveringMap.injective_monodromy_apply e (Subtype.ext hgh)

end RicciGeometry
