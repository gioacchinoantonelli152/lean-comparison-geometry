module

public import RicciGeometry.Topology.DegreeLevelInterior
public import RicciGeometry.Topology.DegreeLevelBoundary
public import RicciGeometry.Topology.ParityCount

/-!
# Parity of the end fibres of a regular level set

`even_ncard_ends_of_regular`: if the level set `levelSet u U a v z` is compact, every point of it is
regular for `(t, x) ↦ u x - (a + t • v)`, and `x` is a regular point of `u` at the end times, then
`#{x ∈ U | u x = a + z} + #{x ∈ U | u x = a + v + z}` is even. Proof: arc charts
(`exists_param_interior`, `exists_param_boundary`) and the boundary parity of compact arc-manifolds
(`finite_and_even_of_arcCharts`).
-/

@[expose] public section

noncomputable section

namespace RicciGeometry

open Set Filter Function
open scoped Manifold ContDiff Topology

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]

theorem even_ncard_ends_of_regular {u : M → 𝔼 n} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ u U) {a v z : 𝔼 n}
    (hcpt : IsCompact (levelSet u U a v z))
    (hreg : ∀ p ∈ levelSet u U a v z,
      Surjective (fun q : ℝ × 𝔼 n => mderivE u p.2 q.2 - q.1 • v))
    (hend : ∀ p ∈ levelSet u U a v z, (p.1 = 0 ∨ p.1 = 1) →
      Surjective (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) u p.2)) :
    Even ({x | x ∈ U ∧ u x = a + z}.ncard + {x | x ∈ U ∧ u x = a + v + z}.ncard) := by
  classical
  set L := levelSet u U a v z
  have : CompactSpace L := isCompact_iff_compactSpace.1 hcpt
  set B : Set L := {q | (q : ℝ × M).1 = 0 ∨ (q : ℝ × M).1 = 1}
  have hcharts : ∀ q : L, ∃ γ : ℝ → L, IsArcChart γ (arcDomain B q) ∧ γ 0 = q ∧
      ∀ θ ∈ arcDomain B q, θ ≠ 0 → γ θ ∉ B := by
    rintro ⟨⟨t₀, x₀⟩, hq⟩
    by_cases hB : t₀ = 0 ∨ t₀ = 1
    · have hqB : (⟨(t₀, x₀), hq⟩ : L) ∈ B := hB
      rw [arcDomain_of_mem hqB]
      obtain ⟨γ₀, hγ₀, h0, havoid⟩ := exists_param_boundary hU hu hq hB (hend _ hq hB)
      obtain ⟨γ, hγ, hval⟩ := exists_arcChart_of_isLevelParam hγ₀ ⟨(t₀, x₀), hq⟩
      refine ⟨γ, hγ, Subtype.ext ?_, fun θ hθ hθ0 hθB => ?_⟩
      · rw [hval 0 ⟨le_rfl, one_pos⟩, h0]
      · have h1 := havoid θ hθ hθ0
        rw [← hval θ hθ] at h1
        rcases hθB with h | h
        · rw [h] at h1; exact lt_irrefl _ h1.1
        · rw [h] at h1; exact lt_irrefl _ h1.2
    · have hqB : (⟨(t₀, x₀), hq⟩ : L) ∉ B := hB
      rw [arcDomain_of_notMem hqB]
      push Not at hB
      have ht₀ : t₀ ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hq.1.1 (Ne.symm hB.1), lt_of_le_of_ne hq.1.2 hB.2⟩
      obtain ⟨γ₀, hγ₀, h0, hin⟩ := exists_param_interior hU hu hq ht₀ (hreg _ hq)
      obtain ⟨γ, hγ, hval⟩ := exists_arcChart_of_isLevelParam hγ₀ ⟨(t₀, x₀), hq⟩
      refine ⟨γ, hγ, Subtype.ext ?_, fun θ hθ _ hθB => ?_⟩
      · rw [hval 0 ⟨by norm_num, one_pos⟩, h0]
      · have h1 := hin θ hθ
        rw [← hval θ hθ] at h1
        rcases hθB with h | h
        · rw [h] at h1; exact lt_irrefl _ h1.1
        · rw [h] at h1; exact lt_irrefl _ h1.2
  obtain ⟨hBfin, hBeven⟩ := finite_and_even_of_arcCharts B hcharts
  -- identify the boundary with the two end fibres
  set F₀ := {x | x ∈ U ∧ u x = a + z}
  set F₁ := {x | x ∈ U ∧ u x = a + v + z}
  have himg : Subtype.val '' B = ((fun x => ((0 : ℝ), x)) '' F₀) ∪ ((fun x => ((1 : ℝ), x)) '' F₁) := by
    ext ⟨t, x⟩
    constructor
    · rintro ⟨⟨p, hp⟩, hpB, hpe⟩
      have hpB' : p.1 = 0 ∨ p.1 = 1 := hpB
      change p = (t, x) at hpe
      subst hpe
      rcases hpB' with h | h
      · refine Or.inl ⟨x, ⟨hp.2.1, ?_⟩, ?_⟩
        · have := hp.2.2
          rw [h, zero_smul, add_zero, sub_eq_iff_eq_add] at this
          rw [this, add_comm]
        · exact Prod.ext h.symm rfl
      · refine Or.inr ⟨x, ⟨hp.2.1, ?_⟩, ?_⟩
        · have := hp.2.2
          rw [h, one_smul, sub_eq_iff_eq_add] at this
          rw [this, add_comm z]
        · exact Prod.ext h.symm rfl
    · rintro (⟨x', ⟨hxU, hx⟩, he⟩ | ⟨x', ⟨hxU, hx⟩, he⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
        refine ⟨⟨(0, x'), ⟨⟨le_rfl, zero_le_one⟩, hxU, ?_⟩⟩, Or.inl rfl, rfl⟩
        simp [hx]
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
        refine ⟨⟨(1, x'), ⟨⟨zero_le_one, le_rfl⟩, hxU, ?_⟩⟩, Or.inr rfl, rfl⟩
        simp only [one_smul, hx]
        abel
  have hfin : (Subtype.val '' B).Finite := hBfin.image _
  rw [himg] at hfin
  have hF₀fin : F₀.Finite :=
    (hfin.subset subset_union_left).of_finite_image (fun _ _ _ _ h => (Prod.ext_iff.1 h).2)
  have hF₁fin : F₁.Finite :=
    (hfin.subset subset_union_right).of_finite_image (fun _ _ _ _ h => (Prod.ext_iff.1 h).2)
  have hcard : B.ncard = F₀.ncard + F₁.ncard := by
    rw [← ncard_image_of_injective B Subtype.val_injective, himg,
      ncard_union_eq _ (hF₀fin.image _) (hF₁fin.image _),
      ncard_image_of_injective _ (fun _ _ h => (Prod.ext_iff.1 h).2),
      ncard_image_of_injective _ (fun _ _ h => (Prod.ext_iff.1 h).2)]
    rw [Set.disjoint_left]
    rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩
    exact zero_ne_one (congrArg Prod.fst h).symm
  rw [← hcard]
  exact hBeven

end RicciGeometry
