module

public import RicciGeometry.Covering.UniversalCoverMonodromyAux

/-!
# Universal cover: monodromy of the universal cover bundle

For a path `γ : a ⇝ b` the monodromy of the covering `core.proj` sends the point with coordinate `g` in
`localTriv c` over `a` to the point with coordinate `phi c d [γ] * g` in `localTriv d` over `b`
(`monodromy_ucLift_path`).  For loops at `x₀` the action on the fibre over `x₀` is, after the
identification `fibreIdent` of the fibre with `π₁(M, x₀)`, left multiplication by the class of the loop
(`monodromy_fibreIdent`); hence the action is free and transitive (`monodromy_fibreIdent_orbit`).

Proof: subdivide `γ` by a Lebesgue-number partition of `{γ⁻¹(B c)}`, and telescope along the partition.
-/

@[expose] public section

noncomputable section

open Set Function Topology Filter Bundle
open scoped unitInterval

namespace RicciGeometry

universe u

namespace UCData

variable {M : Type u} [TopologicalSpace M] (D : UCData M) [PathConnectedSpace M]
  [LocallyPathConnectedSpace M] (x₀ : M)

/-- "The monodromy of `γ|[0,s]` from the chart `c` at `γ 0` reaches the chart `d` at `γ s` with the
accumulated coordinate `phi`." -/
def Reach {a b : M} (γ : Path a b) (c : M) (h0 : γ 0 ∈ D.B c) (s : I) (d : M) : Prop :=
  ∀ (hd : γ s ∈ D.B d) (g : UCFibre M x₀),
    (D.core_isCoveringMap x₀).monodromy (Path.Homotopic.Quotient.mk (γ.subpath 0 s))
      ⟨D.ucLift x₀ c g (γ 0), D.proj_ucLift x₀ _ _ _⟩ =
    ⟨D.ucLift x₀ d (D.phi x₀ c d (Path.Homotopic.Quotient.mk (γ.subpath 0 s)) h0 hd * g) (γ s),
      D.proj_ucLift x₀ _ _ _⟩

variable {x₀ D}

theorem reach_zero {a b : M} (γ : Path a b) {c : M} (h0 : γ 0 ∈ D.B c) (d : M) :
    D.Reach x₀ γ c h0 0 d := by
  intro hd g
  rw [Path.subpath_self, Path.Homotopic.Quotient.mk_refl,
    (D.core_isCoveringMap x₀).monodromy_refl]
  refine Subtype.ext ?_
  show D.ucLift x₀ c g (γ 0) = _
  rw [D.ucLift_eq_of_mem x₀ g h0 hd]
  congr 2
  unfold phi
  rw [D.cocycle_of_mem x₀ ⟨h0, hd⟩]
  unfold loopClass
  simp only [Path.Homotopic.Quotient.refl_trans]
  rfl

theorem reach_change {a b : M} {γ : Path a b} {c : M} {h0 : γ 0 ∈ D.B c} {s : I} {d d' : M}
    (h : D.Reach x₀ γ c h0 s d) (hd : γ s ∈ D.B d) (hd' : γ s ∈ D.B d') :
    D.Reach x₀ γ c h0 s d' := by
  intro _ g
  rw [h hd g]
  refine Subtype.ext ?_
  show D.ucLift x₀ d _ (γ s) = _
  rw [D.ucLift_eq_of_mem x₀ _ hd hd', ← mul_assoc, D.cocycle_mul_phi x₀ _ h0 hd hd']

theorem reach_ext {a b : M} {γ : Path a b} {c : M} {h0 : γ 0 ∈ D.B c} {s s' : I} {d : M}
    (h : D.Reach x₀ γ c h0 s d) (hd : γ s ∈ D.B d) (hss : s ≤ s')
    (hmem : ∀ u ∈ Icc s s', γ u ∈ D.B d) : D.Reach x₀ γ c h0 s' d := by
  intro hd' g
  have hh : Path.Homotopic.Quotient.mk (γ.subpath 0 s') =
      (Path.Homotopic.Quotient.mk (γ.subpath 0 s)).trans
        (Path.Homotopic.Quotient.mk (γ.subpath s s')) := by
    rw [← Path.Homotopic.Quotient.mk_trans]
    exact (Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.subpathTransSubpath γ 0 s s'⟩).symm
  have hpiece : ∀ t, (γ.subpath s s') t ∈ D.B d := by
    intro t
    have : (γ.subpath s s') t ∈ range (γ.subpath s s') := ⟨t, rfl⟩
    rw [Path.range_subpath_of_le γ s s' hss] at this
    obtain ⟨u, hu, hut⟩ := this
    exact hut ▸ hmem u hu
  rw [hh, (D.core_isCoveringMap x₀).monodromy_trans_apply, h hd g,
    D.monodromy_ucLift x₀ _ (γ.subpath s s') hpiece]
  refine Subtype.ext ?_
  show D.ucLift x₀ d _ (γ s') = D.ucLift x₀ d _ (γ s')
  rw [D.phi_trans_mk x₀ _ h0 hd hd' _ hpiece]

theorem transport_aux {c d : M} {a₁ b₁ a₂ b₂ : M} (e0 : a₁ = a₂) (e1 : b₁ = b₂)
    (q : Path.Homotopic.Quotient a₂ b₂)
    (h : ∀ (ha : a₁ ∈ D.B c) (hb : b₁ ∈ D.B d) (g : UCFibre M x₀),
      (D.core_isCoveringMap x₀).monodromy (q.cast e0 e1) ⟨D.ucLift x₀ c g a₁, D.proj_ucLift x₀ _ _ _⟩ =
      ⟨D.ucLift x₀ d (D.phi x₀ c d (q.cast e0 e1) ha hb * g) b₁, D.proj_ucLift x₀ _ _ _⟩) :
    ∀ (ha : a₂ ∈ D.B c) (hb : b₂ ∈ D.B d) (g : UCFibre M x₀),
      (D.core_isCoveringMap x₀).monodromy q ⟨D.ucLift x₀ c g a₂, D.proj_ucLift x₀ _ _ _⟩ =
      ⟨D.ucLift x₀ d (D.phi x₀ c d q ha hb * g) b₂, D.proj_ucLift x₀ _ _ _⟩ := by
  subst e0 e1
  simpa using h

/-- Transport along a path: the monodromy of `[γ]` carries the point with coordinate `g` in
`localTriv c` over `a` to the point with coordinate `phi c d [γ] * g` in `localTriv d` over `b`. -/
theorem monodromy_ucLift_path {a b : M} (γ : Path a b) {c d : M} (ha : a ∈ D.B c)
    (hb : b ∈ D.B d) (g : UCFibre M x₀) :
    (D.core_isCoveringMap x₀).monodromy (Path.Homotopic.Quotient.mk γ) ⟨D.ucLift x₀ c g a, D.proj_ucLift x₀ _ _ _⟩ =
      ⟨D.ucLift x₀ d (D.phi x₀ c d (Path.Homotopic.Quotient.mk γ) ha hb * g) b, D.proj_ucLift x₀ _ _ _⟩ := by
  have h0 : γ 0 ∈ D.B c := by rw [γ.source]; exact ha
  obtain ⟨t, ht0, hmono, ⟨n, hn⟩, hcov⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i : M => γ ⁻¹' D.B i) (fun i => (D.isOpen i).preimage γ.continuous)
    (fun s _ => mem_iUnion.2 ⟨γ s, D.mem _⟩)
  choose cs hcs using hcov
  have mem_at : ∀ k, γ (t k) ∈ D.B (cs k) := fun k => hcs k ⟨le_rfl, hmono (Nat.le_succ k)⟩
  have key : ∀ k, D.Reach x₀ γ c h0 (t k) (cs k) := by
    intro k
    induction k with
    | zero => rw [ht0]; exact reach_zero γ h0 _
    | succ k ih =>
      exact reach_change (reach_ext ih (mem_at k) (hmono (Nat.le_succ k))
        (fun u hu => hcs k hu)) (hcs k ⟨hmono (Nat.le_succ k), le_rfl⟩) (mem_at (k + 1))
  have hbn : γ (t n) ∈ D.B d := by rw [hn n le_rfl]; simpa using hb
  have hfin := reach_change (key n) (mem_at n) hbn
  rw [hn n le_rfl] at hfin
  have h1 : γ 1 ∈ D.B d := by simpa using hb
  have hq : Path.Homotopic.Quotient.mk (γ.subpath 0 1) =
      (Path.Homotopic.Quotient.mk γ).cast γ.source γ.target := by
    rw [Path.subpath_zero_one]; rfl
  exact transport_aux γ.source γ.target (Path.Homotopic.Quotient.mk γ)
    (fun ha hb g => by rw [← hq]; exact hfin hb g) ha hb g

/-- The element of `π₁(M, x₀)` given by a class of loops (as an element of `UCFibre`). -/
abbrev loopElt (q : Path.Homotopic.Quotient x₀ x₀) : UCFibre M x₀ := FundamentalGroup.fromPath q

/-- The class `[p_{x₀}]` in `π₁(M, x₀)` of the chosen base loop `p_{x₀} : x₀ ⇝ x₀`. -/
def baseLoopClass : UCFibre M x₀ :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (basePath x₀ x₀))

/-- `phi` of a loop at `x₀` between the charts at `x₀` is the conjugate `[p]⁻¹ [q] [p]`. -/
theorem phi_loop (q : Path.Homotopic.Quotient x₀ x₀) :
    D.phi x₀ x₀ x₀ q (D.mem x₀) (D.mem x₀) =
      (baseLoopClass (x₀ := x₀))⁻¹ * (loopElt q : UCFibre M x₀) * baseLoopClass := by
  have hS : Path.Homotopic.Quotient.mk (D.seg x₀ x₀ (D.mem x₀)) = Path.Homotopic.Quotient.refl x₀ := by
    rw [← Path.Homotopic.Quotient.mk_refl]
    exact Path.Homotopic.Quotient.eq.2 (D.homotopic x₀ _ _ (D.seg_mem x₀ x₀ _) fun t => D.mem x₀)
  unfold phi
  rw [hS]
  have hr : (Path.Homotopic.Quotient.refl x₀).symm = Path.Homotopic.Quotient.refl x₀ := by
    rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm]
  simp only [hr, Path.Homotopic.Quotient.refl_trans]
  rfl

variable (D x₀)

/-- The identification of the fibre over `x₀` with `π₁(M, x₀)`: `g ↦` the point of coordinate
`[p_{x₀}]⁻¹ g` in the trivialization at `x₀`.  (The conjugation by the base loop `p_{x₀}` is needed
because `basePath x₀ x₀` is an arbitrary loop.) -/
def fibreIdent (g : UCFibre M x₀) : (D.core x₀).proj ⁻¹' {x₀} :=
  ⟨D.ucLift x₀ x₀ ((baseLoopClass (x₀ := x₀))⁻¹ * g) x₀, D.proj_ucLift x₀ _ _ _⟩

variable {x₀ D}

/-- Monodromy along a loop at `x₀` acts on the fibre over `x₀` (identified with `π₁(M, x₀)` by
`fibreIdent`) as left multiplication by the class of the loop. -/
theorem monodromy_fibreIdent (q : Path.Homotopic.Quotient x₀ x₀) (g : UCFibre M x₀) :
    (D.core_isCoveringMap x₀).monodromy q (D.fibreIdent x₀ g) =
      D.fibreIdent x₀ ((loopElt q : UCFibre M x₀) * g) := by
  induction q using Path.Homotopic.Quotient.ind with | mk α =>
  unfold fibreIdent
  rw [D.monodromy_ucLift_path α (D.mem x₀) (D.mem x₀), phi_loop]
  refine Subtype.ext ?_
  show D.ucLift x₀ x₀ _ x₀ = D.ucLift x₀ x₀ _ x₀
  congr 1
  simp only [mul_assoc, mul_inv_cancel_left]

/-- The same statement for an element `A` of `π₁(M, x₀)`, acting through Mathlib's monodromy
action (`A.toPath` is its class of loops). -/
theorem monodromy_toPath_fibreIdent (A g : UCFibre M x₀) :
    (D.core_isCoveringMap x₀).monodromy (FundamentalGroup.toPath A) (D.fibreIdent x₀ g) =
      D.fibreIdent x₀ (A * g) :=
  monodromy_fibreIdent (D := D) (FundamentalGroup.toPath A) g

theorem fibreIdent_injective : Function.Injective (D.fibreIdent x₀) := by
  intro g g' h
  have h' := congrArg Subtype.val h
  have e := congrArg ((D.core x₀).localTriv x₀) h'
  simp only [fibreIdent, D.localTriv_ucLift x₀ _ (D.mem x₀)] at e
  exact mul_left_cancel (Prod.ext_iff.1 e).2

theorem fibreIdent_surjective : Function.Surjective (D.fibreIdent x₀) := by
  rintro ⟨z, hz⟩
  have hz' : z.proj = x₀ := hz
  have hsrc : z ∈ ((D.core x₀).localTriv x₀).source := by
    rw [FiberBundleCore.mem_localTriv_source, hz']; exact D.mem x₀
  set g : UCFibre M x₀ := (((D.core x₀).localTriv x₀) z).2 with hg
  have hz2 : ((D.core x₀).localTriv x₀) z = (x₀, g) := by
    refine Prod.ext ?_ rfl
    rw [Trivialization.coe_fst _ hsrc]; exact hz'
  have hzz : z = D.ucLift x₀ x₀ g x₀ := by
    refine ((D.core x₀).localTriv x₀).toPartialEquiv.injOn hsrc ?_ ?_
    · rw [FiberBundleCore.mem_localTriv_source]; exact D.mem x₀
    · show ((D.core x₀).localTriv x₀) z = ((D.core x₀).localTriv x₀) _
      rw [hz2, D.localTriv_ucLift x₀ _ (D.mem x₀)]
  refine ⟨baseLoopClass * g, Subtype.ext ?_⟩
  show D.ucLift x₀ x₀ ((baseLoopClass (x₀ := x₀))⁻¹ * (baseLoopClass * g)) x₀ = z
  rw [inv_mul_cancel_left, hzz]

theorem fibreIdent_bijective : Function.Bijective (D.fibreIdent x₀) :=
  ⟨fibreIdent_injective, fibreIdent_surjective⟩

/-- The orbit map of the monodromy action at the point `fibreIdent 1` is a bijection from `π₁(M, x₀)`
onto the fibre over `x₀`: the action is free and transitive. -/
theorem monodromy_fibreIdent_orbit :
    Function.Bijective fun A : UCFibre M x₀ =>
      (D.core_isCoveringMap x₀).monodromy (FundamentalGroup.toPath A) (D.fibreIdent x₀ 1) := by
  have : (fun A : UCFibre M x₀ =>
      (D.core_isCoveringMap x₀).monodromy (FundamentalGroup.toPath A) (D.fibreIdent x₀ 1)) =
      D.fibreIdent x₀ := by
    funext A; rw [monodromy_toPath_fibreIdent, mul_one]
  rw [this]; exact fibreIdent_bijective

end UCData

end RicciGeometry
