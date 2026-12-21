module

public import RicciGeometry.Topology.ParityArcs

/-!
# Boundary parity of compact one-dimensional manifolds: the count

See `RicciGeometry.Topology.ParityArcs` for the statement and the proof outline.
-/

@[expose] public section

namespace RicciGeometry

open Set Filter Topology

variable {X : Type*} [TopologicalSpace X]

/-- **Boundary parity.** A compact Hausdorff space covered by arc charts (open arcs away from `B`,
half-open arcs ending at the points of `B`) has a finite boundary `B` of even cardinality. -/
theorem finite_and_even_of_arcCharts [T2Space X] [CompactSpace X] (B : Set X)
    (h : ∀ x : X, ∃ γ : ℝ → X, IsArcChart γ (arcDomain B x) ∧ γ 0 = x ∧
      ∀ θ ∈ arcDomain B x, θ ≠ 0 → γ θ ∉ B) :
    B.Finite ∧ Even B.ncard := by
  classical
  choose γ hγ hγ0 hγB using h
  set I : X → Set ℝ := fun x => arcDomain B x with hIdef
  set lo : X → ℝ := fun x => if x ∈ B then 0 else -1/2 with hlodef
  have hCI : ∀ x, Icc (lo x) (1/2) ⊆ I x := by
    intro x θ hθ
    by_cases hx : x ∈ B
    · simp only [lo, hx, ↓reduceIte] at hθ
      simp only [I, arcDomain_of_mem hx]
      exact ⟨hθ.1, by linarith [hθ.2]⟩
    · simp only [lo, hx, ↓reduceIte] at hθ
      simp only [I, arcDomain_of_notMem hx]
      exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  -- the open pieces and a finite subcover
  set V : X → Set X := fun x => γ x '' (Ioo (-1/2) (1/2) ∩ I x) with hVdef
  have hVo : ∀ x, IsOpen (V x) := fun x => (hγ x).2.2 _ isOpen_Ioo
  have hxV : ∀ x, x ∈ V x := fun x =>
    ⟨0, ⟨by norm_num, zero_mem_arcDomain B x⟩, hγ0 x⟩
  have hVC : ∀ x, ∀ θ ∈ Ioo (-1/2 : ℝ) (1/2) ∩ I x, θ ∈ Icc (lo x) (1/2) := by
    intro x θ hθ
    by_cases hx : x ∈ B
    · have h2 := hθ.2
      simp only [I, arcDomain_of_mem hx] at h2
      simp only [lo, hx, ↓reduceIte]
      exact ⟨h2.1, hθ.1.2.le⟩
    · simp only [lo, hx, ↓reduceIte]
      exact ⟨hθ.1.1.le, hθ.1.2.le⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hVo
    (fun x _ => mem_iUnion.2 ⟨x, hxV x⟩)
  have hcov : ∀ x, ∃ i ∈ t, ∃ θ ∈ Ioo (-1/2 : ℝ) (1/2) ∩ I i, γ i θ = x := by
    intro x
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    obtain ⟨θ, hθ, rfl⟩ := hx
    exact ⟨i, hi, θ, hθ, rfl⟩
  -- the boundary is finite
  have hBsub : B ⊆ (t : Set X) := by
    intro b hb
    obtain ⟨i, hi, θ, hθ, rfl⟩ := hcov b
    by_cases h0 : θ = 0
    · rw [h0, hγ0]; exact hi
    · exact absurd hb (hγB i θ hθ.2 h0)
  have hBfin : B.Finite := t.finite_toSet.subset hBsub
  -- vertex set
  set P : Set X := B ∪ ⋃ i ∈ t, ({γ i (1/2), γ i (-1/2)} : Set X) with hPdef
  have hPfin : P.Finite := hBfin.union (t.finite_toSet.biUnion fun i _ => toFinite _)
  have hBP : B ⊆ P := subset_union_left
  have hhalf : ∀ i ∈ t, γ i (1/2) ∈ P := fun i hi =>
    Or.inr (mem_iUnion₂.2 ⟨i, hi, Or.inl rfl⟩)
  have hlo : ∀ i ∈ t, γ i (lo i) ∈ P := by
    intro i hi
    by_cases hx : i ∈ B
    · simp only [lo, hx, ↓reduceIte]; rw [hγ0]; exact hBP hx
    · simp only [lo, hx, ↓reduceIte]
      exact Or.inr (mem_iUnion₂.2 ⟨i, hi, Or.inr rfl⟩)
  -- parameter vertex sets
  set T : X → Set ℝ := fun i => Icc (lo i) (1/2) ∩ γ i ⁻¹' P with hTdef
  have hTfin : ∀ i, (T i).Finite := fun i =>
    Finite.of_finite_image (hPfin.subset (image_subset_iff.2 fun θ hθ => hθ.2))
      ((hγ i).2.1.mono (inter_subset_left.trans (hCI i)))
  have hloT : ∀ i ∈ t, lo i ∈ T i := fun i hi =>
    ⟨⟨le_rfl, by simp only [lo]; split_ifs <;> norm_num⟩, hlo i hi⟩
  have hhiT : ∀ i ∈ t, (1/2 : ℝ) ∈ T i := fun i hi =>
    ⟨⟨by simp only [lo]; split_ifs <;> norm_num, le_rfl⟩, hhalf i hi⟩
  -- edges
  set E : Set (Set X) := {J | ∃ i ∈ t, ∃ τ τ' : ℝ, τ ∈ T i ∧ τ' ∈ T i ∧ τ < τ' ∧
    (∀ θ ∈ T i, θ ∉ Ioo τ τ') ∧ J = γ i '' Ioo τ τ'} with hEdef
  have hEfin : E.Finite := by
    refine (t.finite_toSet.biUnion fun i _ =>
      ((hTfin i).prod (hTfin i)).image (fun q : ℝ × ℝ => γ i '' Ioo q.1 q.2)).subset ?_
    rintro J ⟨i, hi, τ, τ', hτ, hτ', -, -, rfl⟩
    exact mem_iUnion₂.2 ⟨i, hi, (τ, τ'), ⟨hτ, hτ'⟩, rfl⟩
  have hIccI : ∀ i τ τ', τ ∈ T i → τ' ∈ T i → Icc τ τ' ⊆ I i := fun i τ τ' hτ hτ' =>
    (Icc_subset_Icc hτ.1.1 hτ'.1.2).trans (hCI i)
  have hEprop : ∀ J ∈ E, IsOpen J ∧ IsPreconnected J ∧ (∀ q ∈ J, q ∉ P) ∧
      closure J \ J ⊆ P ∧ (closure J \ J).ncard = 2 := by
    rintro J ⟨i, hi, τ, τ', hτ, hτ', hlt, hgap, rfl⟩
    have hsub := hIccI i τ τ' hτ hτ'
    have hIoo : Ioo τ τ' ∩ I i = Ioo τ τ' := inter_eq_left.2 (Ioo_subset_Icc_self.trans hsub)
    have hends : closure (γ i '' Ioo τ τ') \ γ i '' Ioo τ τ' = {γ i τ, γ i τ'} := by
      rw [(hγ i).closure_image_Ioo hlt hsub, (hγ i).image_Icc_diff hlt hsub]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := (hγ i).2.2 _ (isOpen_Ioo (a := τ) (b := τ'))
      rwa [hIoo] at this
    · exact isPreconnected_Ioo.image _ ((hγ i).1.mono (Ioo_subset_Icc_self.trans hsub))
    · rintro _ ⟨θ, hθ, rfl⟩ hP
      exact hgap θ ⟨⟨hτ.1.1.trans hθ.1.le, hθ.2.le.trans hτ'.1.2⟩, hP⟩ hθ
    · rw [hends]
      rintro q (rfl | rfl)
      · exact hτ.2
      · exact hτ'.2
    · rw [hends]
      refine ncard_pair fun he => lt_irrefl τ ?_
      have := (hγ i).2.1 (hsub (left_mem_Icc.2 hlt.le)) (hsub (right_mem_Icc.2 hlt.le)) he
      exact this ▸ hlt
  have hsubJ : ∀ J ∈ E, ∀ S : Set X, IsPreconnected S → (∀ q ∈ S, q ∉ P) →
      (S ∩ J).Nonempty → S ⊆ J := by
    intro J hJ S hS hSP hne
    obtain ⟨hJo, -, -, hJcl, -⟩ := hEprop J hJ
    refine hS.subset_left_of_subset_union hJo isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) ?_ hne
    intro q hq
    by_cases hqJ : q ∈ J
    · exact Or.inl hqJ
    · refine Or.inr fun hcl => hSP q hq (hJcl ⟨hcl, hqJ⟩)
  have hEeq : ∀ J₁ ∈ E, ∀ J₂ ∈ E, (J₁ ∩ J₂).Nonempty → J₁ = J₂ := by
    intro J₁ h₁ J₂ h₂ hne
    obtain ⟨-, hc₁, hP₁, -, -⟩ := hEprop J₁ h₁
    obtain ⟨-, hc₂, hP₂, -, -⟩ := hEprop J₂ h₂
    exact Subset.antisymm (hsubJ J₂ h₂ J₁ hc₁ hP₁ hne)
      (hsubJ J₁ h₁ J₂ hc₂ hP₂ (by rwa [inter_comm]))
  -- every point outside `P` lies on an edge
  have hcoverE : ∀ x, x ∉ P → ∃ J ∈ E, x ∈ J := by
    intro x hxP
    obtain ⟨i, hi, θ, hθ, rfl⟩ := hcov x
    have hθC := hVC i θ hθ
    have hθT : θ ∉ T i := fun h => hxP h.2
    set Tf := (hTfin i).toFinset
    have hLne : (Tf.filter (· < θ)).Nonempty := by
      refine ⟨lo i, Finset.mem_filter.2 ⟨(hTfin i).mem_toFinset.2 (hloT i hi), ?_⟩⟩
      refine lt_of_le_of_ne hθC.1 fun he => hθT (he ▸ hloT i hi)
    have hUne : (Tf.filter (θ < ·)).Nonempty := by
      refine ⟨1/2, Finset.mem_filter.2 ⟨(hTfin i).mem_toFinset.2 (hhiT i hi), ?_⟩⟩
      exact lt_of_le_of_ne hθC.2 fun he => hθT (he ▸ hhiT i hi)
    set τ := (Tf.filter (· < θ)).max' hLne
    set τ' := (Tf.filter (θ < ·)).min' hUne
    have hτmem := Finset.mem_filter.1 ((Tf.filter (· < θ)).max'_mem hLne)
    have hτ'mem := Finset.mem_filter.1 ((Tf.filter (θ < ·)).min'_mem hUne)
    refine ⟨γ i '' Ioo τ τ', ⟨i, hi, τ, τ', (hTfin i).mem_toFinset.1 hτmem.1,
      (hTfin i).mem_toFinset.1 hτ'mem.1, hτmem.2.trans hτ'mem.2, ?_, rfl⟩,
      θ, ⟨hτmem.2, hτ'mem.2⟩, rfl⟩
    intro a ha hamem
    rcases lt_trichotomy a θ with hlt | heq | hgt
    · have := (Tf.filter (· < θ)).le_max' a
        (Finset.mem_filter.2 ⟨(hTfin i).mem_toFinset.2 ha, hlt⟩)
      exact absurd hamem.1 (not_lt.2 this)
    · exact hθT (heq ▸ ha)
    · have := (Tf.filter (θ < ·)).min'_le a
        (Finset.mem_filter.2 ⟨(hTfin i).mem_toFinset.2 ha, hgt⟩)
      exact absurd hamem.2 (not_lt.2 this)
  have hside : ∀ S : Set X, IsPreconnected S → S.Nonempty → (∀ q ∈ S, q ∉ P) →
      ∃ J ∈ E, S ⊆ J := by
    intro S hS hne hSP
    obtain ⟨q, hq⟩ := hne
    obtain ⟨J, hJ, hqJ⟩ := hcoverE q (hSP q hq)
    exact ⟨J, hJ, hsubJ J hJ S hS hSP ⟨q, hq, hqJ⟩⟩
  -- an interior parameter of a chart from the subcover
  have hInhds : ∀ i, ∀ θ ∈ Icc (lo i) (1/2), γ i θ ∉ B → I i ∈ 𝓝 θ := by
    intro i θ hθ hB
    by_cases hx : i ∈ B
    · simp only [lo, hx, ↓reduceIte] at hθ
      have h0 : θ ≠ 0 := by rintro rfl; exact hB (by rw [hγ0]; exact hx)
      simp only [I, arcDomain_of_mem hx]
      exact mem_of_superset (Ioo_mem_nhds (lt_of_le_of_ne hθ.1 (Ne.symm h0))
        (by linarith [hθ.2])) Ioo_subset_Ico_self
    · simp only [lo, hx, ↓reduceIte] at hθ
      simp only [I, arcDomain_of_notMem hx]
      exact Ioo_mem_nhds (by linarith [hθ.1]) (by linarith [hθ.2])
  -- degree of a vertex
  have hdeg : ∀ p ∈ P, {J | J ∈ E ∧ p ∈ closure J \ J}.ncard = if p ∈ B then 1 else 2 := by
    intro p hpP
    obtain ⟨δ, hδ0, hδ1, hδP⟩ : ∃ δ > 0, δ ≤ 1/2 ∧
        ∀ θ ∈ I p, |θ| < δ → θ ≠ 0 → γ p θ ∉ P := by
      have hO : IsOpen (P \ {p})ᶜ := ((hPfin.subset sdiff_subset).isClosed).isOpen_compl
      have hpO : p ∈ (P \ {p})ᶜ := fun h => h.2 rfl
      have hcw : ContinuousWithinAt (γ p) (I p) 0 := (hγ p).1 0 (zero_mem_arcDomain B p)
      have hpre := hcw.preimage_mem_nhdsWithin (hO.mem_nhds (by rw [hγ0]; exact hpO))
      obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 hpre
      refine ⟨min ε (1/2), lt_min hε (by norm_num), min_le_right _ _, ?_⟩
      intro θ hθI hθδ hθ0 hθP
      have hball : θ ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        exact lt_of_lt_of_le hθδ (min_le_left _ _)
      have h1 := hεs ⟨hball, hθI⟩
      have hne : γ p θ ≠ p := by
        intro he
        exact hθ0 ((hγ p).2.1 hθI (zero_mem_arcDomain B p) (he.trans (hγ0 p).symm))
      exact h1 ⟨hθP, hne⟩
    have hIoo_pos : Ioo 0 δ ⊆ I p := by
      intro θ hθ
      by_cases hx : p ∈ B
      · simp only [I, arcDomain_of_mem hx]; exact ⟨hθ.1.le, by linarith [hθ.2]⟩
      · simp only [I, arcDomain_of_notMem hx]; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hIcc_pos : Icc 0 δ ⊆ I p := by
      intro θ hθ
      by_cases hx : p ∈ B
      · simp only [I, arcDomain_of_mem hx]; exact ⟨hθ.1, by linarith [hθ.2]⟩
      · simp only [I, arcDomain_of_notMem hx]; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    -- the positive side
    set Sp := γ p '' Ioo 0 δ
    have hSpP : ∀ q ∈ Sp, q ∉ P := by
      rintro _ ⟨θ, hθ, rfl⟩
      exact hδP θ (hIoo_pos hθ) (by rw [abs_of_pos hθ.1]; exact hθ.2) hθ.1.ne'
    obtain ⟨Jp, hJp, hSpJ⟩ := hside Sp
      (isPreconnected_Ioo.image _ ((hγ p).1.mono hIoo_pos))
      ⟨_, ⟨δ / 2, ⟨by linarith, by linarith⟩, rfl⟩⟩ hSpP
    have hpcl_pos : p ∈ closure Sp := by
      have h1 : γ p 0 ∈ γ p '' closure (Ioo 0 δ) := ⟨0, by
        rw [closure_Ioo hδ0.ne]; exact left_mem_Icc.2 hδ0.le, rfl⟩
      have h2 := ContinuousOn.image_closure (f := γ p) (s := Ioo 0 δ)
        (by rw [closure_Ioo hδ0.ne]; exact (hγ p).1.mono hIcc_pos) h1
      rwa [hγ0] at h2
    have hJpD : Jp ∈ E ∧ p ∈ closure Jp \ Jp :=
      ⟨hJp, closure_mono hSpJ hpcl_pos, fun h => (hEprop Jp hJp).2.2.1 p h hpP⟩
    -- the neighbourhood of `p`
    set N := γ p '' (Ioo (-δ) δ ∩ I p)
    have hNo : IsOpen N := (hγ p).2.2 _ isOpen_Ioo
    have hpN : p ∈ N := ⟨0, ⟨⟨by linarith, hδ0⟩, zero_mem_arcDomain B p⟩, hγ0 p⟩
    -- an edge ending at `p` meets one of the sides
    have hmeet : ∀ J ∈ E, p ∈ closure J \ J → ∃ θ ∈ Ioo (-δ) δ ∩ I p, θ ≠ 0 ∧ γ p θ ∈ J := by
      intro J hJ hpJ
      obtain ⟨q, hqN, hqJ⟩ := mem_closure_iff.1 hpJ.1 N hNo hpN
      obtain ⟨θ, hθ, rfl⟩ := hqN
      refine ⟨θ, hθ, ?_, hqJ⟩
      rintro rfl
      rw [hγ0] at hqJ
      exact hpJ.2 hqJ
    by_cases hpB : p ∈ B
    · simp only [hpB, ↓reduceIte]
      have : {J | J ∈ E ∧ p ∈ closure J \ J} = {Jp} := by
        ext J
        simp only [mem_ofPred_eq, mem_singleton_iff]
        constructor
        · rintro ⟨hJ, hpJ⟩
          obtain ⟨θ, hθ, hθ0, hθJ⟩ := hmeet J hJ hpJ
          have hθ2 := hθ.2
          simp only [I, arcDomain_of_mem hpB] at hθ2
          have hpos : 0 < θ := lt_of_le_of_ne hθ2.1 (Ne.symm hθ0)
          exact hEeq J hJ Jp hJp ⟨γ p θ, hθJ, hSpJ ⟨θ, ⟨hpos, hθ.1.2⟩, rfl⟩⟩
        · rintro rfl; exact hJpD
      rw [this, ncard_singleton]
    · simp only [hpB, ↓reduceIte]
      have hIoo_neg : Ioo (-δ) 0 ⊆ I p := by
        intro θ hθ
        simp only [I, arcDomain_of_notMem hpB]; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      set Sm := γ p '' Ioo (-δ) 0
      have hSmP : ∀ q ∈ Sm, q ∉ P := by
        rintro _ ⟨θ, hθ, rfl⟩
        exact hδP θ (hIoo_neg hθ) (by rw [abs_of_neg hθ.2]; linarith [hθ.1]) hθ.2.ne
      obtain ⟨Jm, hJm, hSmJ⟩ := hside Sm
        (isPreconnected_Ioo.image _ ((hγ p).1.mono hIoo_neg))
        ⟨_, ⟨-(δ / 2), ⟨by linarith, by linarith⟩, rfl⟩⟩ hSmP
      have hIcc_neg : Icc (-δ) 0 ⊆ I p := by
        intro θ hθ
        simp only [I, arcDomain_of_notMem hpB]; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have hpcl_neg : p ∈ closure Sm := by
        have hδ' : -δ < 0 := by linarith
        have h1 : γ p 0 ∈ γ p '' closure (Ioo (-δ) 0) := ⟨0, by
          rw [closure_Ioo hδ'.ne]; exact right_mem_Icc.2 hδ'.le, rfl⟩
        have h2 := ContinuousOn.image_closure (f := γ p) (s := Ioo (-δ) 0)
          (by rw [closure_Ioo hδ'.ne]; exact (hγ p).1.mono hIcc_neg) h1
        rwa [hγ0] at h2
      have hJmD : Jm ∈ E ∧ p ∈ closure Jm \ Jm :=
        ⟨hJm, closure_mono hSmJ hpcl_neg, fun h => (hEprop Jm hJm).2.2.1 p h hpP⟩
      -- the two sides lie on different edges
      have hne : Jp ≠ Jm := by
        intro heq
        rw [← heq] at hSmJ
        have hNcl : N ⊆ closure Jp := by
          rintro _ ⟨θ, hθ, rfl⟩
          rcases lt_trichotomy θ 0 with hlt | h0 | hgt
          · exact subset_closure (hSmJ ⟨θ, ⟨hθ.1.1, hlt⟩, rfl⟩)
          · rw [h0, hγ0]; exact hJpD.2.1
          · exact subset_closure (hSpJ ⟨θ, ⟨hgt, hθ.1.2⟩, rfl⟩)
        have hnhds : closure Jp ∈ 𝓝 p := mem_of_superset (hNo.mem_nhds hpN) hNcl
        obtain ⟨i, hi, τ, τ', hτ, hτ', hlt, -, hJeq⟩ := hJp
        have hsub := hIccI i τ τ' hτ hτ'
        have hends := hJpD.2
        rw [hJeq, (hγ i).closure_image_Ioo hlt hsub, (hγ i).image_Icc_diff hlt hsub] at hends
        rw [hJeq, (hγ i).closure_image_Ioo hlt hsub] at hnhds
        rcases hends with hpe | hpe
        · refine (hγ i).image_notMem_nhds hsub (hInhds i τ hτ.1 (hpe ▸ hpB)) ?_
            (hpe ▸ hnhds)
          refine ((Filter.Eventually.frequently (self_mem_nhdsWithin :
            Iio τ ∈ 𝓝[<] τ)).filter_mono nhdsWithin_le_nhds).mono fun θ hθ hmem => ?_
          exact (not_lt.2 hmem.1) hθ
        · refine (hγ i).image_notMem_nhds hsub (hInhds i τ' hτ'.1 (hpe ▸ hpB)) ?_
            (hpe ▸ hnhds)
          refine ((Filter.Eventually.frequently (self_mem_nhdsWithin :
            Ioi τ' ∈ 𝓝[>] τ')).filter_mono nhdsWithin_le_nhds).mono fun θ hθ hmem => ?_
          exact (not_lt.2 hmem.2) hθ
      have : {J | J ∈ E ∧ p ∈ closure J \ J} = {Jp, Jm} := by
        ext J
        simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ⟨hJ, hpJ⟩
          obtain ⟨θ, hθ, hθ0, hθJ⟩ := hmeet J hJ hpJ
          rcases lt_or_gt_of_ne hθ0 with hlt | hgt
          · exact Or.inr (hEeq J hJ Jm hJm ⟨γ p θ, hθJ, hSmJ ⟨θ, ⟨hθ.1.1, hlt⟩, rfl⟩⟩)
          · exact Or.inl (hEeq J hJ Jp hJp ⟨γ p θ, hθJ, hSpJ ⟨θ, ⟨hgt, hθ.1.2⟩, rfl⟩⟩)
        · rintro (rfl | rfl)
          · exact hJpD
          · exact hJmD
      rw [this, ncard_pair hne]
  -- double counting of incidences
  obtain ⟨PF, hPF⟩ := hPfin.exists_finset_coe
  obtain ⟨EF, hEF⟩ := hEfin.exists_finset_coe
  have key : ∑ J ∈ EF, ∑ p ∈ PF, (if p ∈ closure J \ J then 1 else 0) =
      ∑ p ∈ PF, ∑ J ∈ EF, (if p ∈ closure J \ J then 1 else 0) := Finset.sum_comm
  have hL : ∀ J ∈ EF, ∑ p ∈ PF, (if p ∈ closure J \ J then 1 else 0) = 2 := by
    intro J hJ
    have hJE : J ∈ E := by rw [← hEF]; exact hJ
    rw [← Finset.card_filter, ← Set.ncard_coe_finset]
    have : ((PF.filter (fun p => p ∈ closure J \ J) : Finset X) : Set X) = closure J \ J := by
      ext q
      simp only [Finset.coe_filter, mem_ofPred_eq]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        rw [← Finset.mem_coe, hPF]
        exact (hEprop J hJE).2.2.2.1 h
    rw [this]
    exact (hEprop J hJE).2.2.2.2
  have hR : ∀ p ∈ PF, ∑ J ∈ EF, (if p ∈ closure J \ J then 1 else 0) =
      if p ∈ B then 1 else 2 := by
    intro p hp
    rw [← Finset.card_filter, ← Set.ncard_coe_finset]
    have : ((EF.filter (fun J => p ∈ closure J \ J)) : Set (Set X)) =
        {J | J ∈ E ∧ p ∈ closure J \ J} := by
      ext J
      simp only [Finset.coe_filter, mem_ofPred_eq, ← hEF, Finset.mem_coe]
    rw [this]
    exact hdeg p (by rw [← hPF]; exact hp)
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_const, smul_eq_mul,
    Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
    mul_one] at key
  have hBcard : B.ncard = (PF.filter (· ∈ B)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext q
    simp only [Finset.coe_filter, mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨?_, h⟩
      rw [← Finset.mem_coe, hPF]
      exact hBP h
    · exact fun h => h.2
  refine ⟨hBfin, ?_⟩
  rw [hBcard]
  exact ⟨EF.card - (PF.filter (fun p => ¬ p ∈ B)).card, by omega⟩

end RicciGeometry
