module

public import RicciGeometry.Soul.NormalExpInverse
public import RicciGeometry.Soul.TangentBundleOps
public import RicciGeometry.Manifold.HopfRinowNotes

/-!
# Uniform local inverses of the normal exponential map

* `IsLocalNormalInverse k S Q Vl O` -- `Vl` is a smooth local inverse of `exp|νS` on the open set `Q`,
  valid on `νS ∩ O`;
* `exists_localNormalInverse_at` -- the local inverse of `exp|νS` for an embedded submanifold, at each
  point of `S`;
* `exists_uniform_localInverse` -- compactness: there is a uniform `ε > 0` such that every `v ∈ νS`
  with `‖v‖ < ε` lies in the domain `O` of one local inverse, and every `v' ∈ νS` of norm `< ε` with
  `exp v' = exp v` lies in the same `O`. In particular `exp` is injective on `νS ∩ {‖v‖ < ε}`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open Bundle Manifold Set Filter Function Metric Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- `Vl` is a smooth local inverse of `exp|νS` on the open set `Q`, valid on `νS ∩ O`. -/
def IsLocalNormalInverse (k : ℕ) (S : Set M) (Q : Set M)
    (Vl : M → TangentBundle 𝓘(ℝ, 𝔼 n) M) (O : Set (TangentBundle 𝓘(ℝ, 𝔼 n) M)) : Prop :=
  IsOpen Q ∧ ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n).tangent ∞ Vl Q ∧
    (∀ q ∈ Q, Vl q ∈ normalBundleSet (n := n) k S ∧
      expMap (E := 𝔼 n) (Vl q).proj (Vl q).2 = q) ∧
    ∀ v ∈ normalBundleSet (n := n) k S, v ∈ O →
      expMap (E := 𝔼 n) v.proj v.2 ∈ Q ∧ Vl (expMap (E := 𝔼 n) v.proj v.2) = v

variable {k : ℕ} {S : Set M}

/-- N-3 at each point of an embedded submanifold. -/
theorem exists_localNormalInverse_at (hSe : IsEmbeddedSubmanifold (n := n) k S) {x : M}
    (hx : x ∈ S) :
    ∃ (Q : Set M) (Vl : M → TangentBundle 𝓘(ℝ, 𝔼 n) M)
      (O : Set (TangentBundle 𝓘(ℝ, 𝔼 n) M)),
      O ∈ 𝓝 (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∧
        IsLocalNormalInverse (n := n) k S Q Vl O := by
  obtain ⟨U, W, φ, hl, hxU⟩ := hSe x hx
  have hmem : x ∈ φ '' W := hl.2.2.2.2.1 ▸ ⟨hx, hxU⟩
  obtain ⟨w₀, hw₀, hφ⟩ := hmem
  obtain ⟨Q, Vl, O, hQo, -, hO, hsm, -, hmem', hO'⟩ := exists_normalExp_localInverse hl hw₀ hφ
  exact ⟨Q, Vl, O, hO, hQo, hsm, hmem', fun v hv hvO ↦ (hO' v hv hvO).2⟩

/-- A neighbourhood `O` of `0_x` contains all `v` with `π v` near `x` and `‖v‖` small. -/
theorem exists_open_radius {x : M} {O : Set (TangentBundle 𝓘(ℝ, 𝔼 n) M)}
    (hO : O ∈ 𝓝 (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) :
    ∃ A : Set M, IsOpen A ∧ x ∈ A ∧ ∃ r : ℝ, 0 < r ∧ ∀ v : TangentBundle 𝓘(ℝ, 𝔼 n) M,
      v.proj ∈ A → @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 < r → v ∈ O := by
  set l : Filter (TangentBundle 𝓘(ℝ, 𝔼 n) M) :=
    Filter.comap (fun v : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ v.proj) (𝓝 x) ⊓
      Filter.comap (fun v : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦
        @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2) (𝓝 0) with hl
  have ht : Tendsto (fun v : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ v) l
      (𝓝 (⟨x, (0 : TangentSpace 𝓘(ℝ, 𝔼 n) x)⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) :=
    tendsto_tangent_zero_iff.2 ⟨tendsto_comap.mono_left inf_le_left,
      tendsto_comap.mono_left inf_le_right⟩
  have hOl : O ∈ l := ht hO
  obtain ⟨t₁, ht₁, t₂, ht₂, hsub⟩ := Filter.mem_inf_iff.1 hOl
  obtain ⟨A', hA', hA't⟩ := Filter.mem_comap.1 ht₁
  obtain ⟨B, hB, hBt⟩ := Filter.mem_comap.1 ht₂
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 hB
  refine ⟨interior A', isOpen_interior, mem_interior_iff_mem_nhds.2 hA', r, hr, ?_⟩
  intro v hv hvr
  have h1 : v ∈ t₁ := hA't (show v.proj ∈ A' from interior_subset hv)
  have h2 : v ∈ t₂ := hBt (hrB (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hvr))
  rw [hsub]; exact ⟨h1, h2⟩

/-- A positive lower bound for finitely many positive reals. -/
theorem tube_exists_pos_le_finset {α : Type*} (t : Finset α) (r : α → ℝ) (h : ∀ x ∈ t, 0 < r x) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x ∈ t, r₀ ≤ r x := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s has ih =>
    obtain ⟨r₁, h1, h2⟩ := ih (fun x hx ↦ h x (Finset.mem_insert_of_mem hx))
    refine ⟨min r₁ (r a), lt_min h1 (h a (Finset.mem_insert_self a s)), fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h2 x hx)

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

/-- **Uniform local inverses.** If every point of the compact `S` has a local inverse of `exp|νS`, then
there is `ε > 0` such that each `v ∈ νS` with `‖v‖ < ε` lies in the domain `O` of a local inverse,
and so does every `v' ∈ νS` with `‖v'‖ < ε` and `exp v' = exp v`. -/
theorem exists_uniform_localInverse (hS : IsCompact S)
    (hloc : ∀ x ∈ S, ∃ (Q : Set M) (Vl : M → TangentBundle 𝓘(ℝ, 𝔼 n) M)
      (O : Set (TangentBundle 𝓘(ℝ, 𝔼 n) M)),
      O ∈ 𝓝 (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∧
        IsLocalNormalInverse (n := n) k S Q Vl O) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v ∈ normalBundleSet (n := n) k S,
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 < ε →
      ∃ (Q : Set M) (Vl : M → TangentBundle 𝓘(ℝ, 𝔼 n) M)
        (O : Set (TangentBundle 𝓘(ℝ, 𝔼 n) M)),
        IsLocalNormalInverse (n := n) k S Q Vl O ∧ v ∈ O ∧
          ∀ v' ∈ normalBundleSet (n := n) k S,
            @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v'.proj) _ v'.2 < ε →
            expMap (E := 𝔼 n) v'.proj v'.2 = expMap (E := 𝔼 n) v.proj v.2 → v' ∈ O := by
  classical
  rcases S.eq_empty_or_nonempty with hSe | ⟨x₁, hx₁⟩
  · exact ⟨1, one_pos, fun v hv ↦ absurd (hSe ▸ hv.1) (Set.notMem_empty _)⟩
  have : Nonempty M := ⟨x₁⟩
  have : Nonempty (TangentBundle 𝓘(ℝ, 𝔼 n) M) := ⟨⟨x₁, 0⟩⟩
  have h1 : ∀ x ∈ S, ∃ (Q : Set M) (Vl : M → TangentBundle 𝓘(ℝ, 𝔼 n) M)
      (O : Set (TangentBundle 𝓘(ℝ, 𝔼 n) M)) (A : Set M) (r : ℝ),
      IsLocalNormalInverse (n := n) k S Q Vl O ∧ IsOpen A ∧ x ∈ A ∧ 0 < r ∧
        ∀ v : TangentBundle 𝓘(ℝ, 𝔼 n) M, v.proj ∈ A →
          @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 < r → v ∈ O := by
    intro x hx
    obtain ⟨Q, Vl, O, hO, hQ⟩ := hloc x hx
    obtain ⟨A, hA, hxA, r, hr, h⟩ := exists_open_radius (n := n) hO
    exact ⟨Q, Vl, O, A, r, hQ, hA, hxA, hr, h⟩
  choose! Q Vl O A r hQ hAo hxA hr hAO using h1
  obtain ⟨t, htS, hcov⟩ := hS.elim_nhds_subcover A
    (fun x hx ↦ (hAo x hx).mem_nhds (hxA x hx))
  obtain ⟨r₀, hr₀, hr₀le⟩ := tube_exists_pos_le_finset t r (fun x hx ↦ hr x (htS x hx))
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_emetric (ι := t) (c := fun i : t ↦ A i.1) hS
    (fun i ↦ hAo i.1 (htS i.1 i.2)) (by
      intro y hy
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcov hy)
      exact mem_iUnion.2 ⟨⟨x, hx⟩, hyx⟩)
  obtain ⟨c, hc0, hcδ⟩ := exists_between (ENNReal.half_pos hδ.ne')
  have hctop : c ≠ ⊤ := (lt_of_lt_of_le hcδ le_top).ne
  have hε₁ : 0 < c.toReal := ENNReal.toReal_pos hc0.ne' hctop
  have hofReal : ENNReal.ofReal c.toReal = c := ENNReal.ofReal_toReal hctop
  refine ⟨min r₀ c.toReal, lt_min hr₀ hε₁, ?_⟩
  -- closeness of the base point and the image
  have hd : ∀ w : TangentBundle 𝓘(ℝ, 𝔼 n) M,
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) w.proj) _ w.2 < min r₀ c.toReal →
        edist w.proj (expMap (E := 𝔼 n) w.proj w.2) < c := by
    intro w hw
    refine lt_of_le_of_lt (edist_expMap_le (E := 𝔼 n) w.proj w.2) ?_
    rw [← hofReal]
    exact (ENNReal.ofReal_lt_ofReal_iff hε₁).2 (lt_of_lt_of_le hw (min_le_right _ _))
  intro v hv hvn
  obtain ⟨i, hi⟩ := hleb v.proj hv.1
  have hx : (i : M) ∈ t := i.2
  have hmem : ∀ w : TangentBundle 𝓘(ℝ, 𝔼 n) M,
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) w.proj) _ w.2 < min r₀ c.toReal →
        edist w.proj v.proj < δ → w ∈ O i := by
    intro w hw hwd
    exact hAO i (htS _ hx) w (hi (mem_eball.2 hwd))
      (lt_of_lt_of_le hw ((min_le_left _ _).trans (hr₀le _ hx)))
  refine ⟨Q i, Vl i, O i, hQ i (htS _ hx), hmem v hvn (by simpa using hδ), ?_⟩
  intro v' _ hv'n hexp
  refine hmem v' hv'n ?_
  have h1 := hd v hvn
  have h2 := hd v' hv'n
  rw [← hexp] at h1
  calc edist v'.proj v.proj ≤ edist v'.proj (expMap (E := 𝔼 n) v'.proj v'.2) +
        edist (expMap (E := 𝔼 n) v'.proj v'.2) v.proj := edist_triangle _ _ _
    _ < c + c := by
        rw [edist_comm (expMap (E := 𝔼 n) v'.proj v'.2) v.proj]
        exact ENNReal.add_lt_add h2 h1
    _ ≤ δ / 2 + δ / 2 := add_le_add hcδ.le hcδ.le
    _ = δ := ENNReal.add_halves δ

end RicciGeometry
