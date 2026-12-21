module

public import RicciGeometry.Soul.RelTangentLocal

/-!
# Lemma 13.7 (6): `p ↦ E_p` is continuous, read as a closed graph

Lecture notes, Lemma 13.7 (6), p. 74. Reading: `{z ∈ TM | z.1 ∈ C ∧ z.2 ∈ E_{z.1}}` is closed; together with `finrank_relTangent`
(`dim E_p = k` for all `p ∈ C`) this is continuity into the Grassmannian.

* `mem_range_of_tendsto_clm` -- a limit of values `A_a ξ_a` of operators `A_a → D` (`D` injective) lies in
  `range D`;
* `isClosed_relTangent_graph` -- Lemma 13.7 (6).

Proof. Near `z₀ = (p, v)` in the closure of the graph `S`, use the local picture `ψ` at `p`
(`exists_local_picture`): points of `S` over `C ∩ U` are `(ψ w, Dψ(w) ξ)` (`relTangent_eq_range_mfderiv`),
`w → w_p` (embedding), and in the tangent trivialization at `p` the fibre coordinate is
`D(chart ∘ ψ)(w) ξ`, with `D(chart ∘ ψ)(w) → Dψ(w_p)` injective.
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

/-- **A limit of values of operators converging to an injective operator lies in its range.** -/
theorem mem_range_of_tendsto_clm {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {α : Type*} {l : Filter α} [l.NeBot] {D : X →L[ℝ] Y} (hD : Injective D)
    {A : α → (X →L[ℝ] Y)} (hA : Tendsto A l (𝓝 D)) {ξ : α → X} {y : Y}
    (hy : Tendsto (fun a ↦ A a (ξ a)) l (𝓝 y)) : y ∈ Set.range D := by
  obtain ⟨P, hP⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hD
  set B : ℝ := 2 * ‖P‖ * (‖y‖ + 1) with hB
  have hAD : Tendsto (fun a ↦ ‖A a - D‖) l (𝓝 0) := by
    have := (hA.sub_const D).norm
    simpa using this
  have hev1 : ∀ᶠ a in l, ‖A a - D‖ ≤ 1 / (2 * (‖P‖ + 1)) := by
    have hpos : (0 : ℝ) < 1 / (2 * (‖P‖ + 1)) := by positivity
    exact (hAD.eventually (ge_mem_nhds hpos))
  have hev2 : ∀ᶠ a in l, ‖A a (ξ a)‖ ≤ ‖y‖ + 1 := by
    have h := hy.norm
    exact h.eventually (ge_mem_nhds (by linarith [norm_nonneg y]))
  have hbd : ∀ᶠ a in l, ‖ξ a‖ ≤ B := by
    filter_upwards [hev1, hev2] with a h1 h2
    have hξ : ξ a = P (A a (ξ a) - (A a - D) (ξ a)) := by
      have : D (ξ a) = A a (ξ a) - (A a - D) (ξ a) := by
        simp
      rw [← this]
      exact (hP (ξ a)).symm
    have h3 : ‖ξ a‖ ≤ ‖P‖ * (‖A a (ξ a)‖ + ‖A a - D‖ * ‖ξ a‖) := by
      calc ‖ξ a‖ = ‖P (A a (ξ a) - (A a - D) (ξ a))‖ := by rw [← hξ]
        _ ≤ ‖P‖ * ‖A a (ξ a) - (A a - D) (ξ a)‖ := P.le_opNorm _
        _ ≤ ‖P‖ * (‖A a (ξ a)‖ + ‖(A a - D) (ξ a)‖) := by
            gcongr; exact norm_sub_le _ _
        _ ≤ ‖P‖ * (‖A a (ξ a)‖ + ‖A a - D‖ * ‖ξ a‖) := by
            gcongr; exact (A a - D).le_opNorm _
    have hPn : ‖P‖ * ‖A a - D‖ ≤ 1 / 2 := by
      calc ‖P‖ * ‖A a - D‖ ≤ ‖P‖ * (1 / (2 * (‖P‖ + 1))) := by gcongr
        _ = ‖P‖ / (2 * (‖P‖ + 1)) := by ring
        _ ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [norm_nonneg P]
    have h4 : ‖ξ a‖ ≤ ‖P‖ * (‖y‖ + 1) + 1 / 2 * ‖ξ a‖ := by
      calc ‖ξ a‖ ≤ ‖P‖ * (‖A a (ξ a)‖ + ‖A a - D‖ * ‖ξ a‖) := h3
        _ = ‖P‖ * ‖A a (ξ a)‖ + (‖P‖ * ‖A a - D‖) * ‖ξ a‖ := by ring
        _ ≤ ‖P‖ * (‖y‖ + 1) + 1 / 2 * ‖ξ a‖ := by
            gcongr
    rw [hB]
    linarith
  have hsmall : Tendsto (fun a ↦ (A a - D) (ξ a)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hAD.mul_const B)
    filter_upwards [hbd] with a ha
    calc ‖(A a - D) (ξ a)‖ ≤ ‖A a - D‖ * ‖ξ a‖ := (A a - D).le_opNorm _
      _ ≤ ‖A a - D‖ * B := by gcongr
  have hlim : Tendsto (fun a ↦ D (ξ a)) l (𝓝 y) := by
    have := hy.sub hsmall
    simpa using this.congr fun a ↦ by simp
  have hclosed : IsClosed (LinearMap.range D.toLinearMap : Set Y) :=
    Submodule.closed_of_finiteDimensional _
  exact hclosed.mem_of_tendsto hlim (Eventually.of_forall fun a ↦ ⟨ξ a, rfl⟩)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] {C : Set M}

/-- **The tangent trivialization of a pushed-forward vector.** For `ψ : 𝔼 k → M` smooth at `w`
with `ψ w` in the chart source at `y`, the coordinate change of `Dψ(w) ξ` to the chart at `y` is
`D(chart_y ∘ ψ)(w) ξ`. -/
theorem tangentCoordChange_mfderiv_apply {k : ℕ} {ψ : (𝔼 k) → M} {w : 𝔼 k}
    (hψ : ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ ψ w) {y : M}
    (hy : ψ w ∈ (chartAt (𝔼 n) y).source) (ξ : 𝔼 k) :
    tangentCoordChange 𝓘(ℝ, 𝔼 n) (ψ w) y (ψ w)
        (mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ψ w ξ : 𝔼 n) =
      fderiv ℝ (fun w' ↦ chartAt (𝔼 n) y (ψ w')) w ξ := by
  have hmd : MDifferentiableAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ψ w := hψ.mdifferentiableAt (by simp)
  have hch : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (chartAt (𝔼 n) y) (ψ w) :=
    mdifferentiableAt_atlas (chart_mem_atlas _ _) hy
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, 𝔼 k)) (I' := 𝓘(ℝ, 𝔼 n)) (I'' := 𝓘(ℝ, 𝔼 n)) w hch hmd
  have hdiff : DifferentiableAt ℝ (chartAt (𝔼 n) y ∘ ψ) w :=
    mdifferentiableAt_iff_differentiableAt.1 (hch.comp w hmd)
  have h2 : mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) (chartAt (𝔼 n) y ∘ ψ) w = fderiv ℝ (chartAt (𝔼 n) y ∘ ψ) w :=
    hdiff.hasFDerivAt.hasMFDerivAt.mfderiv
  rw [mfderiv_chartAt_eq_tangentCoordChange hy] at hcomp
  have h3 := congrArg (fun L : TangentSpace 𝓘(ℝ, 𝔼 k) w →L[ℝ] TangentSpace 𝓘(ℝ, 𝔼 n) (chartAt (𝔼 n) y (ψ w)) ↦ L ξ) hcomp
  rw [h2] at h3
  exact h3.symm

/-- **Lemma 13.7 (6).** The graph `{(p, v) | p ∈ C, v ∈ E_p}` of `p ↦ E_p` is closed in `TM`. -/
theorem isClosed_relTangent_graph (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) :
    IsClosed {z : TangentBundle 𝓘(ℝ, 𝔼 n) M |
      z.1 ∈ C ∧ (z.2 : 𝔼 n) ∈ relTangent (n := n) C z.1} := by
  set S : Set (TangentBundle 𝓘(ℝ, 𝔼 n) M) :=
    {z | z.1 ∈ C ∧ (z.2 : 𝔼 n) ∈ relTangent (n := n) C z.1} with hS
  have hproj : Continuous (fun z : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ z.1) :=
    FiberBundle.continuous_proj (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n))
  have hSC : S ⊆ (fun z : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ z.1) ⁻¹' C := fun z hz ↦ hz.1
  refine isClosed_of_closure_subset fun z₀ hz₀ ↦ ?_
  have hz₀C : z₀.1 ∈ C :=
    ((hcpt.isClosed.preimage hproj).closure_subset_iff.2 hSC) hz₀
  rcases z₀ with ⟨p, v⟩
  obtain ⟨a, U, Wb, ι, ψ, -, hU, hpU, hWb, -, -, -, hl, hCU, ⟨wp, hwp, hψwp⟩⟩ :=
    exists_local_picture hne htc hcpt hz₀C
  subst hψwp
  refine ⟨hz₀C, ?_⟩
  have hE := relTangent_eq_range_mfderiv hne htc hcpt rfl hU hl hCU hwp hz₀C hpU
  suffices hv : (v : 𝔼 n) ∈ Set.range
      (mfderiv 𝓘(ℝ, 𝔼 (setDim (n := n) C)) 𝓘(ℝ, 𝔼 n) ψ wp :
        (𝔼 (setDim (n := n) C)) →L[ℝ] (𝔼 n)) by
    show (v : 𝔼 n) ∈ (relTangent (n := n) C (ψ wp) : Set (𝔼 n))
    rw [hE]; exact hv
  have hψat : ContMDiffAt 𝓘(ℝ, 𝔼 (setDim (n := n) C)) 𝓘(ℝ, 𝔼 n) ∞ ψ wp :=
    hl.2.2.1.contMDiffAt (hWb.mem_nhds hwp)
  have hψat' : ∀ w ∈ Wb, ContMDiffAt 𝓘(ℝ, 𝔼 (setDim (n := n) C)) 𝓘(ℝ, 𝔼 n) ∞ ψ w := fun w hw ↦
    hl.2.2.1.contMDiffAt (hWb.mem_nhds hw)
  have hne' : (𝓝[S] (⟨ψ wp, v⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 hz₀
  set l := 𝓝[S] (⟨ψ wp, v⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) with hl_def
  have hl_le : l ≤ 𝓝 (⟨ψ wp, v⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) := nhdsWithin_le_nhds
  -- the tangent trivialization at `ψ wp`
  set τ := trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) (ψ wp) with hτ
  have hτapp : ∀ z : TangentBundle 𝓘(ℝ, 𝔼 n) M,
      τ z = (z.1, tangentCoordChange 𝓘(ℝ, 𝔼 n) z.1 (ψ wp) z.1 (z.2 : 𝔼 n)) := fun z ↦ rfl
  have hτsrc : (⟨ψ wp, v⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈ τ.source := by
    rw [hτ, TangentBundle.trivializationAt_source]
    exact mem_chart_source _ _
  have hτcont : ContinuousAt τ (⟨ψ wp, v⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) :=
    τ.continuousOn.continuousAt (τ.open_source.mem_nhds hτsrc)
  have hτ2lim : Tendsto (fun z ↦ (τ z).2) l (𝓝 (v : 𝔼 n)) := by
    have h1 : Tendsto (fun z ↦ (τ z).2) l
        (𝓝 (τ (⟨ψ wp, v⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)).2) :=
      (continuous_snd.tendsto _).comp (hτcont.tendsto.mono_left hl_le)
    have h2 : (τ (⟨ψ wp, v⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)).2 = (v : 𝔼 n) := by
      rw [hτapp]
      exact tangentCoordChange_self (mem_extChartAt_source _)
    rwa [h2] at h1
  -- the chart expression of `ψ`
  set g : (𝔼 (setDim (n := n) C)) → (𝔼 n) := fun w ↦ chartAt (𝔼 n) (ψ wp) (ψ w) with hg
  have hgd : ContDiffAt ℝ ∞ g wp :=
    contMDiffAt_iff_contDiffAt.1
      ((contMDiffAt_extChartAt' (I := 𝓘(ℝ, 𝔼 n)) (n := ∞) (x := ψ wp)
        (mem_chart_source _ _)).comp wp hψat)
  have hgD : ∀ ξ, fderiv ℝ g wp ξ = (mfderiv 𝓘(ℝ, 𝔼 (setDim (n := n) C)) 𝓘(ℝ, 𝔼 n) ψ wp ξ : 𝔼 n) := by
    intro ξ
    have := tangentCoordChange_mfderiv_apply hψat (mem_chart_source (𝔼 n) (ψ wp)) ξ
    have h0 : tangentCoordChange 𝓘(ℝ, 𝔼 n) (ψ wp) (ψ wp) (ψ wp)
        (mfderiv 𝓘(ℝ, 𝔼 (setDim (n := n) C)) 𝓘(ℝ, 𝔼 n) ψ wp ξ : 𝔼 n) =
        (mfderiv 𝓘(ℝ, 𝔼 (setDim (n := n) C)) 𝓘(ℝ, 𝔼 n) ψ wp ξ : 𝔼 n) :=
      tangentCoordChange_self (I := 𝓘(ℝ, 𝔼 n)) (x := ψ wp) (z := ψ wp)
        (mem_extChartAt_source (I := 𝓘(ℝ, 𝔼 n)) (ψ wp))
    exact this.symm.trans h0
  set D : (𝔼 (setDim (n := n) C)) →L[ℝ] (𝔼 n) :=
    (mfderiv 𝓘(ℝ, 𝔼 (setDim (n := n) C)) 𝓘(ℝ, 𝔼 n) ψ wp :
      (𝔼 (setDim (n := n) C)) →L[ℝ] (𝔼 n)) with hD
  have hgDeq : fderiv ℝ g wp = D := ContinuousLinearMap.ext hgD
  have hDinj : Injective D := hl.2.2.2.1 wp hwp
  have hfd_tend : Tendsto (fun w ↦ fderiv ℝ g w) (𝓝 wp) (𝓝 D) := by
    rw [← hgDeq]
    exact (hgd.fderiv_right (m := 0) (by simp)).continuousAt.tendsto
  -- choice of parameters
  set wfun : M → 𝔼 (setDim (n := n) C) := Function.invFunOn ψ Wb with hwfun
  have hwf : ∀ q ∈ ψ '' Wb, wfun q ∈ Wb ∧ ψ (wfun q) = q := fun q hq ↦ Function.invFunOn_pos hq
  have hlS : ∀ᶠ z in l, z ∈ S := self_mem_nhdsWithin
  have hproj_t : Tendsto (fun z : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ z.1) l (𝓝 (ψ wp)) :=
    hproj.continuousAt.tendsto.mono_left hl_le
  have hlU : ∀ᶠ z in l, z.1 ∈ U := hproj_t.eventually_mem (hU.mem_nhds hpU)
  have hlsrc : ∀ᶠ z in l, z ∈ τ.source :=
    (τ.open_source.eventually_mem hτsrc).filter_mono hl_le
  have hlψ : ∀ᶠ z in l, z.1 ∈ ψ '' Wb := by
    filter_upwards [hlS, hlU] with z hzS hzU
    exact hCU ⟨hzS.1, hzU⟩
  have hwt : Tendsto (fun z : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ wfun z.1) l (𝓝 wp) := by
    refine tendsto_def.2 fun T hT ↦ ?_
    obtain ⟨V, hVT, hVo, hwpV⟩ := _root_.mem_nhds_iff.1 hT
    obtain ⟨O, hO, hOiff⟩ := exists_isOpen_of_isLocalParam hl hVo
    have hpO : ψ wp ∈ O := (hOiff wp hwp).2 hwpV
    have hevO : ∀ᶠ z in l, z.1 ∈ O := hproj_t.eventually_mem (hO.mem_nhds hpO)
    filter_upwards [hevO, hlψ] with z hzO hzψ
    obtain ⟨h1, h2⟩ := hwf _ hzψ
    exact hVT ((hOiff _ h1).1 (by rw [h2]; exact hzO))
  -- the coordinates of the fibre vectors
  have hξ' : ∀ z : TangentBundle 𝓘(ℝ, 𝔼 n) M, (z ∈ S ∧ z.1 ∈ U) →
      ∃ ξ : 𝔼 (setDim (n := n) C),
        (mfderiv 𝓘(ℝ, 𝔼 (setDim (n := n) C)) 𝓘(ℝ, 𝔼 n) ψ (wfun z.1) ξ : 𝔼 n) = (z.2 : 𝔼 n) := by
    rintro z ⟨hzS, hzU⟩
    obtain ⟨h1, h2⟩ := hwf z.1 (hCU ⟨hzS.1, hzU⟩)
    have hE' := relTangent_eq_range_mfderiv hne htc hcpt rfl hU hl hCU h1
      (by rw [h2]; exact hzS.1) (by rw [h2]; exact hzU)
    have hz2 : (z.2 : 𝔼 n) ∈ (relTangent (n := n) C (ψ (wfun z.1)) : Set (𝔼 n)) := by
      rw [h2]; exact hzS.2
    rw [hE'] at hz2
    obtain ⟨ξ, hξ⟩ := hz2
    exact ⟨ξ, hξ⟩
  choose! ξfun hξfun using hξ'
  have hτ2 : ∀ᶠ z in l, (τ z).2 = fderiv ℝ g (wfun z.1) (ξfun z) := by
    filter_upwards [hlS, hlU, hlsrc] with z hzS hzU hzsrc
    obtain ⟨h1, h2⟩ := hwf z.1 (hCU ⟨hzS.1, hzU⟩)
    have hsrc : ψ (wfun z.1) ∈ (chartAt (𝔼 n) (ψ wp)).source := by
      rw [h2]
      have : z ∈ τ.source := hzsrc
      rwa [hτ, TangentBundle.trivializationAt_source] at this
    have hid := tangentCoordChange_mfderiv_apply (hψat' _ h1) hsrc (ξfun z)
    rw [hξfun z ⟨hzS, hzU⟩, h2] at hid
    rw [hτapp]
    exact hid
  have hA : Tendsto (fun z : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ fderiv ℝ g (wfun z.1)) l (𝓝 D) :=
    hfd_tend.comp hwt
  have hy : Tendsto (fun z ↦ fderiv ℝ g (wfun z.1) (ξfun z)) l (𝓝 (v : 𝔼 n)) :=
    hτ2lim.congr' (hτ2.mono fun z hz ↦ hz)
  exact mem_range_of_tendsto_clm hDinj hA hy

end RicciGeometry
