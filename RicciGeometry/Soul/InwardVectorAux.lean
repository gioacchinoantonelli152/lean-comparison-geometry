module

public import RicciGeometry.Liouville.GeodesicFlow
public import RicciGeometry.Liouville.UnitTangentBundle
public import RicciGeometry.Manifold.HopfRinowNotes

/-!
# Limits of tangent vectors along an ultrafilter (auxiliary lemmas)

Lecture notes, Lemma 13.7 (9) ("limiting argument from 10", p. 77).

For base points `f x → p` along an ultrafilter we need vectors `ν x ∈ T_{f x}M` converging **in
`TM`**:

* `exists_reversed_limit` -- minimizing vectors `ν x` from `f x` to a fixed `y`, parametrized by the
  reversed velocity of the geodesic from `y` (a compact family: the closed ball of `T_yM`), converge
  in `TM` to a minimizing vector `d` from `p` to `y`;
* `exists_coord_limit` -- nonzero vectors `e x ∈ T_{f x}M` have positive multiples `r x • e x`
  converging in `TM` to a nonzero vector `w ∈ T_pM` (normalization in the trivialization at `p`).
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
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

/-- **Reversed minimizing vectors converge.** -/
theorem exists_reversed_limit {α : Type*} (𝒰 : Ultrafilter α) {f : α → M} {p y : M}
    (hf : Tendsto f 𝒰 (𝓝 p)) :
    ∃ (ν : α → 𝔼 n) (d : 𝔼 n),
      (∀ x, expMap (E := 𝔼 n) (f x) (ν x) = y ∧
        edist (f x) y = ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) (f x)) _ (ν x))) ∧
      expMap (E := 𝔼 n) p d = y ∧
      edist p y = ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ d) ∧
      Tendsto (fun x ↦ (⟨f x, ν x⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) 𝒰 (𝓝 ⟨p, d⟩) := by
  have hHR : ∀ x, ∃ v : TangentSpace 𝓘(ℝ, 𝔼 n) y, expMap (E := 𝔼 n) y v = f x ∧
      edist y (f x) = ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ v) := fun x ↦ by
    obtain ⟨v, h1, h2, -⟩ := exists_expMap_eq_edist_of_completeSpace (E := 𝔼 n) y (f x)
    exact ⟨v, h1, h2⟩
  choose v hv1 hv2 using hHR
  -- the continuous map `Ψ`: reversed velocity of the geodesic from `y`
  set Ψ : (𝔼 n) → TangentBundle 𝓘(ℝ, 𝔼 n) M := fun w ↦
    ⟨(geodesicFlow (⟨y, w⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) 1).proj,
      (-1 : ℝ) • (geodesicFlow (⟨y, w⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) 1).2⟩ with hΨdef
  have hΨ : Continuous Ψ :=
    continuous_smul_tangentBundle (f := fun w : 𝔼 n ↦ geodesicFlow (⟨y, w⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) 1)
      ((continuous_geodesicFlow 1).comp (contMDiff_tangentBundle_mk (E := 𝔼 n) (M := M) y).continuous)
      continuous_const
  -- boundedness of `v x`
  have hedist : Tendsto (fun x ↦ edist y (f x)) 𝒰 (𝓝 (edist y p)) :=
    ((continuous_const.edist continuous_id).continuousAt.tendsto).comp hf
  have hvn : ∀ x, @norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ (v x) = (edist y (f x)).toReal := fun x ↦ by
    rw [hv2 x, ENNReal.toReal_ofReal (norm_nonneg _)]
  have hvnt : Tendsto (fun x ↦ @norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ (v x)) 𝒰
      (𝓝 (edist y p).toReal) := by
    simp only [hvn]
    obtain ⟨v', -, hv', -⟩ := exists_expMap_eq_edist_of_completeSpace (E := 𝔼 n) y p
    exact (ENNReal.tendsto_toReal (by rw [hv']; exact ENNReal.ofReal_ne_top)).comp hedist
  have hbd : ∀ᶠ x in (𝒰 : Filter α), v x ∈ closedBall (0 : TangentSpace 𝓘(ℝ, 𝔼 n) y)
      ((edist y p).toReal + 1) := by
    filter_upwards [hvnt.eventually (gt_mem_nhds (lt_add_one (edist y p).toReal))] with x hx
    rw [mem_closedBall_zero_iff]; exact hx.le
  have hK : IsCompact (closedBall (0 : TangentSpace 𝓘(ℝ, 𝔼 n) y) ((edist y p).toReal + 1)) :=
    isCompact_closedBall _ _
  obtain ⟨v₀, -, hv₀⟩ := hK.ultrafilter_le_nhds (𝒰.map v) (by
    rw [Ultrafilter.coe_map, le_principal_iff]; exact hbd)
  have hvlim : Tendsto v 𝒰 (𝓝 v₀) := by
    rw [Ultrafilter.coe_map] at hv₀; exact hv₀
  -- the reversal facts
  have hrev : ∀ w : 𝔼 n, expMap (E := 𝔼 n) (geodesicFlow (⟨y, w⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) 1).proj
      (-(geodesicFlow (⟨y, w⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) 1).2 : 𝔼 n) = y := fun w ↦ by
    have h := geodesic_reverse (E := 𝔼 n) (⟨y, w⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) 1 1
    rw [sub_self] at h
    exact h.trans (geodesic_zero y w)
  have hnormrev : ∀ w : 𝔼 n, @norm (TangentSpace 𝓘(ℝ, 𝔼 n)
      (geodesicFlow (⟨y, w⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) 1).proj) _
      (-(geodesicFlow (⟨y, w⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) 1).2 : 𝔼 n) =
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ w := fun w ↦ by
    rw [norm_neg]; exact tnorm_geodesicFlow (E := 𝔼 n) y w 1
  have hbase : ∀ w : 𝔼 n, (geodesicFlow (⟨y, w⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) 1).proj =
      expMap (E := 𝔼 n) y w := fun w ↦ rfl
  have hΨeq : ∀ w : 𝔼 n, Ψ w = ⟨expMap (E := 𝔼 n) y w,
      -(geodesicFlow (⟨y, w⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) 1).2⟩ := fun w ↦
    tangentBundle_mk_congr (hbase w) (neg_one_smul ℝ _)
  -- the base point of the limit
  have hproj : Continuous fun w : 𝔼 n ↦ (Ψ w).proj :=
    (FiberBundle.continuous_proj (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n))).comp hΨ
  have hprojx : ∀ x, (Ψ (v x)).proj = f x := fun x ↦
    (congrArg Bundle.TotalSpace.proj (hΨeq (v x))).trans (hv1 x)
  have hb : (geodesicFlow (⟨y, v₀⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) 1).proj = p := by
    have h1 : Tendsto (fun x ↦ (Ψ (v x)).proj) 𝒰 (𝓝 (Ψ v₀).proj) :=
      (hproj.continuousAt.tendsto).comp hvlim
    have h2 : Tendsto (fun x ↦ (Ψ (v x)).proj) 𝒰 (𝓝 p) := by
      simp only [hprojx]; exact hf
    exact tendsto_nhds_unique h1 h2
  have hnorm0 : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _
      (-(geodesicFlow (⟨y, v₀⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) 1).2 : 𝔼 n) =
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ v₀ := by
    rw [← hb]; exact hnormrev v₀
  have hedist0 : edist y p = ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ v₀) := by
    have h1 : Tendsto (fun x ↦ ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ (v x))) 𝒰
        (𝓝 (ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ v₀))) :=
      (ENNReal.continuous_ofReal.continuousAt.tendsto).comp
        (((continuous_norm (E := TangentSpace 𝓘(ℝ, 𝔼 n) y)).tendsto v₀).comp hvlim)
    have h2 : Tendsto (fun x ↦ ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ (v x))) 𝒰
        (𝓝 (edist y p)) := by
      simp only [← hv2]; exact hedist
    exact tendsto_nhds_unique h2 h1
  refine ⟨fun x ↦ -(geodesicFlow (⟨y, v x⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) 1).2,
    -(geodesicFlow (⟨y, v₀⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) 1).2, ?_, ?_, ?_, ?_⟩
  · intro x
    have hfx : f x = (geodesicFlow (⟨y, v x⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) 1).proj :=
      (hv1 x).symm
    refine ⟨by rw [hfx]; exact hrev (v x), ?_⟩
    beta_reduce
    have hv2' := hv2 x
    rw [hfx] at hv2' ⊢
    exact (edist_comm _ _).trans (hv2'.trans (congrArg ENNReal.ofReal (hnormrev (v x)).symm))
  · rw [← hb]; exact hrev v₀
  · rw [edist_comm, hedist0, hnorm0]
  · have h1 : Tendsto (fun x ↦ Ψ (v x)) 𝒰 (𝓝 (Ψ v₀)) := (hΨ.continuousAt.tendsto).comp hvlim
    have h2 : ∀ x, (⟨f x, -(geodesicFlow (⟨y, v x⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) 1).2⟩ :
        TangentBundle 𝓘(ℝ, 𝔼 n) M) = Ψ (v x) := fun x ↦
      (tangentBundle_mk_congr (hv1 x).symm rfl).trans (hΨeq (v x)).symm
    have h3 : Ψ v₀ = (⟨p, -(geodesicFlow (⟨y, v₀⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) 1).2⟩ :
        TangentBundle 𝓘(ℝ, 𝔼 n) M) :=
      (hΨeq v₀).trans (tangentBundle_mk_congr hb rfl)
    rw [h3] at h1
    exact h1.congr (fun x ↦ (h2 x).symm)

/-- **Normalized coordinates converge.** -/
theorem exists_coord_limit {α : Type*} (𝒰 : Ultrafilter α) {f : α → M} {p : M}
    (hf : Tendsto f 𝒰 (𝓝 p)) {e : α → 𝔼 n} (he : ∀ᶠ x in (𝒰 : Filter α), e x ≠ 0) :
    ∃ (r : α → ℝ) (w : 𝔼 n), (∀ᶠ x in (𝒰 : Filter α), 0 < r x) ∧ w ≠ 0 ∧
      Tendsto (fun x ↦ (⟨f x, r x • e x⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) 𝒰 (𝓝 ⟨p, w⟩) := by
  set τ := trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) p with hτ
  have hpb : p ∈ τ.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) p
  have hbase : ∀ᶠ x in (𝒰 : Filter α), f x ∈ τ.baseSet :=
    hf.eventually_mem (τ.open_baseSet.mem_nhds hpb)
  set c : α → 𝔼 n := fun x ↦ (τ (⟨f x, e x⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)).2 with hc
  have hc0 : ∀ᶠ x in (𝒰 : Filter α), c x ≠ 0 := by
    filter_upwards [hbase, he] with x hx hex h
    apply hex
    have h1 : τ.linearEquivAt ℝ (f x) hx (e x) = 0 := h
    exact (τ.linearEquivAt ℝ (f x) hx).injective (h1.trans (map_zero (τ.linearEquivAt ℝ (f x) hx)).symm)
  set r : α → ℝ := fun x ↦ ‖c x‖⁻¹ with hr
  have hrpos : ∀ᶠ x in (𝒰 : Filter α), 0 < r x := by
    filter_upwards [hc0] with x hx
    exact inv_pos.2 (norm_pos_iff.2 hx)
  have hsph : ∀ᶠ x in (𝒰 : Filter α), r x • c x ∈ sphere (0 : 𝔼 n) 1 := by
    filter_upwards [hc0] with x hx
    rw [mem_sphere_zero_iff_norm, norm_smul, hr]
    simp only [norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)
  obtain ⟨cs, hcs_mem, hcs⟩ := (isCompact_sphere (0 : 𝔼 n) 1).ultrafilter_le_nhds
    (𝒰.map (fun x ↦ r x • c x)) (by rw [Ultrafilter.coe_map, le_principal_iff]; exact hsph)
  have hcslim : Tendsto (fun x ↦ r x • c x) 𝒰 (𝓝 cs) := by
    rw [Ultrafilter.coe_map] at hcs; exact hcs
  set Λ := τ.continuousLinearEquivAt ℝ p hpb with hΛ
  set w : 𝔼 n := Λ.symm cs with hw
  have hτw : (τ (⟨p, w⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)).2 = cs := Λ.apply_symm_apply cs
  have hcs1 : ‖cs‖ = 1 := mem_sphere_zero_iff_norm.1 hcs_mem
  refine ⟨r, w, hrpos, ?_, ?_⟩
  · intro h0
    have h1 : cs = 0 := by
      rw [← hτw]
      have h2 : Λ w = 0 := by rw [h0]; exact map_zero Λ
      exact h2
    rw [h1, norm_zero] at hcs1
    exact zero_ne_one hcs1
  · have hz : (⟨p, w⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈ τ.source := τ.mem_source.2 hpb
    refine (τ.tendsto_nhds_iff hz).2 ⟨hf, ?_⟩
    rw [hτw]
    refine hcslim.congr' ?_
    filter_upwards [hbase] with x hx
    exact ((τ.linear ℝ hx).map_smul (r x) (e x)).symm

/-- **Nonnegativity of the pairing passes to `TM`-limits.** If `⟨f x, a x⟩ → ⟨p, da⟩` and
`⟨f x, b x⟩ → ⟨p, db⟩` in `TM` along an ultrafilter and `⟨a x, b x⟩_{f x} ≥ 0`, then
`⟨da, db⟩_p ≥ 0` (polarization, the norm is continuous on `TM`). -/
theorem inner_limit_nonneg {α : Type*} (𝒰 : Ultrafilter α) {f : α → M} {p : M}
    (hf : Tendsto f 𝒰 (𝓝 p)) {a b : α → 𝔼 n} {da db : 𝔼 n}
    (ha : Tendsto (fun x ↦ (⟨f x, a x⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) 𝒰 (𝓝 ⟨p, da⟩))
    (hb : Tendsto (fun x ↦ (⟨f x, b x⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) 𝒰 (𝓝 ⟨p, db⟩))
    (hpos : ∀ᶠ x in (𝒰 : Filter α), 0 ≤ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (f x)) _ (a x) (b x)) :
    0 ≤ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ da db := by
  set τ := trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) p with hτ
  have hpb : p ∈ τ.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) p
  have hbase : ∀ᶠ x in (𝒰 : Filter α), f x ∈ τ.baseSet :=
    hf.eventually_mem (τ.open_baseSet.mem_nhds hpb)
  have hza : (⟨p, da⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈ τ.source := τ.mem_source.2 hpb
  have hzb : (⟨p, db⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈ τ.source := τ.mem_source.2 hpb
  have hzs : (⟨p, da + db⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈ τ.source := τ.mem_source.2 hpb
  have hκa := ((τ.tendsto_nhds_iff hza).1 ha).2
  have hκb := ((τ.tendsto_nhds_iff hzb).1 hb).2
  have hsum : Tendsto (fun x ↦ (⟨f x, a x + b x⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) 𝒰
      (𝓝 ⟨p, da + db⟩) := by
    refine (τ.tendsto_nhds_iff hzs).2 ⟨hf, ?_⟩
    have hlim : (τ (⟨p, da + db⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)).2 =
        (τ (⟨p, da⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)).2 + (τ (⟨p, db⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)).2 :=
      (τ.linear ℝ hpb).map_add da db
    rw [hlim]
    refine (hκa.add hκb).congr' ?_
    filter_upwards [hbase] with x hx
    exact ((τ.linear ℝ hx).map_add (a x) (b x)).symm
  have hn : Continuous (fun z : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ ‖z.2‖) := continuous_norm_tangentBundle
  have hna := (hn.tendsto _).comp ha
  have hnb := (hn.tendsto _).comp hb
  have hns := (hn.tendsto _).comp hsum
  let nrm : ∀ q : M, (𝔼 n) → ℝ := fun q u ↦ @norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ u
  have hA : Tendsto (fun x ↦ (nrm (f x) (a x + b x) * nrm (f x) (a x + b x) -
      nrm (f x) (a x) * nrm (f x) (a x) - nrm (f x) (b x) * nrm (f x) (b x)) / 2) 𝒰
      (𝓝 ((nrm p (da + db) * nrm p (da + db) - nrm p da * nrm p da - nrm p db * nrm p db) / 2)) :=
    (((hns.mul hns).sub (hna.mul hna)).sub (hnb.mul hnb)).div_const 2
  have hid : ∀ (q : M) (u w : 𝔼 n), @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ u w =
      (nrm q (u + w) * nrm q (u + w) - nrm q u * nrm q u - nrm q w * nrm q w) / 2 :=
    fun q u w ↦ @real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two
      (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ _ u w
  rw [hid p da db]
  refine ge_of_tendsto hA ?_
  filter_upwards [hpos] with x hx
  rw [hid (f x) (a x) (b x)] at hx
  exact hx

end RicciGeometry
