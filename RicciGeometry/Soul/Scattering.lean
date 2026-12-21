module

public import RicciGeometry.Soul.ScatteringAux

/-!
# The scattering map and the isotopy lemma

Given tube data `TubeData k S ε V` for a compact nonempty `S` with `NoCriticalPointsOfDist S`,
the glued inward field `X` has a complete flow `Φ`. The scattering map
`Ψ p = e^t V(Φ_t p)` (any `t` with `d_S(Φ_t p) < ε/2`) and its inverse
`Θ v = Φ_{-s}(exp(e^{-s} v))` are smooth, take values as required, and invert each other:

* `isDiffeomorphicToNormalBundle_of_noCriticalPoints_of_tubeData` -- the isotopy lemma,
  relative to the tubular neighbourhood data (the tube theorem supplies `TubeData` in general,
  the normal ball supplies it for a point).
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

variable {k : ℕ} {S : Set M} {ε : ℝ} {V : M → TangentBundle 𝓘(ℝ, 𝔼 n) M}
  {X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} {Φ : ℝ → M → M}

theorem contMDiff_unscatter (hΦ : IsFlow X Φ) (s : ℝ) :
    ContMDiff 𝓘(ℝ, 𝔼 n).tangent 𝓘(ℝ, 𝔼 n) ∞ (unscatter (n := n) Φ s) := by
  have hexp : ContMDiff 𝓘(ℝ, 𝔼 n).tangent 𝓘(ℝ, 𝔼 n) ∞
      (fun v : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ expMap (E := 𝔼 n) v.proj v.2) :=
    contMDiffOn_univ.1 ((contMDiffOn_expMap (E := 𝔼 n) (M := M)).mono fun v _ ↦
      mem_expDomain_of_completeSpace (E := 𝔼 n) v.proj v.2)
  have hsm : ContMDiff 𝓘(ℝ, 𝔼 n).tangent 𝓘(ℝ, 𝔼 n).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ tangentSMul (Real.exp (-s)) v) :=
    (contMDiff_tangentSMul (n := n) (M := M)).comp
      ((contMDiff_const (c := Real.exp (-s))).prodMk contMDiff_id)
  exact (hΦ.contMDiff_apply (-s)).comp (hexp.comp hsm)

theorem isOpen_flow_halfTube (hΦ : IsFlow X Φ) (t : ℝ) :
    IsOpen {p : M | Metric.infEDist (Φ t p) S < ENNReal.ofReal (ε / 2)} :=
  isOpen_lt (Metric.continuous_infEDist.comp (hΦ.contMDiff_apply t).continuous) continuous_const

section Smooth

variable (hSc : IsCompact S) (hne : S.Nonempty) (h : TubeData (n := n) k S ε V)
  (hX : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n).tangent ∞
    (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)))
  (hin : ∀ x, x ∉ S → IsInwardAt (n := n) S x (X x)) (hX0 : ∀ x ∈ S, X x = 0)
  (hΦ : IsFlow X Φ)
  (hXZ : ∀ x, Metric.infEDist x S ≤ ENNReal.ofReal (ε / 2) → X x = radialField V x)

include hSc hne h hX hin hX0 hΦ hXZ in
theorem contMDiff_scatterMap :
    ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n).tangent ∞ (scatterMap S ε Φ V) := by
  intro p₀
  obtain ⟨t₀, -, ht₀⟩ := exists_time_mem_tube hSc hne hX hin hX0 hΦ
    (δ := ε / 2) (by linarith [h.pos]) p₀
  have hopen : IsOpen {q : M | Metric.infEDist q S < ENNReal.ofReal ε} :=
    isOpen_lt Metric.continuous_infEDist continuous_const
  have hmem : Φ t₀ p₀ ∈ {q : M | Metric.infEDist q S < ENNReal.ofReal ε} :=
    lt_of_lt_of_le ht₀ (ENNReal.ofReal_le_ofReal (by linarith [h.pos]))
  have hVat : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n).tangent ∞ V (Φ t₀ p₀) :=
    h.smoothOn.contMDiffAt (hopen.mem_nhds hmem)
  have hsm : ContMDiff 𝓘(ℝ, 𝔼 n).tangent 𝓘(ℝ, 𝔼 n).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ tangentSMul (Real.exp t₀) v) :=
    (contMDiff_tangentSMul (n := n) (M := M)).comp
      ((contMDiff_const (c := Real.exp t₀)).prodMk contMDiff_id)
  have hG : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n).tangent ∞ (scatter Φ V t₀) p₀ :=
    (hsm.contMDiffAt.comp (Φ t₀ p₀) hVat).comp p₀ ((hΦ.contMDiff_apply t₀) p₀)
  refine hG.congr_of_eventuallyEq ?_
  exact Filter.mem_of_superset
    ((isOpen_flow_halfTube (S := S) (ε := ε) hΦ t₀).mem_nhds ht₀) fun p hp ↦
    scatterMap_eq h hX hΦ hXZ hp

include h hX hΦ hXZ in
theorem contMDiffOn_unscatterMap :
    ContMDiffOn 𝓘(ℝ, 𝔼 n).tangent 𝓘(ℝ, 𝔼 n) ∞ (unscatterMap ε Φ)
      (normalBundleSet (n := n) k S) := by
  intro v₀ hv₀
  obtain ⟨s₀, -, hs₀⟩ := exists_unscatter_time (n := n) (M := M) h.pos v₀
  have hU : IsOpen {v : TangentBundle 𝓘(ℝ, 𝔼 n) M |
      Real.exp (-s₀) * @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 < ε / 2} :=
    isOpen_lt (continuous_const.mul (continuous_norm_tangent (n := n) (M := M))) continuous_const
  refine (contMDiff_unscatter hΦ s₀ v₀).contMDiffWithinAt.congr_of_eventuallyEq ?_
    (unscatterMap_eq h hX hΦ hXZ hv₀ hs₀)
  exact eventually_nhdsWithin_iff.2 (Filter.mem_of_superset (hU.mem_nhds hs₀) fun v hvU hvS ↦
    unscatterMap_eq h hX hΦ hXZ hvS hvU)

include hSc hne h hX hin hX0 hΦ hXZ in
theorem scatterMap_mem (x : M) :
    scatterMap S ε Φ V x ∈ normalBundleSet (n := n) k S := by
  obtain ⟨t₀, -, ht₀⟩ := exists_time_mem_tube hSc hne hX hin hX0 hΦ
    (δ := ε / 2) (by linarith [h.pos]) x
  rw [scatterMap_eq h hX hΦ hXZ ht₀]
  exact tangentSMul_mem_normalBundleSet (h.mem _ (lt_of_lt_of_le ht₀
    (ENNReal.ofReal_le_ofReal (by linarith [h.pos])))) _

include hSc hne h hX hin hX0 hΦ hXZ in
theorem unscatterMap_scatterMap (x : M) :
    unscatterMap ε Φ (scatterMap S ε Φ V x) = x := by
  obtain ⟨t₀, -, ht₀⟩ := exists_time_mem_tube hSc hne hX hin hX0 hΦ
    (δ := ε / 2) (by linarith [h.pos]) x
  obtain ⟨p, w, hV, hmem, hexp, hn⟩ := exists_base_of_half h ht₀
  have hvdef : scatter (n := n) Φ V t₀ x = ⟨p, (Real.exp t₀ • w : 𝔼 n)⟩ := by
    unfold scatter; rw [hV]; rfl
  have hv : (⟨p, (Real.exp t₀ • w : 𝔼 n)⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈
      normalBundleSet (n := n) k S := tangentSMul_mem_normalBundleSet hmem _
  have hcancel : Real.exp (-t₀) * Real.exp t₀ = 1 := by rw [← Real.exp_add]; simp
  have hs : Real.exp (-t₀) * @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (Real.exp t₀ • w : 𝔼 n) <
      ε / 2 := by
    rw [tnorm_smul, abs_of_pos (Real.exp_pos _), ← mul_assoc, hcancel, one_mul]; exact hn
  rw [scatterMap_eq h hX hΦ hXZ ht₀, hvdef, unscatterMap_eq h hX hΦ hXZ hv hs]
  show Φ (-t₀) (expMap (E := 𝔼 n) p (Real.exp (-t₀) • (Real.exp t₀ • w : 𝔼 n) : 𝔼 n)) = x
  rw [smul_smul, hcancel, one_smul, hexp]
  exact hΦ.neg_apply t₀ x

include h hX hΦ hXZ in
theorem scatterMap_unscatterMap {v : TangentBundle 𝓘(ℝ, 𝔼 n) M}
    (hv : v ∈ normalBundleSet (n := n) k S) :
    scatterMap S ε Φ V (unscatterMap ε Φ v) = v := by
  obtain ⟨p, w, rfl⟩ : ∃ (p : M) (w : 𝔼 n), v = ⟨p, w⟩ := ⟨v.proj, v.2, rfl⟩
  obtain ⟨s, hs0, hs⟩ := exists_unscatter_time (n := n) (M := M) h.pos
    (⟨p, w⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)
  have hcpos : 0 < Real.exp (-s) := Real.exp_pos _
  have hs' : Real.exp (-s) * @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ w < ε / 2 := hs
  have hu : (⟨p, (Real.exp (-s) • w : 𝔼 n)⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈
      normalBundleSet (n := n) k S := tangentSMul_mem_normalBundleSet hv _
  have hun : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (Real.exp (-s) • w : 𝔼 n) < ε / 2 := by
    rw [tnorm_smul, abs_of_pos hcpos]; exact hs'
  have hy : Φ s (unscatter Φ s (⟨p, w⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) =
      expMap (E := 𝔼 n) p (Real.exp (-s) • w : 𝔼 n) := by
    unfold unscatter
    rw [← hΦ.add, show s + -s = 0 by ring, hΦ.zero]
    rfl
  have hε2 : 0 < ε / 2 := by linarith [h.pos]
  have hq : Metric.infEDist (Φ s (unscatter Φ s (⟨p, w⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M))) S <
      ENNReal.ofReal (ε / 2) := by
    rw [hy]
    have := infEDist_expMap_eq h hu (hun.trans (by linarith [h.pos]))
    show _ < _
    rw [this]
    exact (ENNReal.ofReal_lt_ofReal_iff hε2).2 hun
  rw [unscatterMap_eq h hX hΦ hXZ hv hs, scatterMap_eq h hX hΦ hXZ hq]
  unfold scatter
  rw [hy, h.left_inv _ hu (hun.trans (by linarith [h.pos]))]
  have hcancel : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
  exact congrArg (fun z : 𝔼 n ↦ (⟨p, z⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M))
    (by
      show Real.exp s • (Real.exp (-s) • w : 𝔼 n) = w
      rw [smul_smul, hcancel, one_smul])

end Smooth

/-- **The isotopy lemma, relative to tube data** (`ε ≤ 1` version). -/
theorem isDiffeomorphicToNormalBundle_of_tubeData_le_one {k : ℕ} {S : Set M} {ε : ℝ}
    {V : M → TangentBundle 𝓘(ℝ, 𝔼 n) M} (h : TubeData (n := n) k S ε V) (hε : ε ≤ 1)
    (hne : S.Nonempty) (hS : IsCompact S) (hcrit : NoCriticalPointsOfDist (n := n) S) :
    IsDiffeomorphicToNormalBundle (n := n) k S := by
  obtain ⟨X, hXs, hXb, hXin, hXZ, hX0⟩ := exists_inward_glued_field hS.isClosed h hε hcrit
  obtain ⟨Φ, hΦ⟩ := exists_isFlow_of_norm_le_one X hXs hXb
  exact ⟨unscatterMap ε Φ, scatterMap S ε Φ V,
    contMDiffOn_unscatterMap h hXs hΦ hXZ,
    contMDiff_scatterMap hS hne h hXs hXin hX0 hΦ hXZ,
    scatterMap_mem hS hne h hXs hXin hX0 hΦ hXZ,
    unscatterMap_scatterMap hS hne h hXs hXin hX0 hΦ hXZ,
    fun v hv ↦ scatterMap_unscatterMap h hXs hΦ hXZ hv⟩

/-- **Isotopy lemma**, relative to tubular neighbourhood data: if
`S` is compact and nonempty, `TubeData k S ε V` holds for some `ε > 0` and `V`, and `d(·, S)`
has no critical point outside `S`, then `M ≅ νS`. (The embeddedness of `S` enters only through
the tube data.) -/
theorem isDiffeomorphicToNormalBundle_of_noCriticalPoints_of_tubeData {k : ℕ} {S : Set M}
    {ε : ℝ} {V : M → TangentBundle 𝓘(ℝ, 𝔼 n) M} (h : TubeData (n := n) k S ε V)
    (hne : S.Nonempty) (hS : IsCompact S) (hcrit : NoCriticalPointsOfDist (n := n) S) :
    IsDiffeomorphicToNormalBundle (n := n) k S :=
  isDiffeomorphicToNormalBundle_of_tubeData_le_one
    (h.mono (lt_min h.pos one_pos) (min_le_left _ _)) (min_le_right _ _) hne hS hcrit

end RicciGeometry
