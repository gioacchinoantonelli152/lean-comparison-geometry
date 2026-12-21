module

public import RicciGeometry.Soul.TubeAux
public import RicciGeometry.Soul.TubeRadialAux

/-!
# The tubular neighbourhood theorem

For a compact embedded submanifold `S` of a complete connected Riemannian manifold:

* `exists_normalVector_of_closest` -- every `q` is `exp v` for some `v ∈ νS` with `‖v‖ = d(q, S)`
  (Hopf-Rinow and closest-point normality);
* `exists_tubeData` -- there are `ε > 0` and `V` with `TubeData k S ε V`;
* `exists_tube` -- the tubular neighbourhood theorem.

Connectedness of `M` is assumed (author's convention of 2026-11-29: assume `M` connected where needed, stated
explicitly), because the Hopf-Rinow theorem of the library is stated for connected manifolds.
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

variable {k : ℕ} {S : Set M}

-- BODY

/-- **Closest points give normal vectors.** For compact nonempty `S` and any `q`, there is
`v ∈ νS` with `exp v = q` and `d(q, S) = ‖v‖`. -/
theorem exists_normalVector_of_closest (hS : IsCompact S) (hne : S.Nonempty) (q : M) :
    ∃ v : TangentBundle 𝓘(ℝ, 𝔼 n) M, v ∈ normalBundleSet (n := n) k S ∧
      expMap (E := 𝔼 n) v.proj v.2 = q ∧
      Metric.infEDist q S =
        ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2) := by
  obtain ⟨y, hyS, hy⟩ := hS.exists_infEDist_eq_edist hne q
  obtain ⟨v, hv1, hv2, -⟩ := exists_expMap_eq_edist_of_completeSpace (E := 𝔼 n) y q
  have hdist : Metric.infEDist q S =
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ v) := by
    rw [hy, edist_comm]; exact hv2
  refine ⟨⟨y, v⟩, ⟨hyS, ?_⟩, hv1, hdist⟩
  intro w hw
  by_cases h0 : v = 0
  · subst h0
    exact @inner_zero_right ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ _ _ w
  have hs : 0 < @norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ v :=
    lt_of_le_of_ne (norm_nonneg _) (fun h ↦ h0 ((tnorm_eq_zero y).1 h.symm))
  set s := @norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ v with hsdef
  set ν : 𝔼 n := (s⁻¹ • v : 𝔼 n) with hνdef
  have hν : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ ν = 1 := by
    rw [hνdef, tnorm_smul, abs_of_pos (inv_pos.2 hs)]
    exact inv_mul_cancel₀ hs.ne'
  have hsν : (s • ν : 𝔼 n) = v := by
    rw [hνdef, smul_inv_smul₀ hs.ne']
  have hseg : (s • ν : 𝔼 n) ∈ segDom (𝔼 n) y := by
    show edist y (expMap (E := 𝔼 n) y (s • ν : 𝔼 n)) = _
    rw [hsν, hv1]
    exact hv2
  have hmin : ∀ z ∈ S, ENNReal.ofReal s ≤ edist (expMap (E := 𝔼 n) y (s • ν : 𝔼 n)) z := by
    intro z hz
    rw [hsν, hv1, ← hdist]
    exact Metric.infEDist_le_edist_of_mem hz
  have h1 := inner_eq_zero_of_closest (n := n) (k := k) (S := S) hs hν hseg hmin w hw
  rw [← hsν]
  have h2 : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ w (s • ν : 𝔼 n) =
      s * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ w ν :=
    @inner_smul_right ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ _ _ w ν s
  rw [h2, h1, mul_zero]

/-- **Tube data.** For a compact embedded submanifold `S` of a complete connected Riemannian manifold
there are `ε > 0` and `V` with `TubeData k S ε V`. -/
theorem exists_tubeData (hS : IsCompact S) (hSe : IsEmbeddedSubmanifold (n := n) k S) :
    ∃ (ε : ℝ) (V : M → TangentBundle 𝓘(ℝ, 𝔼 n) M), TubeData (n := n) k S ε V := by
  classical
  rcases S.eq_empty_or_nonempty with hSE | hne
  · subst hSE
    have hq0 : ∀ q : M, ¬ Metric.infEDist q (∅ : Set M) < ENNReal.ofReal 1 := fun q ↦ by
      simp [Metric.infEDist_empty]
    refine ⟨1, fun q ↦ ⟨q, 0⟩, one_pos, ?_, fun q hq ↦ absurd hq (hq0 q),
      fun q hq ↦ absurd hq (hq0 q), fun q hq ↦ absurd hq (hq0 q), fun v hv ↦ ?_⟩
    · intro q hq; exact absurd hq (hq0 q)
    · exact absurd hv.1 (Set.notMem_empty _)
  obtain ⟨ε, hε, hu⟩ := exists_uniform_localInverse hS
    (fun x hx ↦ exists_localNormalInverse_at hSe hx)
  -- injectivity of `exp` on `νS ∩ {‖v‖ < ε}`
  have hinj : ∀ v ∈ normalBundleSet (n := n) k S, ∀ v' ∈ normalBundleSet (n := n) k S,
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 < ε →
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v'.proj) _ v'.2 < ε →
      expMap (E := 𝔼 n) v.proj v.2 = expMap (E := 𝔼 n) v'.proj v'.2 → v = v' := by
    intro v hv v' hv' hvn hv'n hexp
    obtain ⟨Q, Vl, O, hl, hvO, hO'⟩ := hu v hv hvn
    have hv'O := hO' v' hv' hv'n hexp.symm
    have e1 := (hl.2.2.2 v hv hvO).2
    have e2 := (hl.2.2.2 v' hv' hv'O).2
    rw [← e1, ← e2, hexp]
  have hex : ∀ q, Metric.infEDist q S < ENNReal.ofReal ε →
      ∃ v : TangentBundle 𝓘(ℝ, 𝔼 n) M, v ∈ normalBundleSet (n := n) k S ∧
        expMap (E := 𝔼 n) v.proj v.2 = q ∧
        Metric.infEDist q S =
          ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2) ∧
        @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 < ε := by
    intro q hq
    obtain ⟨v, hv, hvq, hvd⟩ := exists_normalVector_of_closest (n := n) (k := k) hS hne q
    refine ⟨v, hv, hvq, hvd, ?_⟩
    rw [hvd] at hq
    exact (ENNReal.ofReal_lt_ofReal_iff hε).1 hq
  set V : M → TangentBundle 𝓘(ℝ, 𝔼 n) M := fun q ↦
    if h : Metric.infEDist q S < ENNReal.ofReal ε then Classical.choose (hex q h)
    else ⟨q, 0⟩ with hVdef
  have hVspec : ∀ q, Metric.infEDist q S < ENNReal.ofReal ε →
      V q ∈ normalBundleSet (n := n) k S ∧ expMap (E := 𝔼 n) (V q).proj (V q).2 = q ∧
        Metric.infEDist q S =
          ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) (V q).proj) _ (V q).2) ∧
        @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (V q).proj) _ (V q).2 < ε := by
    intro q h
    have hVq : V q = Classical.choose (hex q h) := by simp [hVdef, h]
    rw [hVq]
    exact Classical.choose_spec (hex q h)
  have hleft : ∀ v ∈ normalBundleSet (n := n) k S,
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 < ε →
      V (expMap (E := 𝔼 n) v.proj v.2) = v := by
    intro v hv hvn
    have hq : Metric.infEDist (expMap (E := 𝔼 n) v.proj v.2) S < ENNReal.ofReal ε := by
      refine lt_of_le_of_lt ((Metric.infEDist_le_edist_of_mem hv.1).trans ?_)
        ((ENNReal.ofReal_lt_ofReal_iff hε).2 hvn)
      rw [edist_comm]
      exact edist_expMap_le (E := 𝔼 n) v.proj v.2
    obtain ⟨h1, h2, -, h4⟩ := hVspec _ hq
    exact hinj _ h1 v hv h4 hvn h2
  refine ⟨ε, V, ⟨hε, ?_, fun q hq ↦ (hVspec q hq).1, fun q hq ↦ (hVspec q hq).2.1,
    fun q hq ↦ (hVspec q hq).2.2.1, hleft⟩⟩
  intro q hq
  obtain ⟨h1, h2, -, h4⟩ := hVspec q hq
  obtain ⟨Q, Vl, O, hl, hvO, -⟩ := hu (V q) h1 h4
  obtain ⟨hqQ, hVl⟩ := hl.2.2.2 (V q) h1 hvO
  rw [h2] at hqQ hVl
  have hcont : ContinuousOn (fun q' ↦
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (Vl q').proj) _ (Vl q').2) Q :=
    continuous_norm_tangent.comp_continuousOn hl.2.1.continuousOn
  have hG : IsOpen (Q ∩ (fun q' ↦
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (Vl q').proj) _ (Vl q').2) ⁻¹' Iio ε) :=
    hcont.isOpen_inter_preimage hl.1 isOpen_Iio
  have hqG : q ∈ Q ∩ (fun q' ↦
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (Vl q').proj) _ (Vl q').2) ⁻¹' Iio ε := by
    refine ⟨hqQ, ?_⟩
    show @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (Vl q).proj) _ (Vl q).2 < ε
    rw [hVl]; exact h4
  have hsm : ContMDiffWithinAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n).tangent ∞ Vl
      {q | Metric.infEDist q S < ENNReal.ofReal ε} q :=
    (hl.2.1.contMDiffAt (hl.1.mem_nhds hqQ)).contMDiffWithinAt
  refine hsm.congr_of_eventuallyEq ?_ hVl.symm
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hG.mem_nhds hqG)] with q' hq'U hq'G
  obtain ⟨a1, a2, -, a4⟩ := hVspec q' hq'U
  obtain ⟨b1, b2⟩ := hl.2.2.1 q' hq'G.1
  exact hinj _ a1 _ b1 a4 hq'G.2 (a2.trans b2.symm)

/-- **The tubular neighbourhood theorem.** For a compact embedded
submanifold `S` of a complete connected Riemannian manifold there are `ε > 0` and a smooth map
`V` on `{d(·, S) < ε}` with values in `νS`, inverting the normal exponential map there, with
`d(·, S) = ‖V‖`, and `V (exp v) = v` for `v ∈ νS` with `‖v‖ < ε`. -/
theorem exists_tube (hS : IsCompact S) (hSe : IsEmbeddedSubmanifold (n := n) k S) :
    ∃ ε > (0 : ℝ), ∃ V : M → TangentBundle 𝓘(ℝ, 𝔼 n) M,
      ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n).tangent ∞ V {q | Metric.infEDist q S < ENNReal.ofReal ε} ∧
      (∀ q, Metric.infEDist q S < ENNReal.ofReal ε →
        V q ∈ normalBundleSet (n := n) k S ∧ expMap (E := 𝔼 n) (V q).proj (V q).2 = q ∧
          Metric.infEDist q S =
            ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) (V q).proj) _ (V q).2)) ∧
      ∀ v ∈ normalBundleSet (n := n) k S,
        @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 < ε →
          V (expMap (E := 𝔼 n) v.proj v.2) = v := by
  obtain ⟨ε, V, h⟩ := exists_tubeData hS hSe
  exact ⟨ε, h.pos, V, h.smoothOn,
    fun q hq ↦ ⟨h.mem q hq, h.exp_eq q hq, h.dist_eq q hq⟩, h.left_inv⟩

end RicciGeometry
